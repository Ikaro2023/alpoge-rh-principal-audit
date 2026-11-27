/* Cross-platform Zero-Commit ReadonlyArchive loader for Lean 4.33.1 standalone .olean archives.
 *
 * - Windows (an earlier revision of this Windows branch was used in the producer live-cut runs;
 *   this cleaned 2-argument ABI revision has not yet been recompiled on either platform):
 *   PAGE_READONLY + MapViewOfFileEx at the saved .olean base address (zero pagefile commit on
 *   successful mappings).
 * - Linux / POSIX (uncompiled reference port; not yet compiled or tested on Linux):
 *   mmap(..., PROT_READ, MAP_PRIVATE | MAP_NORESERVE | MAP_FIXED_NOREPLACE, fd, 0).
 *
 * Build note: `SliceFrontendV2_OSS.lean` binds `@[extern "alpoge_read_module"]`; compile this file
 * with `-DALPOGE_EXPLICIT` so `alpoge_read_module` is exported (or use `-Wl,--wrap=lean_compacted_region_read`
 * for link-time wrapping of stock Lean).
 * Safety: verifies the exact Lean 4.33.1 header magic, pinned git commit hash, page alignment,
 * non-empty `deps` guard (stock Lean maps copy-on-write when relocating dependencies, whereas this
 * fast path maps strictly read-only for zero-dependency standalone regions), and file bounds; on
 * any mismatch, non-empty `deps`, or address collision, transparently falls back to Lean's
 * standard `__real_lean_compacted_region_read`.
 */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8,
               "ReadonlyArchive_portable.c requires a 64-bit platform");

#ifdef _WIN32
  #include <windows.h>
#else
  #include <fcntl.h>
  #include <stdatomic.h>
  #include <strings.h>
  #include <sys/mman.h>
  #include <sys/stat.h>
  #include <unistd.h>
  #ifndef MAP_NORESERVE
    #define MAP_NORESERVE 0
  #endif
#endif

#ifdef ALPOGE_EXPLICIT
  #define __real_lean_compacted_region_read lean_compacted_region_read
  #define __wrap_lean_compacted_region_read alpoge_read_module
#endif

/* Lean 4.33.1 runtime ABI: lean_compacted_region_read(path, deps) -> IO result (world token erased). */
extern lean_object *__real_lean_compacted_region_read(lean_object *, lean_object *);

#ifdef _WIN32
  static LONG64 g_mapped = 0, g_fallback = 0, g_mapped_bytes = 0;
  static LONG g_started = 0;
#else
  static _Atomic uint64_t g_mapped = 0, g_fallback = 0, g_mapped_bytes = 0;
  static _Atomic int g_started = 0;
#endif

static void show_counts(void) {
#ifdef _WIN32
    fprintf(stderr, "ZeroCommitSlice [Windows PAGE_READONLY]: mapped=%llu bytes=%llu fallbacks=%llu\n",
            (unsigned long long)g_mapped, (unsigned long long)g_mapped_bytes, (unsigned long long)g_fallback);
#else
    fprintf(stderr, "ZeroCommitSlice [POSIX MAP_PRIVATE|MAP_NORESERVE]: mapped=%llu bytes=%llu fallbacks=%llu\n",
            (unsigned long long)atomic_load(&g_mapped),
            (unsigned long long)atomic_load(&g_mapped_bytes),
            (unsigned long long)atomic_load(&g_fallback));
#endif
}

static int in_root(const char *path, const char *root) {
    if (!root || !root[0]) return 0;
    size_t n = strlen(root);
    if (strlen(path) <= n) return 0;
    for (size_t i = 0; i < n; i++) {
        if ((path[i] == '/' || path[i] == '\\') && (root[i] == '/' || root[i] == '\\')) continue;
#ifdef _WIN32
        if (_strnicmp(path + i, root + i, 1) != 0) return 0;
#else
        if (path[i] != root[i]) return 0;
#endif
    }
    return path[n] == '\\' || path[n] == '/';
}

static int check_olean_header(const unsigned char prefix[96], uint64_t file_size,
                              uintptr_t *out_base, uintptr_t *out_ptr) {
    static const char toolcommit[] = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
    if (file_size < 96) return 0;
    if (memcmp(prefix, "olean\002\0014.33.1", 13) != 0) return 0;
    if (memcmp(prefix + 40, toolcommit, 40) != 0) return 0;
    uintptr_t base = 0, ptr = 0;
    memcpy(&base, prefix + 80, sizeof(base));
    memcpy(&ptr, prefix + 88, sizeof(ptr));
#ifdef _WIN32
    const uintptr_t align = 65536;
#else
    long ps = sysconf(_SC_PAGESIZE);
    const uintptr_t align = (ps > 0) ? (uintptr_t)ps : 4096;
#endif
    if (!base || (base % align) != 0 || ptr < base + 96 || (ptr % sizeof(void *)) != 0) return 0;
    if ((uint64_t)(ptr - base) > file_size - sizeof(lean_object)) return 0;
    *out_base = base;
    *out_ptr = ptr;
    return 1;
}

static lean_object *wrap_compacted_region(lean_object *path, uintptr_t base, uintptr_t ptr, size_t file_len) {
    lean_object *root = (lean_object *)ptr;
    lean_object *region = lean_alloc_ctor(0, 2, sizeof(size_t) * 3 + 1);
    lean_inc(path);
    lean_ctor_set(region, 0, path);
    lean_ctor_set(region, 1, root);
    lean_ctor_set_usize(region, 2, file_len);
    lean_ctor_set_usize(region, 3, base);
    lean_ctor_set_usize(region, 4, ptr - base);
    lean_ctor_set_uint8(region, sizeof(void *) * 5, 1); /* mmap-backed flag for CompactedRegion.free */
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, root);
    lean_ctor_set(pair, 1, region);
    return lean_io_result_mk_ok(pair);
}

lean_object *__wrap_lean_compacted_region_read(lean_object *path, lean_object *deps) {
    const char *original = lean_string_cstr(path);
    const char *plain = strncmp(original, "\\\\?\\", 4) == 0 ? original + 4 : original;
    const size_t pathlen = strlen(plain);
    if (lean_array_size(deps) != 0 || pathlen < 6 || strcmp(plain + pathlen - 6, ".olean") != 0 ||
        !(in_root(plain, getenv("ALPOGE_READONLY_ARCHIVE")) || in_root(plain, getenv("ALPOGE_READONLY_PACK_DIR")))) {
        return __real_lean_compacted_region_read(path, deps);
    }

#ifdef _WIN32
    if (InterlockedCompareExchange(&g_started, 1, 0) == 0) atexit(show_counts);
    wchar_t wide[32768];
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, original, -1, wide, 32768)) goto fallback_read;
    HANDLE input = CreateFileW(wide, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (input == INVALID_HANDLE_VALUE) goto fallback_read;
    unsigned char prefix[96];
    DWORD nread = 0;
    LARGE_INTEGER len;
    uintptr_t base = 0, ptr = 0;
    if (!GetFileSizeEx(input, &len) || !ReadFile(input, prefix, sizeof(prefix), &nread, NULL) ||
        nread != sizeof(prefix) || !check_olean_header(prefix, (uint64_t)len.QuadPart, &base, &ptr)) {
        CloseHandle(input);
        goto fallback_read;
    }
    HANDLE mapping = CreateFileMappingW(input, NULL, PAGE_READONLY, 0, 0, NULL);
    CloseHandle(input);
    if (!mapping) goto fallback_read;
    void *view = MapViewOfFileEx(mapping, FILE_MAP_READ, 0, 0, 0, (void *)base);
    CloseHandle(mapping);
    if (view != (void *)base) {
        if (view) UnmapViewOfFile(view);
        goto fallback_read;
    }
    LONG64 nm = InterlockedIncrement64(&g_mapped);
    InterlockedAdd64(&g_mapped_bytes, len.QuadPart);
    if (nm == 1 || nm % 1000 == 0) {
        fprintf(stderr, "ZeroCommitSlice: mapped=%llu bytes=%llu fallbacks=%llu\n",
                (unsigned long long)nm, (unsigned long long)g_mapped_bytes, (unsigned long long)g_fallback);
        fflush(stderr);
    }
    return wrap_compacted_region(path, base, ptr, (size_t)len.QuadPart);
fallback_read:
    InterlockedIncrement64(&g_fallback);
    return __real_lean_compacted_region_read(path, deps);
#else
    int expected = 0;
    if (atomic_compare_exchange_strong(&g_started, &expected, 1)) atexit(show_counts);
    int fd = open(plain, O_RDONLY | O_CLOEXEC);
    if (fd < 0) goto fallback_read;
    struct stat st;
    unsigned char prefix[96];
    uintptr_t base = 0, ptr = 0;
    if (fstat(fd, &st) != 0 || st.st_size < 96 || pread(fd, prefix, sizeof(prefix), 0) != (ssize_t)sizeof(prefix) ||
        !check_olean_header(prefix, (uint64_t)st.st_size, &base, &ptr)) {
        close(fd);
        goto fallback_read;
    }
    int flags = MAP_PRIVATE | MAP_NORESERVE;
  #ifdef MAP_FIXED_NOREPLACE
    flags |= MAP_FIXED_NOREPLACE;
  #endif
    void *view = mmap((void *)base, (size_t)st.st_size, PROT_READ, flags, fd, 0);
    close(fd);
    if (view == MAP_FAILED) goto fallback_read;
    if (view != (void *)base) {
        munmap(view, (size_t)st.st_size);
        goto fallback_read;
    }
    uint64_t nm = atomic_fetch_add(&g_mapped, 1) + 1;
    uint64_t nb = atomic_fetch_add(&g_mapped_bytes, (uint64_t)st.st_size) + (uint64_t)st.st_size;
    if (nm == 1 || nm % 1000 == 0) {
        fprintf(stderr, "ZeroCommitSlice [POSIX]: mapped=%llu bytes=%llu fallbacks=%llu\n",
                (unsigned long long)nm, (unsigned long long)nb, (unsigned long long)atomic_load(&g_fallback));
        fflush(stderr);
    }
    return wrap_compacted_region(path, base, ptr, (size_t)st.st_size);
fallback_read:
    atomic_fetch_add(&g_fallback, 1);
    return __real_lean_compacted_region_read(path, deps);
#endif
}
