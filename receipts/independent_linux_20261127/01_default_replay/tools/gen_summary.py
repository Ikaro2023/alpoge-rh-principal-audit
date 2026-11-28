#!/usr/bin/env python3
"""Build SUMMARY.json, SUMMARY.md and steps.tsv from the raw (non-anonymized) results directory.

usage: python -I gen_summary.py <raw_results_dir> <reports_dir>
Only numbers/statuses are written; no host, user or path strings are copied.
"""
import json
import os
import re
import sys

raw, rep = sys.argv[1:3]
os.makedirs(rep, exist_ok=True)


def rd(name):
    return open(os.path.join(raw, name), encoding='utf-8').read()


log = rd('run.log')
tm = rd('run.time.txt')
env = dict(ln.split('=', 1) for ln in rd('environment.txt').splitlines() if '=' in ln)
rc = json.loads(rd('LINUX_CLEAN_REPLAY_RECEIPT.json'))
bundle = json.loads(rd('linux_verify_bundle.json'))
red = json.loads(rd('linux_verify_redaction.json'))
ax = json.loads(rd('axioms_and_olean_summary.json'))
sumchk = rd('release_SHA256SUMS_check_after_replay.txt')
xlog = rd('extra_axioms/run_axioms.log')

start = re.search(r'start_utc=(\S+)', log).group(1)
m = re.search(r'end_utc=(\S+) rc=(\d+)', log)
end, run_rc = m.group(1), int(m.group(2))
m = re.search(r'cgroup_memory_peak=(\d+) oom_kill=(\d+)', log)
peak, oom = int(m.group(1)), int(m.group(2))
wall = re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)', tm).group(1)
user_s = float(re.search(r'User time \(seconds\): (\S+)', tm).group(1))
sys_s = float(re.search(r'System time \(seconds\): (\S+)', tm).group(1))
maxrss = int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', tm).group(1))
cache_files = int(re.search(r'Decompressed (\d+) file\(s\)', log).group(1))
jobs = int(re.search(r'Build completed successfully \((\d+) jobs\)', log).group(1))
sums_ok = sumchk.count(': OK')
sums_exit = int(re.search(r'exit=(\d+)', sumchk).group(1))
xpeak = int(re.search(r'cgroup_memory_peak=(\d+)', xlog).group(1))
xsec = {g: int(s) for g, s in re.findall(r'^(\w+)(?:\(rerun[^)]*\))? rc=0 sec=(\d+)', xlog, re.M)}

# step boundaries (UTC), derived from log markers and file mtimes (see VERIFICATION_REPORT.md)
step4_start = '2026-11-27T11:58:44Z'  # receipt mtime 12:34:24.29 minus wall_sec 2140.241
steps = [
    ('1/4', 'bundle integrity + receipt redaction (Python only)', start, '2026-11-27T11:44:29Z', 0,
     f"{bundle['status']}; {red['status']} ({red['sanitized_receipts']} receipts, {red['total_redacted_paths']} paths)"),
    ('2/4', 'elan toolchain install leanprover/lean4:v4.33.1', '2026-11-27T11:44:29Z', '2026-11-27T11:47:17Z', 0,
     'Lean 4.33.1 (commit 819816b2), Lake 5.0.0'),
    ('3/4', 'lake exe cache get && lake build Mathlib (0df444a3)', '2026-11-27T11:47:17Z', step4_start, 0,
     f'clone of 8 packages; {cache_files} cache files; build completed ({jobs} jobs)'),
    ('4/4', 'reproduce_lean4.py: lean + leanchecker on 24 modules', step4_start, end, 0,
     f"{rc['status']}; modules_checked={rc['modules_checked']}; wall_sec={rc['wall_sec']}"),
    ('extra', 'independent #print axioms for 151 receipt targets + collectAxioms over all module constants',
     '2026-11-27T12:37:49Z', '2026-11-27T12:40:02Z', 0,
     f"{ax['standard_only']}/{ax['targets']} targets standard-only; {ax['all_module_decls_total']} constants; "
     f"diag group rerun after adding `import Lean` to the generated check file"),
]
with open(os.path.join(rep, 'steps.tsv'), 'w', encoding='utf-8', newline='\n') as f:
    f.write('step\tdescription\tstart_utc\tend_utc\trc\tresult\n')
    for s in steps:
        f.write('\t'.join(str(x) for x in s) + '\n')

S = {
    'release': 'alpoge-rh-principal-audit v2.0.0 (zenodo_release_v2.0.0.zip)',
    'release_zip_sha256': env['release_zip_sha256'],
    'mode': 'default (tools/run_linux_clean_replay.sh, no --auto-external)',
    'overall': 'PASS' if (run_rc == 0 and rc['status'] == 'ALL_CHECKS_PASSED' and oom == 0) else 'FAIL',
    'runner_rc': run_rc,
    'start_utc': start,
    'end_utc': end,
    'wall_clock': wall,
    'cpu_user_sec': user_s,
    'cpu_sys_sec': sys_s,
    'peak_memory_cgroup_bytes': peak,
    'peak_memory_cgroup_gib': round(peak / 2**30, 2),
    'max_rss_single_process_gib': round(maxrss / 2**20, 2),
    'oom_kill': oom,
    'bundle_verify': bundle,
    'redaction_verify': {k: red[k] for k in ('status', 'sanitized_receipts', 'total_redacted_paths',
                                             'stage3_stage2_linkage_verified')},
    'mathlib': {'rev': env['mathlib_rev'], 'cache_files': cache_files, 'build_jobs': jobs},
    'lean_replay': {
        'status': rc['status'],
        'modules_checked': rc['modules_checked'],
        'lean_exit_all_zero': all(x['lean_exit'] == 0 for x in rc['modules']),
        'leanchecker_exit_all_zero': all(x['leanchecker_exit'] == 0 for x in rc['modules']),
        'lean_sec_total': round(sum(x['lean_sec'] for x in rc['modules']), 1),
        'leanchecker_sec_total': round(sum(x['leanchecker_sec'] for x in rc['modules']), 1),
        'wall_sec': rc['wall_sec'],
        'external_check': rc['external_check'],
    },
    'olean_vs_bundled_receipts': ax['olean_compare'],
    'sources_matching_release_SHA256SUMS': f"{ax['sources_matching_SHA256SUMS']}/{ax['modules']}",
    'release_SHA256SUMS_after_replay': f'{sums_ok} OK, sha256sum exit={sums_exit}',
    'axioms': {
        'targets': ax['targets'],
        'printed': ax['printed'],
        'standard_only': ax['standard_only'],
        'no_axioms': ax['no_axioms'],
        'vs_receipts': ax['match_counts'],
        'axioms_seen': ax['axioms_seen_in_targets'],
        'all_module_constants': ax['all_module_decls_total'],
        'axiom_union_over_all_module_constants': ax['axiom_union_over_all_module_decls'],
        'extra_check_peak_memory_gib': round(xpeak / 2**30, 2),
        'extra_check_sec': xsec,
    },
    'not_executed': [
        '--auto-external (lean4export@15f6055, con-leche/con-ron v4.36.0, nanoda_bin): not requested; cargo absent on host',
        'Stage 1-3 live-cut replay against upstream archive 79c751e0 (external 94 GB archive)',
        'archive-linked modules (lean/archive_linked, lean/project_layer) incl. GOAL_B grounded_layer',
    ],
    'environment': {k: env[k] for k in ('os', 'kernel', 'arch', 'cpu', 'ram_total_gib', 'elan', 'lean', 'lake',
                                        'python3', 'lean_toolchain_file', 'cargo', 'home_fs', 'unit_limits',
                                        'LEAN_NUM_THREADS')},
}
json.dump(S, open(os.path.join(rep, 'SUMMARY.json'), 'w', encoding='utf-8', newline='\n'), indent=2)

L = ['# Paper #2 v2.0.0 - Linux clean replay: SUMMARY', '',
     f"**Overall: {S['overall']}** - runner rc={run_rc}, `{rc['status']}`, OOM kills: {oom}", '',
     '| Item | Value |', '|---|---|',
     f"| Release zip SHA-256 | `{S['release_zip_sha256']}` |",
     f"| Mode | {S['mode']} |",
     f"| Start / end (UTC) | {start} / {end} |",
     f"| Wall clock | {wall} (user {user_s:.0f} s, sys {sys_s:.0f} s) |",
     f"| Peak memory (cgroup) | {S['peak_memory_cgroup_gib']} GiB of 24 GiB limit; max single-process RSS {S['max_rss_single_process_gib']} GiB |",
     f"| Bundle check | {bundle['status']}, {bundle['sha256sums_cross_checked']} SHA-256 entries cross-checked |",
     f"| Redaction check | {red['status']}, {red['sanitized_receipts']} receipts, {red['total_redacted_paths']} redacted paths |",
     f"| Mathlib | `{env['mathlib_rev'][:12]}`, {cache_files} cache files, build {jobs} jobs OK |",
     f"| Lean replay | {rc['modules_checked']}/24 modules, `lean` and `leanchecker` exit 0 for all |",
     f"| `.olean` vs bundled receipts | {ax['olean_compare'].get('MATCH', 0)} byte-identical, {ax['olean_compare'].get('DIFF', 0)} different, 7 support modules without a recorded hash |",
     f"| Axioms (151 receipt targets) | {ax['standard_only']}/{ax['targets']} only propext / Classical.choice / Quot.sound ({ax['no_axioms']} with no axioms) |",
     f"| Axioms (all {ax['all_module_decls_total']} constants of the 24 modules) | union = standard three (diagnostics: propext only) |",
     f"| Release files after replay | {sums_ok}/155 unchanged (`sha256sum -c` exit {sums_exit}) |",
     '', '## Steps', '', '| Step | What | Start | End | rc | Result |', '|---|---|---|---|---|---|']
for s in steps:
    L.append('| ' + ' | '.join(str(x) for x in s) + ' |')
L += ['', '## Not executed', ''] + [f'- {x}' for x in S['not_executed']] + ['']
open(os.path.join(rep, 'SUMMARY.md'), 'w', encoding='utf-8', newline='\n').write('\n'.join(L))
print(json.dumps({k: S[k] for k in ('overall', 'wall_clock', 'peak_memory_cgroup_gib', 'olean_vs_bundled_receipts',
                                    'release_SHA256SUMS_after_replay')}, indent=1))
print(xsec)
