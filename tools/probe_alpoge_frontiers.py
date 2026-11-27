"""
Part 2 / Section 4D: numerical + exact probes for the three Alpoge frontier questions.  Pure Python
(python-flint, mpmath, numpy, scipy, sympy).  One process.  Writes JSON output to --out (default:
ALPOGE_FRONTIERS_RECEIPT_repro.json in the current working directory; does not overwrite tracked
receipts unless requested).

Note on F2 finite-U scans (`sigma_min_table`, `subpoly_sigma_min`): because k = ceil((1+delta/2)*sigma*U)
jumps discontinuously as sigma varies, the finite-U criterion is a sawtooth in sigma rather than strictly
monotone; the grid-bisection search locates one sign-change transition accurate to ~3-5 significant digits
(strictly below the exact closed-form asymptotic threshold sigma_rate(delta)).
"""
import argparse, json, math, sys, time
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp
import mpmath as mp
from flint import fmpz, fmpz_mat, nmod_poly
from scipy.stats import gamma as sgamma
from scipy.special import logsumexp

HERE = Path(__file__).resolve().parent
T0 = time.time()
OUT = {}


def v2(n):
    n = abs(int(n))
    if n == 0:
        return 10**9
    k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k


# =============================================================================================== F1
def lattice_elementary_divisors(nodes, N=40):
    """Z_2-lattice Lambda_K = { (F(x_0),...,F(x_{K-1})) : F in Z_2[[X]] } spanned (2-adically) by the vectors
    (x_i^n)_i, n=0..N.  returns v2 of the elementary divisors of the K x (N+1) matrix (Smith normal form)."""
    K = len(nodes)
    M = fmpz_mat(K, N + 1, [int(x) ** n for x in nodes for n in range(N + 1)])
    S = M.snf()
    return sorted(v2(int(S[i, i])) for i in range(K))


def vandermonde_v2(nodes):
    s = 0
    for i in range(len(nodes)):
        for j in range(i + 1, len(nodes)):
            s += v2(nodes[j] - nodes[i])
    return s


def in_lattice_mod(nodes, target, N=40):
    """is the vector 'target' (in Z^K) in the 2-adic closure of Lambda_K ?  Solve over Z_(2) via SNF-free method:
    brute-force reduction with the Hermite normal form of the generator matrix transposed."""
    K = len(nodes)
    rows = [[int(x) ** n for x in nodes] for n in range(N + 1)]       # generators as rows
    A = fmpz_mat(rows)
    H = A.hnf()                                                        # row HNF over Z; full rank K
    # reduce target modulo the row lattice H over Z, then check whether the residual is a 2-adic multiple of an odd integer lattice
    # exact membership over Z_2: Lambda_Z2 = Lambda_Z (x) Z_2, so membership iff odd multiple d*target in Lambda_Z for some odd d.
    # det of H gives the index; check d*target in lattice for d = odd part of index.
    idx = 1
    for i in range(K):
        idx *= int(H[i, i])
    odd = idx
    while odd % 2 == 0:
        odd //= 2
    t = [odd * int(c) for c in target]
    # solve t = y * H over Z (H upper-triangular in HNF form with K nonzero rows)
    t = list(t)
    for i in range(K):
        d = int(H[i, i])
        # find first row with pivot at column i  (HNF is upper triangular here)
        if t[i] % d != 0:
            return False
        q = t[i] // d
        for j in range(i, K):
            t[j] -= q * int(H[i, j])
    return all(c == 0 for c in t)


def F1():
    res = {}
    rows = []
    for K in range(2, 9):
        nodes = [2 * i for i in range(K)]
        ed = lattice_elementary_divisors(nodes, 44)
        ed2 = lattice_elementary_divisors(nodes, 36)                 # stability in N
        dmax = max(v2(nodes[j] - nodes[i]) for i in range(K) for j in range(i + 1, K))
        rows.append(dict(K=K, elementary_divisor_valuations=ed, stable_in_N=(ed == ed2),
                         index_exponent_snf=sum(ed), vandermonde_v2=vandermonde_v2(nodes),
                         loss_exponent_e_K=max(ed), engine_bound_Kminus1_times_d=(K - 1) * dmax, d=dmax,
                         pairwise_resultant_valuations=sorted({v2(nodes[j] - nodes[i]) for i in range(K) for j in range(i + 1, K)})))
        if sum(ed) != vandermonde_v2(nodes):
            raise SystemExit(f"ERROR: SNF sum {sum(ed)} != Vandermonde v2 {vandermonde_v2(nodes)} at K={K}")
    res["lattice_table"] = rows
    # closed form discovered in the table:  e(K) = (K-1) + v_2((K-1)!) = 2(K-1) - s_2(K-1),  index(K) = sum_{j=2..K} e(j),
    # elementary divisors of Lambda_K are 2^{e(2)},...,2^{e(K)} and 1.   (proof: Newton basis, nodes 2i; checked K<=8)
    res["closed_form_e_K_verified"] = all(r["loss_exponent_e_K"] == 2 * (r["K"] - 1) - bin(r["K"] - 1).count("1") for r in rows)
    res["closed_form_index_verified"] = all(r["index_exponent_snf"] == sum(rr["loss_exponent_e_K"] for rr in rows if rr["K"] <= r["K"]) for r in rows)
    res["closed_form_elementary_divisors_verified"] = all(r["elementary_divisor_valuations"] == [0] + [2 * (j - 1) - bin(j - 1).count("1") for j in range(2, r["K"] + 1)] for r in rows)
    # explicit K=3 witness of the blueprint: nodes 0,2,4 ; tuple (0,2,0) pairwise compatible, not globally liftable
    nodes = [0, 2, 4]
    tup = (0, 2, 0)
    pair_ok = all((tup[i] - tup[j]) % (nodes[i] - nodes[j]) == 0 for i in range(3) for j in range(i + 1, 3))
    res["K3_witness"] = dict(nodes=nodes, tuple=list(tup), pairwise_compatible=pair_ok,
                             in_lattice=in_lattice_mod(nodes, tup), scaled_by_2_in_lattice=in_lattice_mod(nodes, (0, 4, 0)),
                             scale_needed=next(s for s in range(0, 12) if in_lattice_mod(nodes, [2**s * c for c in tup])))
    # Same experiment at K=4 (nodes 0,2,4,6): find the largest scale needed over the unit vectors / small tuples
    nodes4 = [0, 2, 4, 6]
    worst = 0; wit = None
    import itertools
    for tup in itertools.product(range(0, 8), repeat=4):
        if not all((tup[i] - tup[j]) % (nodes4[i] - nodes4[j]) == 0 for i in range(4) for j in range(i + 1, 4)):
            continue
        s = next(s for s in range(0, 14) if in_lattice_mod(nodes4, [2**s * c for c in tup]))
        if s > worst:
            worst, wit = s, tup
    res["K4_pairwise_compatible_max_scale_needed"] = dict(scale=worst, witness=list(wit))
    # -------- exponent calculus: Err ~ x^eps (x/m^a + m^c) => optimum m=x^{1/(a+c)}, exponent c/(a+c)
    calc = {}
    for K in range(2, 7):
        calc[str(K)] = {
            "(a,c)=(K-1,1) [mission's hypothesis]": str(Fraction(1, K)),
            "(a,c)=(K-1,K-1) [engine loss matches saving]": str(Fraction(K - 1, 2 * (K - 1))),
            "(a,c)=(1,K-1)": str(Fraction(K - 1, K)),
            "(a,c)=(K-1,K)": str(Fraction(K, 2 * K - 1)),
            "feasible_iff_c>=a": "c>=a"}
    res["exponent_calculus"] = calc
    # -------- Omega(sqrt x) barrier, numerical illustration with psi(x)-x
    X = 10**7
    sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
    for p in range(2, int(X**0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    Lam = np.zeros(X + 1)
    ps = np.nonzero(sieve)[0]
    lp = np.log(ps.astype(float))
    pk = ps.astype(np.int64).copy()
    k = 1
    while True:
        m = pk <= X
        if not m.any(): break
        Lam[pk[m]] += lp[m]
        pk = np.where(m, pk * ps, X + 1)
        k += 1
    psi = np.cumsum(Lam)
    xs = np.arange(X + 1, dtype=float)
    err = np.zeros(X + 1); err[1:] = (psi[1:] - xs[1:]) / np.sqrt(xs[1:])
    bar = {}
    for e in range(2, 7):
        lo, hi = 10**e, min(10**(e + 1), X)
        seg = err[lo:hi + 1]
        bar["[1e%d,1e%d]" % (e, e + 1)] = dict(max=float(seg.max()), min=float(seg.min()), argmax=int(lo + seg.argmax()),
                                              argmin=int(lo + seg.argmin()))
    res["psi_minus_x_over_sqrt_x"] = bar
    res["psi_1e6_to_1e7_cumulative_max_abs"] = float(np.abs(err[10**6:]).max())
    del Lam, psi, xs, err, sieve
    return res


# =============================================================================================== F2
def _log_gamma_lower_reg(k: int, x: float) -> float:
    """Exact log P(k+1, x) = log(e^{-x} sum_{j>=k+1} x^j / j!) without float64 underflow."""
    if x <= 0.0:
        return -1e300
    if x >= k + 1:
        val = float(sgamma.logcdf(x, a=k + 1))
        if math.isfinite(val):
            return val
    # Strictly decreasing series starting at j = k + 1 (ratio x / (j+1) < 1)
    log_lead = -x + (k + 1) * math.log(x) - math.lgamma(k + 2)
    term = 1.0
    total = 1.0
    j = k + 1
    while j < k + 20000:
        j += 1
        term *= x / j
        total += term
        if term <= 1e-16 * total:
            break
    return log_lead + math.log(total)


def _log_gamma_upper_reg(k: int, y: float) -> float:
    """Exact log Q(k+1, y) = log(e^{-y} sum_{j=0}^k y^j / j!) without float64 underflow."""
    if y <= 0.0:
        return 0.0
    if y <= k:
        val = float(sgamma.logsf(y, a=k + 1))
        if math.isfinite(val):
            return val
    # Strictly decreasing backwards series from j = k down to 0 (ratio j / y < 1)
    log_lead = -y + k * math.log(y) - math.lgamma(k + 1)
    term = 1.0
    total = 1.0
    j = k
    while j > 0 and (k - j) < 20000:
        term *= j / y
        total += term
        j -= 1
        if term <= 1e-16 * total:
            break
    return log_lead + math.log(total)


def kernel_identity_check():
    mp.mp.dps = 30
    rows = []
    for (k, sig, s) in [(5, 3.0, mp.mpc(0.4, 14.1347)), (20, 8.0, mp.mpc(-0.5, 3.0)), (40, 50.0, mp.mpc(0.75, 60.0))]:
        f = lambda u: sig * (sig * u) ** k * mp.e ** (-sig * u) / mp.factorial(k) * mp.e ** (-s * u)
        num = mp.quad(f, [0, (k + 1) / sig * 0.5, (k + 1) / sig, (k + 1) / sig * 2, mp.inf])
        ex = (sig / (sig + s)) ** (k + 1)
        rows.append(dict(k=k, sigma=sig, s=str(s), abs_error=float(abs(num - ex)), rel_error=float(abs(num - ex) / abs(ex))))
    return rows


def log_tilted_tail(delta, U, sigma=None):
    """log of  int_{(0,inf)\\[U,(1+delta)U]} u^k e^{(2-sigma)u}/k! du  with k = ceil((1+delta/2) sigma U)"""
    ell = 2 + 6 / delta
    M = ell * (1 + delta)
    if sigma is None:
        sigma = M * (2 + ell)
    k = math.ceil((1 + delta / 2) * sigma * U)
    r = sigma - 2
    lo = _log_gamma_lower_reg(k, r * U)
    hi = _log_gamma_upper_reg(k, r * (1 + delta) * U)
    lt = -(k + 1) * math.log(r) + float(np.logaddexp(lo, hi))
    return lt, k, sigma


def sigma_rate_closed_form(delta):
    """Exact closed-form asymptotic rate threshold: max(2 a_- / J(a_-), 2 a_+ / J(a_+))."""
    J = lambda a: a - 1.0 - math.log(a)
    am = 1.0 / (1.0 + delta / 2.0)
    ap = (1.0 + delta) / (1.0 + delta / 2.0)
    return max(2.0 * am / J(am), 2.0 * ap / J(ap))


def F2():
    res = {"kernel_identity": kernel_identity_check()}
    # --- explicit constants theorem
    tab = []
    for delta in (1.0, 0.5, 0.25, 0.125):
        for U in (1.0, 5.0, 25.0, 100.0):
            ell = 2 + 6 / delta
            M = ell * (1 + delta)
            sigma = M * (2 + ell)
            C = math.e / (sigma - 2 - ell) + 1 / (sigma - 2 + ell)
            lt, k, _ = log_tilted_tail(delta, U)
            logratio = lt + k * math.log(sigma) - math.log(C)         # <= 0  iff the theorem's inequality holds
            tab.append(dict(delta=delta, U=U, sigma=sigma, k=k, C=C, log_ratio_LHS_over_bound=logratio, holds=bool(logratio <= 0)))
    res["tilted_tail_theorem"] = tab
    res["tilted_tail_theorem_all_hold"] = all(r["holds"] for r in tab)
    # --- minimal sigma for LHS <= sigma^-k   (constant 1), underflow-free log-space bisection
    def sigma_min(delta, U):
        def ok(sig):
            k = math.ceil((1 + delta / 2) * sig * U)
            r = sig - 2.0
            lo = _log_gamma_lower_reg(k, r * U)
            hi = _log_gamma_upper_reg(k, r * (1.0 + delta) * U)
            lt = -(k + 1) * math.log(r) + float(np.logaddexp(lo, hi))
            return lt + k * math.log(sig) <= 0.0
        # Geometric scan + bisection refinement (strictly underflow-free)
        grid = [2.5 * 1.03 ** j for j in range(0, 420)]
        flags = [ok(g) for g in grid]
        if not flags[-1]:
            return None
        last_fail = max((i for i, f in enumerate(flags) if not f), default=-1)
        if last_fail < 0:
            return grid[0]
        lo_s, hi_s = grid[last_fail], grid[last_fail + 1]
        for _ in range(30):
            mid = 0.5 * (lo_s + hi_s)
            if ok(mid):
                hi_s = mid
            else:
                lo_s = mid
        return hi_s
    sm = []
    for U in (20.0, 100.0, 400.0):
        row = {"U": U}
        for delta in (1.0, 0.5, 0.25, 0.125, 0.0625):
            row["delta=%g" % delta] = sigma_min(delta, U)
        ds = [1.0, 0.5, 0.25, 0.125, 0.0625]
        vals = [row["delta=%g" % d] for d in ds]
        slope = np.polyfit(np.log(ds[1:]), np.log(vals[1:]), 1)[0]
        row["loglog_slope_sigma_vs_delta_(delta<=1/2)"] = float(slope)
        sm.append(row)
    res["sigma_min_table"] = sm
    th = lambda d: (2 + 6 / d) * (1 + d) * (2 + 2 + 6 / d)
    res["sigma_rate_closed_form_vs_theorem"] = [
        dict(
            delta=d,
            sigma_rate_exact=sigma_rate_closed_form(d),
            sigma_rate_times_delta2=sigma_rate_closed_form(d) * d * d,
            theorem_sigma=th(d),
            ratio_theorem_over_sigma_rate=th(d) / sigma_rate_closed_form(d),
        )
        for d in (1.0, 0.5, 0.25, 0.125, 0.0625, 0.03125, 0.015625, 0.00390625)
    ]
    # --- sub-polynomial windows W = U^beta : delta = U^{beta-1}; needed sigma ~ c delta^-2 = c U^{2-2beta}
    sp_rows = []
    for beta in (0.6, 0.75, 0.9):
        for U in (50.0, 200.0, 800.0):
            d = U ** (beta - 1)
            s = sigma_min(d, U)
            sp_rows.append(dict(beta=beta, U=U, delta=d, sigma_min=s, ratio_to_U_pow_2m2beta=(s / U ** (2 - 2 * beta)) if s else None,
                                k_needed=(math.ceil((1 + d / 2) * s * U) if s else None)))
    res["subpoly_sigma_min"] = sp_rows
    # --- detection radius of a hypothetical zero rho0 = sigma0 + i gamma0 against budget theta'
    det = []
    for (g0, s0) in [(14.134725, 0.55), (14.134725, 0.75), (14.134725, 0.9), (100.0, 0.55), (1000.0, 0.55), (1000.0, 0.75)]:
        th = 0.5
        sstar = (g0 ** 2 / (s0 - th) + s0 + th) / 2
        row = dict(gamma0=g0, sigma0=s0, theta=th, s1_star=sstar, approx_gamma2_over_2dsigma=g0 ** 2 / (2 * (s0 - th)))
        for mult in (1.0001, 2, 10):
            s1 = sstar * mult
            rho = complex(s0, g0)
            Delta = s1 * math.log((s1 - th) / abs(s1 - rho))
            row["Delta_per_unit_U@s1=%gx" % mult] = Delta
        row["Delta_limit_large_s1"] = s0 - th
        det.append(row)
    res["detection_radius"] = det
    # --- single-mode model: minimal guaranteed window length in u=log y
    sm_rows = []
    for g0 in (14.134725, 21.022040, 100.0):
        for eta in (1e-1, 1e-3, 1e-6):
            Lmin = (2 * math.pi - 2 * math.acos(eta)) / g0
            # brute force over phases: window [0,L] contains a u with cos(g0 u + phi) > eta for ALL phi ?
            L = Lmin * 1.0005
            ok = True
            for phi in np.linspace(0, 2 * math.pi, 20001):
                u = np.linspace(0, L, 4001)
                if not (np.cos(g0 * u + phi) > eta).any():
                    ok = False; break
            Lb = Lmin * 0.995
            bad = False
            for phi in np.linspace(0, 2 * math.pi, 20001):
                u = np.linspace(0, Lb, 4001)
                if not (np.cos(g0 * u + phi) > eta).any():
                    bad = True; break
            sm_rows.append(dict(gamma=g0, eta=eta, L_min_closed_form=Lmin, pi_over_gamma=math.pi / g0,
                                always_hits_at_1_0005_Lmin=ok, can_miss_at_0_995_Lmin=bad,
                                multiplicative_ratio_e_pow_L=math.exp(Lmin)))
    res["single_mode_window"] = sm_rows
    return res


# =============================================================================================== F3
def F3():
    res = {}
    f = [-1, -1, 0, 1]                         # x^3 - x - 1  (ascending), disc = -23
    NP = 200000
    primes = list(sp.primerange(2, NP))
    tr = {}                                    # trace of rho(Frob_p)
    counts = {2: 0, 0: 0, -1: 0}
    nneg_single = 0
    bad = []
    for p in primes:
        if p == 23:
            continue
        g = nmod_poly([c % p for c in f], p)
        fac = g.factor()[1]
        degs = sorted(d.degree() for d, e in fac)
        if degs == [1, 1, 1]:
            t = 2
        elif degs == [1, 2]:
            t = 0
        elif degs == [3]:
            t = -1
        else:
            bad.append(p); continue
        tr[p] = t
        counts[t] += 1
        # positivity checks
        nroots = sum(1 for d, e in fac if d.degree() == 1)
        if nroots != 1 + t:
            raise SystemExit(f"ERROR: nroots {nroots} != 1 + tr(rho) {1 + t} at p={p}")
        chi = sp.jacobi_symbol(-23 % p, p) if p != 2 else (1 if (-23) % 8 == 1 else -1)
        if (abs(t) ** 2) != 1 + chi + t:
            raise SystemExit(f"ERROR: |tr rho|^2 != 1 + chi + tr at p={p}")
        if chi == -1 and t != 0:
            raise SystemExit(f"ERROR: inert prime p={p} has nonzero trace {t}")
        if t < 0:
            nneg_single += 1
    res["primes_tested"] = len(tr)
    res["bad_factorization_types"] = bad[:5]
    tot = len(tr)
    res["class_frequencies"] = {"identity(tr=2)": counts[2] / tot, "transposition(tr=0)": counts[0] / tot, "3-cycle(tr=-1)": counts[-1] / tot,
                                "chebotarev_expected": [1 / 6, 1 / 2, 1 / 3]}
    res["negative_coefficient_primes_for_L_rho_alone"] = nneg_single
    res["min_coeff_zeta_K"] = 1 + min(tr.values())
    res["min_coeff_rankin_selberg"] = min(abs(t) ** 2 for t in tr.values())
    res["min_coeff_L_rho"] = min(tr.values())
    # weight-1 form eta(z)eta(23z): coefficients a_n, compare at primes <= 3000
    N = 3001
    # q * prod (1-q^n)(1-q^{23n}) , truncated
    ser = [0] * N; ser[0] = 1
    def mul_one_minus(ser, e):
        for i in range(N - 1, e - 1, -1):
            ser[i] -= ser[i - e]
    for n in range(1, N):
        mul_one_minus(ser, n)
        if 23 * n < N:
            mul_one_minus(ser, 23 * n)
    a = [0] + ser[:N - 1]                         # multiply by q
    match = [(p, a[p], tr[p]) for p in primes if p < N - 1 and p != 23]
    res["eta_eta23_vs_frobenius_trace"] = dict(n_primes=len(match), all_equal=all(x == y for _, x, y in match),
                                              a2_a3_a5_a7=[a[2], a[3], a[5], a[7]])
    # Peter-Weyl weights on S3 (character table, exact)
    classes = {"1": 1, "(12)": 3, "(123)": 2}
    chars = {"triv": {"1": 1, "(12)": 1, "(123)": 1}, "sgn": {"1": 1, "(12)": -1, "(123)": 1}, "rho": {"1": 2, "(12)": 0, "(123)": -1}}
    pw = {}
    for C, sz in classes.items():
        pw[C] = {r: Fraction(sz, 6) * chars[r][C] for r in chars}            # 1_C = sum_rho  (|C|/|G|) conj(chi_rho(C)) chi_rho
    res["peter_weyl_weights_S3"] = {C: {r: str(w) for r, w in d.items()} for C, d in pw.items()}
    res["peter_weyl_all_nonneg_only_for_identity"] = {C: all(w >= 0 for w in d.values()) for C, d in pw.items()}
    # psi_RS(y) - y : Lambda_{rho x rho~}(p^k) = |tr rho(Frob^k)|^2 log p  (unramified p != 23)
    X = 10**6
    big = list(sp.primerange(2, X))
    psi = np.zeros(X + 1)
    def trk(p, t, k):
        # tr rho(g^k) from class of g:  identity->2 ; transposition: k odd ->0, k even ->2 ; 3-cycle: k%3==0 ->2 else -1
        if t == 2: return 2
        if t == 0: return 0 if k % 2 else 2
        return 2 if k % 3 == 0 else -1
    for p in big:
        if p == 23:
            continue
        if p in tr:
            t = tr[p]
        else:
            g = nmod_poly([c % p for c in f], p)
            degs = sorted(d.degree() for d, e in g.factor()[1])
            t = 2 if degs == [1, 1, 1] else (0 if degs == [1, 2] else -1)
        pk, k = p, 1
        lp = math.log(p)
        while pk <= X:
            psi[pk] += (trk(p, t, k) ** 2) * lp
            pk *= p; k += 1
    # ramified p=23 : local factor degree... contributes O(log 23) only; ignored (finite, bounded)
    cs = np.cumsum(psi)
    xs = np.arange(X + 1, dtype=float)
    ratio = np.zeros(X + 1); ratio[1:] = (cs[1:] - xs[1:]) / np.sqrt(xs[1:])
    win = {}
    for Y in (10**2, 10**3, 10**4):
        hi = min(int(Y ** 1.5), X)
        seg = ratio[Y:hi + 1]
        win["[%d,%d]" % (Y, hi)] = dict(max=float(seg.max()), min=float(seg.min()))
    res["psi_RS_minus_y_over_sqrt_y"] = win
    res["psi_RS_global"] = dict(max_1e3_to_1e6=float(ratio[1000:].max()), min_1e3_to_1e6=float(ratio[1000:].min()))
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Run F1/F2/F3 frontier probes and emit strict JSON")
    ap.add_argument("--out", default="ALPOGE_FRONTIERS_RECEIPT_repro.json", help="Output JSON path")
    cli_args = ap.parse_args()
    OUT["F1_K_ge_3"] = F1(); print("F1", round(time.time() - T0, 1), flush=True)
    OUT["F2_windows"] = F2(); print("F2", round(time.time() - T0, 1), flush=True)
    OUT["F3_nonabelian"] = F3(); print("F3", round(time.time() - T0, 1), flush=True)
    OUT["sigma_min_sawtooth_note"] = (
        "Because k = ceil((1 + delta/2) * sigma * U) jumps discontinuously, the finite-U criterion "
        "is non-monotone (sawtooth) in sigma; sigma_min_table and subpoly_sigma_min record a grid-bisection "
        "sign-change point accurate to ~3-5 significant digits."
    )
    out_path = Path(cli_args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(OUT, indent=1, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(OUT["F1_K_ge_3"]["lattice_table"]))
    print(json.dumps(OUT["F1_K_ge_3"]["K3_witness"]), json.dumps(OUT["F1_K_ge_3"]["K4_pairwise_compatible_max_scale_needed"]))
    print(json.dumps(OUT["F1_K_ge_3"]["psi_minus_x_over_sqrt_x"]))
    print(json.dumps(OUT["F2_windows"]["kernel_identity"]))
    print("tilted-tail theorem all hold:", OUT["F2_windows"]["tilted_tail_theorem_all_hold"])
    print(json.dumps(OUT["F2_windows"]["sigma_min_table"]))
    print(json.dumps(OUT["F2_windows"]["subpoly_sigma_min"]))
    print(json.dumps(OUT["F2_windows"]["detection_radius"]))
    print(json.dumps(OUT["F2_windows"]["single_mode_window"]))
    F3o = OUT["F3_nonabelian"]
    print(json.dumps({k: v for k, v in F3o.items()}))
