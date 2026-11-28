"""Exact T6 finite checks. Run with python -B verify_f23_and_delta.py.

Requires python-flint. The sole output is a deterministic JSON file alongside
this script. All logarithmic derivatives are divided by log(p), which is
positive for p prime. No logarithm or floating-point arithmetic is needed.
"""

import hashlib
import json
import math
from collections import Counter
from pathlib import Path
from tempfile import NamedTemporaryFile

import flint
from flint import fmpz_poly, nmod_poly


BOUND = 10_000
RECEIPT = Path(__file__).resolve().with_name("verify_f23_and_delta_receipt.json")
SAMPLE_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 59)
ONE = fmpz_poly([1])


def check(condition, message):
    """Keep checks active even with python -O."""
    if not condition:
        raise ArithmeticError(message)


def primes_up_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            for multiple in range(p * p, limit + 1, p):
                sieve[multiple] = 0
    return [p for p, flag in enumerate(sieve) if flag]


def euler_product(limit, dilation=1):
    """Product (1-q^(dilation*m)) up to q^limit by Euler's pentagonal theorem."""
    coeff = [0] * (limit + 1)
    coeff[0] = 1
    m = 1
    while dilation * m * (3 * m - 1) // 2 <= limit:
        for direction in (-1, 1):
            index = dilation * m * (3 * m + direction) // 2
            if index <= limit:
                coeff[index] = (-1) ** m
        m += 1
    return fmpz_poly(coeff)


def direct_eta_prefix(limit):
    coeff = [0] * (limit + 1)
    coeff[0] = 1
    for m in range(1, limit + 1):
        for n in range(limit, m - 1, -1):
            coeff[n] -= coeff[n - m]
    return coeff


def theta_counts(a, b, c, limit):
    """Count representations by a*x^2+b*x*y+c*y^2 including all signs."""
    det = 4 * a * c - b * b
    max_y = math.isqrt(4 * a * limit // det)
    result = [0] * (limit + 1)
    for y in range(-max_y, max_y + 1):
        radius = math.isqrt(4 * a * limit - det * y * y)
        min_x = -((radius + b * y) // (2 * a))
        max_x = (radius - b * y) // (2 * a)
        for x in range(min_x, max_x + 1):
            result[a * x * x + b * x * y + c * y * y] += 1
    return result


def q_series(limit):
    eta = euler_product(limit - 1)
    direct = direct_eta_prefix(min(256, limit - 1))
    check(all(eta[n] == val for n, val in enumerate(direct)), "Euler product prefix")
    f23_no_q = eta.mul_low(euler_product(limit - 1, 23), limit)
    delta_no_q = eta.pow_trunc(24, limit)
    f23 = [0] + [int(f23_no_q[n]) for n in range(limit)]
    tau = [0] + [int(delta_no_q[n]) for n in range(limit)]

    principal = theta_counts(1, 1, 6, limit)
    other = theta_counts(2, 1, 3, limit)
    for n in range(limit + 1):
        check(2 * f23[n] == principal[n] - other[n], f"class theta difference at {n}")

    # Independently reconstruct Delta from 1728 Delta = E4^3 - E6^2.
    e4 = [1] + [0] * limit
    e6 = [1] + [0] * limit
    for d in range(1, limit + 1):
        e4_incr, e6_incr = 240 * d**3, -504 * d**5
        for n in range(d, limit + 1, d):
            e4[n] += e4_incr
            e6[n] += e6_incr
    alternative = (fmpz_poly(e4).pow_trunc(3, limit + 1)
                   - fmpz_poly(e6).pow_trunc(2, limit + 1))
    for n, val in enumerate(tau):
        check(alternative[n] == 1728 * val, f"Delta Eisenstein check at {n}")
    return f23, tau


def local_power_sums(poly, max_k):
    """Coefficients of -T P'(T)/P(T), for P(0)=1 (Newton identities)."""
    check(poly[0] == 1, "bad local denominator constant")
    degree = poly.degree()
    sums = [0] * (max_k + 1)
    for k in range(1, max_k + 1):
        current = -k * int(poly[k])
        for j in range(1, min(k - 1, degree) + 1):
            current -= int(poly[j]) * sums[k - j]
        sums[k] = current
    return sums


def reciprocal_coeffs(poly, max_k):
    """Coefficients of 1/P(T) through max_k."""
    result = [1]
    for k in range(1, max_k + 1):
        result.append(-sum(int(poly[j]) * result[k-j]
                           for j in range(1, min(k, poly.degree()) + 1)))
    return result


def prime_data(p, f23, tau, limit):
    cubic = nmod_poly([-1, -1, 0, 1], p)
    unit, factors = cubic.factor()
    shape = sorted((int(f.degree()), int(m)) for f, m in factors)
    roots = [x for x in range(p) if ((x * x - 1) * x - 1) % p == 0]
    check(unit == 1 and sum(d * m for d, m in shape) == 3, f"factorization at {p}")
    check(len(roots) == sum(d == 1 for d, _ in shape), f"distinct roots at {p}")
    check(f23[p] == len(roots) - 1, f"eta / roots mismatch at {p}")
    if p == 23:
        check(roots == [3, 10] and shape == [(1, 1), (1, 2)], "ramification at 23")
        check(cubic == nmod_poly([-3, 1], p) * nmod_poly([-10, 1], p)**2,
              "ramification multiplicities at 23")
    else:
        check(all(m == 1 for _, m in shape), f"unexpected ramification at {p}")

    # The quadratic character of discriminant -23 is the Legendre symbol (p/23),
    # including p=2; it takes value 0 at the ramified prime.
    symbol = pow(p, 11, 23)
    chi = -1 if symbol == 22 else symbol
    linear = fmpz_poly([1, -1])
    pi_poly = fmpz_poly([1, -f23[p], chi])
    zeta_k_poly = ONE
    for degree, _ in shape:
        zeta_k_poly *= fmpz_poly([1] + [0] * (degree - 1) + [-1])
    check(zeta_k_poly == linear * pi_poly, f"Dedekind factorization at {p}")
    # Tensor permutation character calculation: rho x rho = 1 + sgn + rho.
    # At 23 this gives (1-T)^2, including both inertia-invariant lines.
    rs23_poly = linear * fmpz_poly([1, -chi]) * pi_poly
    if p == 23:
        check(pi_poly == linear and rs23_poly == linear**2, "inertia invariants at 23")

    max_k = 1
    while p ** (max_k + 1) <= limit:
        max_k += 1
    cycle_limit = max(6, max_k)
    k_log = local_power_sums(zeta_k_poly, cycle_limit)
    f_trace = local_power_sums(pi_poly, cycle_limit)
    f_rs = local_power_sums(rs23_poly, cycle_limit)
    for k in range(1, cycle_limit + 1):
        ded = sum(d for d, _ in shape if k % d == 0)
        check(k_log[k] == ded and ded >= 0, f"Dedekind weight at ({p},{k})")
        tensor = 2 if p == 23 else f_trace[k] ** 2
        check(f_rs[k] == tensor and tensor >= 0, f"f23 tensor weight at ({p},{k})")

    a, d = tau[p], p**11
    delta_poly = fmpz_poly([1, -a, d])
    # Tensor eigenvalues alpha^2, alpha beta, alpha beta, beta^2 in
    # arithmetic normalization. Scaling by p^(-11) centers the tensor at 1/2.
    tensor_poly = fmpz_poly([1, -d])**2 * fmpz_poly([1, 2*d-a*a, d*d])
    delta_log = local_power_sums(tensor_poly, max_k)
    u = [2, a]
    for k in range(2, max_k + 1):
        u.append(a * u[k-1] - d * u[k-2])
    delta_hecke = reciprocal_coeffs(delta_poly, max_k)
    eta_hecke = reciprocal_coeffs(pi_poly, max_k)
    ideal_counts = reciprocal_coeffs(zeta_k_poly, max_k)
    rows = []
    for k in range(1, max_k + 1):
        n = p ** k
        check(eta_hecke[k] == f23[n] and delta_hecke[k] == tau[n],
              f"Hecke q-coefficient at {n}")
        check(delta_log[k] == u[k]**2 and delta_log[k] >= 0, f"Delta tensor weight at {n}")
        rows.append([p, k, n, k_log[k], f_rs[k], u[k], delta_log[k], d**k])
    return roots, shape, rows, ideal_counts


def run():
    f23, tau = q_series(BOUND)
    primes = primes_up_to(BOUND)
    check(len(primes) == 1229 and primes[-1] == 9973, "prime sieve coverage")
    type_counts = Counter()
    prime_rows, power_rows = [], []
    euler_coeffs = [0] * (BOUND + 1)
    euler_coeffs[1] = 1
    for p in primes:
        roots, shape, rows, ideals = prime_data(p, f23, tau, BOUND)
        type_name = ",".join(f"{d}^{m}" for d, m in shape)
        type_counts[type_name] += 1
        prime_rows.append([p, roots, type_name, f23[p], tau[p]])
        power_rows.extend(rows)
        # Each index prime to p already built from smaller primes gets exactly
        # one extension by p^k. This is the truncated product of local zetas.
        for k, val in enumerate(ideals[1:], 1):
            power = p**k
            for cofactor in range(1, BOUND // power + 1):
                if cofactor % p:
                    euler_coeffs[power * cofactor] = val * euler_coeffs[cofactor]

    convolution = [0] * (BOUND + 1)
    for divisor in range(1, BOUND + 1):
        for n in range(divisor, BOUND + 1, divisor):
            convolution[n] += f23[divisor]
    check(euler_coeffs == convolution, "Dedekind ideal coefficients / divisor convolution")
    check(min(convolution) >= 0, "negative ideal count")
    check(len({row[2] for row in power_rows}) == len(power_rows), "duplicate prime power")
    power_rows.sort(key=lambda row: row[2])
    nonprime_powers = BOUND - len(power_rows)
    return {
        "status": "PASS",
        "schema": 1,
        "bound_inclusive": BOUND,
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "python_flint_version": flint.__version__,
        "flint_version": flint.__FLINT_VERSION__,
        "prime_count": len(primes),
        "prime_power_count": len(power_rows),
        "positive_integers_without_prime_power_representation": nonprime_powers,
        "largest_prime": primes[-1],
        "splitting_types_degree_caret_ramification_index": dict(sorted(type_counts.items())),
        "exact_checks": [
            "Finite eta product prefix through degree 256 vs Euler pentagonal formula.",
            "Through n=10000: 2*f23[n] equals theta(1,1,6)[n]-theta(2,1,3)[n].",
            "Through n=10000: 1728*Delta[n] equals (E4^3-E6^2)[n].",
            "At every p<=10000: distinct cubic roots by enumeration vs FLINT factorization and eta coefficient.",
            "Through n=10000: Dedekind Euler product coefficients vs 1*f23 Dirichlet convolution.",
            "At every p^k<=10000: Hecke prime-power q-coefficients of both forms.",
            "At every p^k<=10000: tensor-polynomial Delta log derivative vs squared real power trace / p^(11k).",
            "At each p<=10000: Dedekind and f23 tensor weights for k=1..max(6,floor(log_p(10000))).",
        ],
        "arithmetic_conventions": [
            "Each weight row is divided by positive log(p). All integers n>=1 outside prime powers have weight zero by Euler product.",
            "Delta is unitary normalized. The last two columns give an exact ratio in unreduced form; arithmetic trace is integral.",
            "At 23: (x-3)(x-10)^2, local standard denominator 1-T, Dedekind and full tensor denominator (1-T)^2.",
            "For unramified f23 and cubic Dedekind, cycle degrees divide 6. The degree sum is sum of f for distinct primes with f dividing k; ramification indices do not weight this sum.",
            "For any k>=1 and Delta, u_0=2,u_1=tau(p),u_k=tau(p)*u_(k-1)-p^11*u_(k-2) is integral. Its square divided by p^(11k) is nonnegative.",
        ],
        "requested_prime_sample_p_ap_Np": [
            [row[0], row[3], len(row[1])] for row in prime_rows if row[0] in SAMPLE_PRIMES
        ],
        "prime_columns": ["p", "distinct_roots", "factor_degrees^multiplicities", "a_f23", "tau"],
        "prime_rows": prime_rows,
        "power_columns": ["p", "k", "p^k", "dedekind_weight/log_p", "f23_tensor_weight/log_p",
                          "delta_arithmetic_trace", "delta_tensor_weight/log_p_numerator",
                          "delta_tensor_weight/log_p_denominator"],
        "power_rows": power_rows,
    }


if __name__ == "__main__":
    receipt = run()
    content = (json.dumps(receipt, indent=2, ensure_ascii=True) + "\n").encode("utf-8")
    with NamedTemporaryFile(dir=RECEIPT.parent, prefix=".t6-receipt-", delete=False) as temp:
        temp_path = Path(temp.name)
        temp.write(content)
    try:
        temp_path.replace(RECEIPT)
    finally:
        temp_path.unlink(missing_ok=True)
    print(f"PASS {receipt['prime_count']} primes, {receipt['prime_power_count']} prime powers")
    print(f"{RECEIPT.name} SHA256 {hashlib.sha256(content).hexdigest()}")
