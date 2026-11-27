"""Exact FLINT checks for the pole-count identities in the accompanying note."""
import json
import sys
from pathlib import Path
from flint import arb, ctx, fmpz, fmpz_poly

def check(cond, msg):
    if not cond:
        print(f"CHECK FAILED: {msg}", file=sys.stderr)
        sys.exit(1)

ctx.prec = 512
out = Path(__file__).with_name('w4_superosc_density_check.json')
z = fmpz_poly([0, 1])
def choose(n, k):
    v = fmpz(1)
    for j in range(1, k+1):
        v = v * (n-j+1) // j
    return v
rows = []
for n in (2, 3, 5, 8, 12):
    p = z**n * sum((fmpz_poly([choose(n+j-1,j)]) * (1-z)**j
                    for j in range(5*n+1)), fmpz_poly())
    for k in range(5*n+1):
        expected = (-1)**k * choose(n+k-1,k) * choose(6*n,5*n-k)
        check(p[n+k] == expected and p[n+k] != 0, f"coeff mismatch at n={n}, k={k}")
    check(p.degree() == 6*n, f"degree mismatch at n={n}")
    rows.append({'N': n, 'degree': int(p.degree()), 'nonzero_coefficients': 5*n+1})

def count(T, blocks):
    # K integer in this finite illustration; formula is valid for real K with floor(T*K).
    return 2*sum(max(0, min(5*N+1, T*K-N+1)) for K,N in blocks)

counts=[]
for T in (12, 24, 48, 96, 192):
    blocks=[(1,n) for n in range(2,T+1)]
    c=count(T, blocks)
    # All complete blocks n <= floor(T/6).
    lower=2*sum(5*n+1 for n in range(2,T//6+1))
    check(c >= lower, f"count below lower bound at T={T}")
    counts.append({'T': T, 'count': c, 'complete_block_lower_bound': lower})

# Verify a precise lower bound for the reciprocal pole weight on an entire block.
# b in [0,1], y in [q, 6*q+6], q>=1 gives |rho(rho-1)| <= 170*q^2.
checks=[]
for q in (1, 2, 10, 100):
    y=arb(6*q+6)
    upper=(arb(1)+y*y)  # |rho| |rho-1| <= 1+y^2
    bound=arb(170*q*q)
    check(upper <= bound, f"Arb upper bound exceeded at q={q}")
    checks.append({'q':q,'upper':str(upper),'bound':str(bound)})

payload={'precision_bits':ctx.prec,'polynomial_coefficient_checks':rows,
         'toy_K_one_counts':counts,'arb_weight_upper_bounds':checks,
         'scope':'Finite exact checks; the uniform asymptotic statements are proved separately in the note.'}
out.write_text(json.dumps(payload,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
print(out)
