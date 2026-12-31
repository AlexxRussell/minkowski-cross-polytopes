"""100% standalone -O-safe independent verifier for:
  1. theory/cert_M6_ord.json  (|G| <= 1315 on (Z/6Z)^7)
  2. theory/cert_M7_ord.json  (|G| <= 1148 on (Z/7Z)^7)
  3. theory/cert_M9_ord.json  (|G| <= 1515 on (Z/9Z)^7)
  4. Witnesses [7,4]_5 max d_Lee = 4 and [7,3]_7 max d_Lee = 7
Zero `assert` statements! Every violation raises RuntimeError (safe under `python3 -O`).
Zero imports from highspy / cvxpy / scipy! Pure stdlib + python-flint Arb 192-bit ball arithmetic.
"""
import json, math, hashlib, os
from itertools import combinations_with_replacement as reps, product
from collections import Counter
from fractions import Fraction
import flint

BASE = os.path.dirname(os.path.abspath(__file__))

def must(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

def orb_size(n, M, w):
    c = Counter(w)
    p = math.factorial(n)
    for v in c.values():
        p //= math.factorial(v)
    s = 1
    for x in w:
        if x != 0 and 2 * x != M:
            s *= 2
    return p * s

def verify_delsarte_cert(fname, expected_max):
    path = f"{BASE}/{fname}"
    with open(path) as fp:
        data = json.load(fp)
    n = int(data["n"])
    M = int(data["M"])
    mode = data["mode"]
    denom = int(data["denom"])
    must(mode == "ord", f"Unexpected mode {mode}")
    must(n == 7 and M >= 2 and denom > 0, f"Invalid header in {fname}")
    H = M // 2
    all_orbits = list(reps(range(H + 1), n))
    o_ix = {w: i for i, w in enumerate(all_orbits)}
    c_map = [0] * len(all_orbits)
    for orb, ci in zip(data["orbits"], data["coeffs_int"]):
        wt = tuple(orb)
        must(len(wt) == n and wt == tuple(sorted(wt)) and all(0 <= x <= H for x in wt), f"Bad orbit {wt}")
        must(isinstance(ci, int) and ci >= 0, f"Negative or non-int coeff {ci} at {wt}")
        idx = o_ix[wt]
        must(c_map[idx] == 0, f"Duplicate orbit {wt}")
        c_map[idx] = ci
    must(c_map[0] == denom, f"c_0={c_map[0]} != denom={denom}")
    # Exact integer evaluation of f(0) and rational upper bound
    f0_exact = sum(orb_size(n, M, all_orbits[i]) * c_map[i] for i in range(len(all_orbits)))
    must(str(f0_exact) == data["f0_int"], f"f0 mismatch: {f0_exact} vs {data['f0_int']}")
    bd_frac = Fraction(f0_exact, denom)
    must(int(bd_frac) == data["floor_bound"] and int(bd_frac) <= expected_max, f"Bound {float(bd_frac)} > {expected_max}")

    # 192-bit Arb exact evaluation of f(x) on ALL bad orbits (sum(x) >= M) AND x = 0 control
    flint.ctx.prec = 192
    pi_arb = flint.arb.pi()
    Wa = [[(flint.arb(2 * xv * v) * pi_arb / M).cos() * (1 if (v == 0 or (M % 2 == 0 and v == H)) else 2)
           for v in range(H + 1)] for xv in range(H + 1)]
    levels = [list(reps(range(H + 1), l)) for l in range(n + 1)]
    lev_ix = [{w: i for i, w in enumerate(levels[l])} for l in range(n + 1)]
    trans = [[[lev_ix[l + 1][tuple(sorted(w + (v,)))] for w in levels[l]]
              for v in range(H + 1)] for l in range(n)]
    c_arb = [flint.arb(ci) for ci in c_map]
    bad = [i for i, w in enumerate(all_orbits) if sum(w) >= M]
    worst_up = -1e100
    worst_w = None
    for i in [0] + bad:
        x = all_orbits[i]
        cur = [flint.arb(1)]
        for l in range(n):
            nxt = [flint.arb(0)] * len(levels[l + 1])
            wx = Wa[x[l]]
            for v in range(H + 1):
                wv = wx[v]
                tr = trans[l][v]
                for oi, val in enumerate(cur):
                    nxt[tr[oi]] += val * wv
            cur = nxt
        fx = flint.arb(0)
        for ki, ci in enumerate(c_map):
            if ci:
                fx += cur[ki] * c_arb[ki]
        if i == 0:
            must(fx.contains(flint.arb(f0_exact)), f"Origin Arb mismatch: {fx} vs {f0_exact}")
        else:
            must(fx < flint.arb(0), f"Non-negative f(x) at {x}: {fx}")
            up = math.nextafter(float(fx.upper()), math.inf)
            if up > worst_up:
                worst_up = up
                worst_w = x
    print(f"PASS {fname}: M={M} |G|<={int(bd_frac)} ({float(bd_frac):.6f}) checked_bad={len(bad)} "
          f"max_up/D={math.nextafter(worst_up/denom, math.inf):.3e} at {worst_w} sha256={sha256_file(path)[:16]}...")
    return {
        "file": fname, "sha256": sha256_file(path), "M": M,
        "floor_bound": int(bd_frac), "upper_bound": str(bd_frac),
        "checked_bad_orbits": len(bad), "max_fx_upper_over_denom": math.nextafter(worst_up / denom, math.inf),
        "worst_orbit": list(worst_w),
    }

def verify_code_witness(p, k, mat, expected_min):
    lee = [min(x, p - x) for x in range(p)]
    r = len(mat[0])
    mw = 10**9
    cnt = 0
    for c in product(range(p), repeat=k):
        if not any(c): continue
        cnt += 1
        w = sum(lee[x] for x in c) + sum(lee[sum(c[i] * mat[i][j] for i in range(k)) % p] for j in range(r))
        if w < mw: mw = w
    must(mw == expected_min, f"Code [{k+r},{k}]_{p} min_Lee={mw} != {expected_min}")
    print(f"PASS [{k+r},{k}]_{p} sharp witness: checked={cnt} nonzero words, min_Lee={mw}/{p}")

res = [
    verify_delsarte_cert("cert_M6_ord.json", 1315),
    verify_delsarte_cert("cert_M7_ord.json", 1148),
    verify_delsarte_cert("cert_M9_ord.json", 1515),
]
verify_code_witness(5, 4, [[4, 3, 0], [2, 1, 0], [1, 1, 4], [3, 0, 1]], 4)
verify_code_witness(7, 3, [[0, 2, 3, 3], [4, 6, 6, 4], [5, 6, 4, 6]], 7)

candidates = [
    "cert_M6_ord.json", "cert_M7_ord.json", "cert_M9_ord.json",
    "short_perp_bounds.py", "replay_witnesses.py",
]
hashes = {fn: sha256_file(f"{BASE}/{fn}") for fn in candidates if os.path.isfile(f"{BASE}/{fn}")}
with open(f"{BASE}/certs_receipt.json", "w") as fp:
    json.dump({"delsarte_certs": res, "sha256": hashes}, fp, indent=2)
print("Wrote certs_receipt.json (all checks PASSED under 192-bit Arb, zero assert statements).")
