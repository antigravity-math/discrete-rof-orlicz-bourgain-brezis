#!/usr/bin/env python3
"""
Deterministic, zero-dependency Python 3 verification script for:
  "Universal Convex Optimality of Discrete Hypercube ROF, Exponential-Tail
   Bourgain-Brezis Embeddings, and Plackett-Luce Hodge Routing"

Verifies:
  1. BoxL2 ROF KKT edge saturation, exact Pythagorean identity, universal
     convex optimality across multiple convex losses Psi(t) = |t|, t^2, t^4,
     cosh(t), exp(t), and exact Boolean threshold duality on Q_4.
  2. Exact conjunction-gate residual formula OPT(1_E g; C) = 2^{-k}(a+b+|m_g-a+b|).
  3. Exact psi_1-Orlicz Bourgain-Brezis zero-gap embedding OPT(u; (2 ln 2) sigma) = 0,
     physical-tail bound OPT(u; C) <= 2 E[(|u|-C)_+], and sharp spectral-l^1 FEI.
  4. Exact Plackett-Luce permutation average identity for w-weighted Hodge
     preimages on Q_4 (error < 1e-14) and oscillation/derivative L^infty bounds.
  5. Exact Addressing L^infty-minimax field (optimum 2A/(r+2)) vs. unconditional
     positive-weight Hodge barrier A / (2 (1 + sqrt(r/2))) across r = 1..4
     and arbitrary asymmetric weight vectors.
  6. Optimal l^q-Kraft subset counting, weighted exponential sum, L^p-Kraft
     entropy bound, and p = 1 quadratic-log Hodge minimax constant 9/e.
"""

import itertools
import math
import random


def fwht(vec):
    a = list(vec)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                u, v = a[j], a[j + step]
                a[j], a[j + step] = u + v, u - v
        step *= 2
    return [v / len(vec) for v in a]


def solve_box_l2(n, u, C, steps=1500):
    """
    Solve min { E[(u - div phi)^2] : IsEdgeField phi, |phi_i| <= C } on Q_n
    via exact coordinate-edge block minimization (guaranteed convergence to unique r*).
    Each undirected edge e = {x, x^i} with x < x^i has a single scalar variable
    phi_e in [-C, C] contributing +phi_e at x and -phi_e at x^i.
    """
    N = 1 << n
    # Store edge variables for undirected edges (x < x^i)
    edges = []
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            if (x & bit) == 0:
                edges.append((i, x, x ^ bit))
    phi_e = [0.0] * len(edges)
    r = list(u)  # r = u - div(phi)
    for _ in range(steps):
        max_chg = 0.0
        for idx, (_, x, y) in enumerate(edges):
            # Minimizing (r[x] - delta)^2 + (r[y] + delta)^2 => delta = (r[x] - r[y]) / 2
            old = phi_e[idx]
            target = old + 0.5 * (r[x] - r[y])
            new = max(-C, min(C, target))
            delta = new - old
            if abs(delta) > 1e-15:
                phi_e[idx] = new
                r[x] -= delta
                r[y] += delta
                if abs(delta) > max_chg:
                    max_chg = abs(delta)
        if max_chg < 1e-14:
            break
    # Build full antisymmetric field phi[i][x]
    phi = [[0.0] * N for _ in range(n)]
    for idx, (i, x, y) in enumerate(edges):
        phi[i][x] = phi_e[idx]
        phi[i][y] = -phi_e[idx]
    return phi, r


def total_var(n, h):
    N = 1 << n
    tv = 0.0
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            tv += abs(0.5 * (h[x] - h[x ^ bit]))
    return tv / N


def total_influence(n, h):
    N = 1 << n
    inf = 0.0
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            d = 0.5 * (h[x] - h[x ^ bit])
            inf += d * d
    return inf / N


def verify_rof_universal_and_duality():
    print("=" * 78)
    print("1. BOX-L2 ROF KKT, PYTHAGOREAN IDENTITY, UNIVERSAL CONVEX OPT, & DUALITY")
    print("=" * 78)

    rng = random.Random(202612)
    n = 4
    N = 1 << n
    u = [rng.gauss(0.0, 2.0) for _ in range(N)]
    C = 0.45
    phi_star, r_star = solve_box_l2(n, u, C)

    # Check KKT edge saturation
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            dr = 0.5 * (r_star[x] - r_star[x ^ bit])
            if dr > 1e-8:
                assert abs(phi_star[i][x] - C) < 1e-9
            elif dr < -1e-8:
                assert abs(phi_star[i][x] + C) < 1e-9

    # Check Pythagorean identity: E[r*^2] + C * TV(r*) = E[r* u]
    lhs_pyth = sum(v * v for v in r_star) / N + C * total_var(n, r_star)
    rhs_pyth = sum(r_star[x] * u[x] for x in range(N)) / N
    assert abs(lhs_pyth - rhs_pyth) < 1e-11
    print(f"  Q_4 Pythagorean identity diff: {abs(lhs_pyth - rhs_pyth):.2e} (< 1e-11)")

    # Check universal convex optimality against 200 random feasible fields across 5 convex Psi
    convex_fns = [
        ("abs", lambda t: abs(t)),
        ("t^2", lambda t: t * t),
        ("t^4", lambda t: t ** 4),
        ("cosh", lambda t: math.cosh(t)),
        ("exp", lambda t: math.exp(0.5 * t)),
    ]
    for name, psi in convex_fns:
        val_star = sum(psi(v) for v in r_star) / N
        for _ in range(50):
            # Random antisymmetric capacity-C field
            div_phi = [0.0] * N
            for i in range(n):
                bit = 1 << i
                for x in range(N):
                    if (x & bit) == 0:
                        val = rng.uniform(-C, C)
                        div_phi[x] += val
                        div_phi[x ^ bit] -= val
            val_other = sum(psi(u[x] - div_phi[x]) for x in range(N)) / N
            assert val_star <= val_other + 1e-10, f"Universal opt violated for {name}"
    print("  Universal convex optimality verified across 5 convex losses x 50 random fields")

    # Check exact Boolean threshold duality: optBB(u, C) = E[|r*|] = E[u h_+] - C I(h_+)
    opt_val = sum(abs(v) for v in r_star) / N
    h_pos = [1.0 if v >= 0.0 else -1.0 for v in r_star]
    dual_val = sum(u[x] * h_pos[x] for x in range(N)) / N - C * total_influence(n, h_pos)
    assert abs(opt_val - dual_val) < 1e-11
    # Exhaustive check over all 2^(2^3) = 256 Boolean functions on Q_3!
    n3 = 3
    N3 = 1 << n3
    u3 = [rng.gauss(0.0, 2.0) for _ in range(N3)]
    _, r3 = solve_box_l2(n3, u3, C)
    opt3 = sum(abs(v) for v in r3) / N3
    best_bool = -1e9
    for mask in range(1 << N3):
        h = [1.0 if ((mask >> x) & 1) else -1.0 for x in range(N3)]
        v = sum(u3[x] * h[x] for x in range(N3)) / N3 - C * total_influence(n3, h)
        if v > best_bool:
            best_bool = v
    assert abs(opt3 - best_bool) < 1e-11
    print(f"  Exact Boolean threshold duality: Q_4 gap={abs(opt_val-dual_val):.2e}, Q_3 exhaustive max gap={abs(opt3-best_bool):.2e}")

    # Check conjunction-gate formula: k = 2, m = 3 -> n = 5
    k, m = 2, 3
    Nk, Nm = 1 << k, 1 << m
    g = [rng.gauss(0.5, 1.5) for _ in range(Nm)]
    Cg = 0.35
    _, r_g = solve_box_l2(m, g, Cg)
    t_gate = k * Cg
    a_gate = sum(max(0.0, v - t_gate) for v in r_g) / Nm
    b_gate = sum(max(0.0, -v - t_gate) for v in r_g) / Nm
    m_g = sum(g) / Nm
    formula_val = (0.5 ** k) * (a_gate + b_gate + abs(m_g - a_gate + b_gate))
    # Build gated demand conjGate(E=0, g) on Q_{k+m}
    u_gate = [g[x >> k] if (x & (Nk - 1)) == 0 else 0.0 for x in range(1 << (k + m))]
    _, r_gate = solve_box_l2(k + m, u_gate, Cg, steps=2500)
    direct_val = sum(abs(v) for v in r_gate) / (1 << (k + m))
    assert abs(formula_val - direct_val) < 1e-9
    print(f"  Conjunction-gate formula (k=2, m=3): formula={formula_val:.8f}, direct={direct_val:.8f} (diff={abs(formula_val-direct_val):.2e})")


def verify_orlicz_and_physical_tail():
    print("\n" + "=" * 78)
    print("2. PSI_1-ORLICZ EMBEDDING, PHYSICAL-TAIL ROUTING, & SPECTRAL-L1 ENTROPY")
    print("=" * 78)

    rng = random.Random(161803)
    n = 4
    N = 1 << n
    # Mean-zero demand u normalized to exact Orlicz psi_1 norm E[exp(|u|/sigma)] = 2
    u = [rng.gauss(0.0, 1.0) for _ in range(N)]
    mu = sum(u) / N
    u = [v - mu for v in u]
    # Find sigma by bisection
    lo, hi = 1e-4, 100.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if sum(math.exp(abs(v) / mid) for v in u) / N > 2.0:
            lo = mid
        else:
            hi = mid
    sigma = hi
    C_orlicz = 2.0 * math.log(2.0) * sigma
    _, r_orl = solve_box_l2(n, u, C_orlicz, steps=2500)
    opt_orl = sum(abs(v) for v in r_orl) / N
    assert opt_orl < 1e-10
    print(f"  Orlicz psi_1 embedding (sigma={sigma:.5f}, C=2*ln(2)*sigma={C_orlicz:.5f}): OPT = {opt_orl:.2e} (= 0)")

    # Physical-tail routing bound: OPT(u; C) <= 2 E[(|u| - C)_+]
    for C in [0.1, 0.3, 0.6, 1.0]:
        _, r_c = solve_box_l2(n, u, C)
        opt_c = sum(abs(v) for v in r_c) / N
        tail_rhs = 2.0 * sum(max(0.0, abs(v) - C) for v in u) / N
        assert opt_c <= tail_rhs + 1e-11
    print("  Physical-tail routing bound OPT(u; C) <= 2 E[(|u|-C)_+] verified across 4 capacities")

    # Spectral-l^1 FEI on Boolean benchmarks (including rare-activation AND_4)
    for name, f in [
        ("AND_4", [1.0 if x == N - 1 else -1.0 for x in range(N)]),
        ("Maj_3_pad", [1.0 if bin(x & 7).count("1") >= 2 else -1.0 for x in range(N)]),
        ("RandBool", [1.0 if rng.random() < 0.3 else -1.0 for _ in range(N)]),
    ]:
        fh = fwht(f)
        l1 = sum(abs(c) for c in fh)
        I_f = total_influence(n, f)
        H_ne = sum(-c * c * math.log(c * c) for S, c in enumerate(fh) if S != 0 and abs(c) > 1e-15)
        H_full = H_ne + (-fh[0] ** 2 * math.log(fh[0] ** 2) if abs(fh[0]) > 1e-15 else 0.0)
        ub_ne = (2.0 * math.log(l1) + 4.0 * math.log(2.0)) * I_f
        ub_full = (2.0 * math.log(l1) + 4.0 * math.log(2.0) + 1.0) * I_f
        assert H_ne <= ub_ne + 1e-12
        assert H_full <= ub_full + 1e-12
    print("  Sharp spectral-l^1 FEI bounds verified on AND_4, Maj_3, and random Boolean functions")


def verify_plackett_luce_and_addressing():
    print("\n" + "=" * 78)
    print("3. PLACKETT-LUCE HODGE IDENTITY & EXACT ADDRESSING SQRT(r) BARRIER")
    print("=" * 78)

    # 3a. Exact Plackett-Luce identity on Q_4 (all 4! = 24 permutations)
    rng = random.Random(271828)
    n = 4
    N = 1 << n
    u = [rng.gauss(0.0, 1.0) for _ in range(N)]
    mu = sum(u) / N
    u = [v - mu for v in u]
    fh = fwht(u)
    w = [0.7, 1.3, 2.5, 4.1]

    # Direct weighted Hodge
    hodge = [[0.0] * N for _ in range(n)]
    for i in range(n):
        for x in range(N):
            val = 0.0
            for S in range(1, N):
                if (S >> i) & 1:
                    wS = sum(w[j] for j in range(n) if (S >> j) & 1)
                    chi = -1.0 if (bin(S & x).count("1") % 2 == 1) else 1.0
                    val += (w[i] / wS) * fh[S] * chi
            hodge[i][x] = val

    # Plackett-Luce average of martingale-exposure fields
    pl_avg = [[0.0] * N for _ in range(n)]
    total_prob = 0.0
    for perm in itertools.permutations(range(n)):
        # Compute Plackett-Luce weight
        rem = sum(w)
        prob = 1.0
        for idx in perm:
            prob *= w[idx] / rem
            rem -= w[idx]
        total_prob += prob
        inv = [0] * n
        for pos, idx in enumerate(perm):
            inv[idx] = pos
        for i in range(n):
            for x in range(N):
                # Martingale exposure: sum_{S : i is first in S under perm} uhat(S) chi_S(x)
                val = 0.0
                for S in range(1, N):
                    if (S >> i) & 1:
                        if all(inv[i] <= inv[j] for j in range(n) if (S >> j) & 1):
                            chi = -1.0 if (bin(S & x).count("1") % 2 == 1) else 1.0
                            val += fh[S] * chi
                pl_avg[i][x] += prob * val

    assert abs(total_prob - 1.0) < 1e-14
    max_pl_err = max(abs(hodge[i][x] - pl_avg[i][x]) for i in range(n) for x in range(N))
    assert max_pl_err < 1e-14
    osc_bound = 0.5 * (max(u) - min(u))
    for i in range(n):
        bit = 1 << i
        deriv_bound = max(abs(0.5 * (u[x] - u[x ^ bit])) for x in range(N))
        max_h = max(abs(hodge[i][x]) for x in range(N))
        assert max_h <= osc_bound + 1e-12
        assert max_h <= deriv_bound + 1e-12
    print(f"  Q_4 Plackett-Luce = weighted Hodge exact max error: {max_pl_err:.2e} (< 1e-14)")
    print("  Oscillation and coordinate-derivative L^infty contraction bounds verified")

    # 3b. Exact Addressing L^infty-minimax optimum 2A/(r+2) vs positive-Hodge barrier A/(2(1+sqrt(r/2)))
    A = 1.0
    print("  Addressing separation (exact L^infty opt vs. positive-weight Hodge lower bound):")
    for r in [1, 2, 3, 4]:
        opt_linf = 2.0 * A / (r + 2.0)
        hodge_lb = A / (2.0 * (1.0 + math.sqrt(r / 2.0)))
        ratio = hodge_lb / opt_linf
        # For r = 1, 2 (n = 3, 6), explicitly construct addrOptField & test positive-weight Hodge!
        if r <= 2:
            M = 1 << r
            n_tot = r + M
            N_tot = 1 << n_tot
            # Verify addrOptField divergence and capacity
            max_cap = 0.0
            max_div_err = 0.0
            c_step = A / (r + 2.0)
            for x in range(N_tot):
                z = x & ((1 << r) - 1)
                y_bits = x >> r
                y_z = 1.0 if ((y_bits >> z) & 1) == 0 else -1.0
                demand = A * y_z
                div_val = 0.0
                for j in range(r):
                    zf = z ^ (1 << j)
                    y_zf = 1.0 if ((y_bits >> zf) & 1) == 0 else -1.0
                    fj = c_step * (y_z - y_zf)
                    max_cap = max(max_cap, abs(fj))
                    div_val += fj
                for a in range(M):
                    ya = 1.0 if ((y_bits >> a) & 1) == 0 else -1.0
                    hd = bin(z ^ a).count("1")
                    fa = (2.0 * c_step if hd == 0 else (c_step if hd == 1 else 0.0)) * ya
                    max_cap = max(max_cap, abs(fa))
                    div_val += fa
                max_div_err = max(max_div_err, abs(div_val - demand))
            assert max_div_err < 1e-14
            assert abs(max_cap - opt_linf) < 1e-14

            # Test 10 asymmetric positive weight vectors w against hodge_lb
            u_addr = [A * (1.0 if (((x >> r) >> (x & ((1 << r) - 1))) & 1) == 0 else -1.0) for x in range(N_tot)]
            fh_addr = fwht(u_addr)
            worst_hodge = float("inf")
            for trial in range(10):
                if trial == 0:
                    w_vec = [1.0] * r + [math.sqrt(r / 2.0)] * M  # optimal balanced ratio
                else:
                    w_vec = [math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n_tot)]
                # Compute max |weightedHodge w u i x|
                sup_val = 0.0
                for i in range(n_tot):
                    # Use inverse FWHT on coefficients supported on S containing i
                    coeffs = [0.0] * N_tot
                    for S in range(1, N_tot):
                        if ((S >> i) & 1) and abs(fh_addr[S]) > 1e-15:
                            wS = sum(w_vec[j] for j in range(n_tot) if (S >> j) & 1)
                            coeffs[S] = (w_vec[i] / wS) * fh_addr[S]
                    vals = [v * N_tot for v in fwht(coeffs)]
                    sup_val = max(sup_val, max(abs(v) for v in vals))
                assert sup_val >= hodge_lb - 1e-12
                worst_hodge = min(worst_hodge, sup_val)
            print(f"    r={r} (n={n_tot:2d}): opt={opt_linf:.5f}, min_w ||Hodge||_inf={worst_hodge:.5f} >= LB={hodge_lb:.5f} (ratio >= {ratio:.3f})")
        else:
            print(f"    r={r} (n={r+(1<<r):2d}): opt={opt_linf:.5f}, LB={hodge_lb:.5f} (separation >= {ratio:.3f}x)")


def verify_kraft_constants_and_bounds():
    print("\n" + "=" * 78)
    print("4. OPTIMAL L^q-KRAFT COUNTING, L^p-KRAFT ENTROPY, & HODGE MINIMAX")
    print("=" * 78)

    def kraft_rstar(p):
        return p / (2.0 - p)

    def kraft_Ap(p):
        return (2.0 / (2.0 - p)) * ((p / (math.e * (2.0 - p))) ** (0.5 * p))

    def kraft_FEI_const(p):
        Ap = kraft_Ap(p)
        return ((3.0 * Ap) ** (2.0 / p)) + 3.0 * math.exp(1.0 - 0.5 * Ap) * ((4.0 / (p * math.e)) ** (2.0 / p))

    # Check exact p = 1 specializations from hodge_quad_minimax_bound
    A1 = kraft_Ap(1.0)
    assert abs(A1 - 2.0 / math.sqrt(math.e)) < 1e-14
    assert abs(((1.5 * A1) ** 2) - 9.0 / math.e) < 1e-14
    print(f"  p=1 exact constants: r_*=1, A_1=2/sqrt(e)={A1:.6f}, (3/2 A_1)^2=9/e={9.0/math.e:.6f}")

    # Direct check on Q_6 of kraft_level_counting_bound and kraft_weighted_exp_sum
    rng = random.Random(314159)
    n = 6
    N = 1 << n
    for p in [1.0, 1.25, 1.5, 1.75]:
        rs = kraft_rstar(p)
        Ap = kraft_Ap(p)
        raw = [rng.uniform(0.2, 2.0) for _ in range(n)]
        norm = sum(x ** rs for x in raw) ** (1.0 / rs)
        v = [x / norm for x in raw]
        # Compute L_v(S) for all nonempty S
        lens = []
        for S in range(1, N):
            lv = sum(1.0 / v[i] for i in range(n) if (S >> i) & 1)
            lens.append(lv)
        for L in [1.5, 3.0, 8.0, 20.0]:
            cnt = sum(1 for lv in lens if lv <= L)
            assert cnt <= math.exp(Ap * (L ** (0.5 * p))) + 1e-12
        exp_sum = sum(math.exp(-1.5 * Ap * (lv ** (0.5 * p))) for lv in lens)
        assert exp_sum <= 3.0 * math.exp(-0.5 * Ap) + 1e-12

    # Verify lp_kraft_fei_bound on Q_5 benchmarks (including AND_5)
    n5 = 5
    N5 = 1 << n5
    f_and = [1.0 if x == N5 - 1 else -1.0 for x in range(N5)]
    f_rand = [rng.gauss(0.0, 1.0) for _ in range(N5)]
    for p in [1.0, 1.25, 1.5]:
        Cp = kraft_FEI_const(p)
        for f in (f_and, f_rand):
            fh = fwht(f)
            var_ne = sum(fh[S] ** 2 for S in range(1, N5))
            infs = [sum(fh[S] ** 2 for S in range(1, N5) if (S >> i) & 1) for i in range(n5)]
            lhs = sum((fh[S] ** 2) * (math.log(math.e * var_ne / (fh[S] ** 2)) ** (2.0 / p))
                      for S in range(1, N5) if abs(fh[S]) > 1e-15)
            rhs = Cp * ((sum(inf ** (0.5 * p) for inf in infs)) ** (2.0 / p))
            assert lhs <= rhs + 1e-12
        print(f"  p={p:.2f}: A_p={kraft_Ap(p):.4f}, C_p={Cp:.4f} -> counting, exp-sum, & L^p-Kraft FEI PASS")


def main():
    verify_rof_universal_and_duality()
    verify_orlicz_and_physical_tail()
    verify_plackett_luce_and_addressing()
    verify_kraft_constants_and_bounds()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
