#!/usr/bin/env python3
"""
Verifier A (Primary Zero-Float Stdlib Verifier) for C_100 (m_Delta(R^2)).
100% Python stdlib exact integer arithmetic -- ZERO floats, ZERO math.sqrt, ZERO third-party libs.

Verifies from an exact integer certificate JSON:
  1. Exact Q(sqrt(33)) squared distances, unit edges, and complete list of unit equilateral triangles.
  2. Exact E(2) congruence zero-sum for every subset class of size >= 3 via canonical ordered-frame
     distance signatures in Q(sqrt(33)) (zero floating-point geometry!).
  3. Exact singleton sum K and exact pair-distance totals w_d across all distinct distances.
  4. Exact integer maximum B = max_{M in A} P(M) over all triangle-free subsets via exact integer SOS-DP.
  5. Exact zero-float certification of H(k) = a0 + sum_d w_d J_0(k r_d) >= 0 for ALL k in [0, inf):
       - Elementary ODE energy E(x) = (1 + 1/(4x^2)) x J_0(x)^2 + (d/dx(sqrt(x) J_0(x)))^2
         with exact alternating-series proof E(1) < 3/4 => |J_0(x)| < sqrt(3/(4x)) for x >= 1,
         certifying the tail k >= T in exact integer arithmetic.
       - Integer-center alternating J_0(c), J_1(c) power series + degree-20 Bessel ODE Taylor
         recurrence + adaptive dyadic bisection with exact second-derivative bound |J_0''| <= 1/2
         certifying [0, T].
  6. Exact integer quadratic Bochner-Fourier inequality Q2*p^2 + (K - a0)*p*q >= B*q^2 => C_100 <= p/q.
"""
import ast
import json
import math
import sys
from collections import defaultdict

PREC_BITS = 128
SCALE = 1 << PREC_BITS


def ast_audit_zero_float(filepath):
    """Self-audit: verify this file contains zero float literals, zero float(), zero math.sqrt."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Forbidden float() reference at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in ("sqrt", "cos", "sin", "exp", "log"):
            raise AssertionError(f"Forbidden floating math.{node.attr} at line {node.lineno}")


def sqdist_q33(p, q):
    """Exact 144*|p - q|^2 = P + Q*sqrt(33) in Z[omega, eta], returning (P, Q)."""
    a = p[0] - q[0]
    b = p[1] - q[1]
    c = p[2] - q[2]
    e = p[3] - q[3]
    A = 12 * a + 6 * b + 10 * c + 5 * e
    D = 6 * b + 5 * e
    G = 2 * c + e
    P = A * A + 33 * e * e + 3 * D * D + 11 * G * G
    Q = 2 * (D * G - A * e)
    return (P, Q)


def is_collinear_q33(d_ab, d_ac, d_bc):
    """Exact Q(sqrt(33)) Heron collinearity test: (d_ab + d_ac - d_bc)^2 == 4 * d_ab * d_ac!"""
    # In Z[sqrt(33)], (p1 + q1*s33)*(p2 + q2*s33) = (p1*p2 + 33*q1*q2) + (p1*q2 + q1*p2)*s33
    p1 = d_ab[0] + d_ac[0] - d_bc[0]
    q1 = d_ab[1] + d_ac[1] - d_bc[1]
    lhs_p = p1 * p1 + 33 * q1 * q1
    lhs_q = 2 * p1 * q1
    rhs_p = 4 * (d_ab[0] * d_ac[0] + 33 * d_ab[1] * d_ac[1])
    rhs_q = 4 * (d_ab[0] * d_ac[1] + d_ab[1] * d_ac[0])
    return lhs_p == rhs_p and lhs_q == rhs_q


def canonical_frame_signature(dist_mat, mask):
    """100% exact, zero-float E(2)-congruence invariant in Q(sqrt(33))!
    For any subset S of size >= 3:
      - If S contains 3 non-collinear points, every ordered non-collinear triple (u, v, w) determines
        the position of every other point x in R^2 UNIQUELY by its 3 squared distances (d(x,u), d(x,v), d(x,w))!
        Hence the sorted multiset of distance-triples plus the 3 mutual anchor distances is a COMPLETE
        exact E(2)-isometry invariant (up to reflection, which is in E(2)!).
      - If S is collinear, every ordered pair (u, v) determines every other point x uniquely by (d(x,u), d(x,v))!
    Taking the lexicographical minimum over all eligible anchor frames yields a canonical exact key."""
    verts = [i for i in range(len(dist_mat)) if (mask >> i) & 1]
    k = len(verts)
    assert k >= 3
    best = None
    # Check for non-collinear triples
    found_noncol = False
    for ia in range(k):
        u = verts[ia]
        for ib in range(k):
            if ib == ia:
                continue
            v = verts[ib]
            d_uv = dist_mat[u][v]
            for ic in range(k):
                if ic == ia or ic == ib:
                    continue
                w = verts[ic]
                d_uw = dist_mat[u][w]
                d_vw = dist_mat[v][w]
                if is_collinear_q33(d_uv, d_uw, d_vw):
                    continue
                found_noncol = True
                frame = (d_uv, d_uw, d_vw)
                rem = sorted(
                    (dist_mat[x][u], dist_mat[x][v], dist_mat[x][w])
                    for x in verts if x != u and x != v and x != w
                )
                sig = (1, k, frame, tuple(rem))
                if best is None or sig < best:
                    best = sig
    if found_noncol:
        return best
    # All points collinear: anchor on every ordered pair (u, v)
    for ia in range(k):
        u = verts[ia]
        for ib in range(k):
            if ib == ia:
                continue
            v = verts[ib]
            frame = (dist_mat[u][v],)
            rem = sorted((dist_mat[x][u], dist_mat[x][v]) for x in verts if x != u and x != v)
            sig = (0, k, frame, tuple(rem))
            if best is None or sig < best:
                best = sig
    return best


def verify_ode_energy_constant():
    """Exact alternating-series proof that E(1) = (5/4) J_0(1)^2 + (J_0(1)/2 - J_1(1))^2 < 3/4.
    Hence for all x >= 1, x J_0(x)^2 <= E(x) <= E(1) < 3/4, so |J_0(x)| < sqrt(3/(4x))."""
    # J_0(1) = sum_{m>=0} (-1)^m / (4^m (m!)^2)
    # 4 terms (m=0..3) gives lower bound: 1 - 1/4 + 1/64 - 1/2304 = 1763/2304
    # 5 terms (m=0..4) gives upper bound: 1763/2304 + 1/147456 = 112833/147456
    # Verify exact denominators: 4^3 * 36 = 2304, 4^4 * 576 = 147456
    D = 1474560  # LCM of 147456 and 1474560 (= 2 * 4^4 * 4! * 5! = 2 * 256 * 24 * 120 = 1474560)
    j0_lo = D - (D // 4) + (D // 64) - (D // 2304)                  # exact lower bound * D
    j0_hi = j0_lo + (D // 147456)                                   # exact upper bound * D
    # J_1(1) = (1/2) sum_{m>=0} (-1)^m / (4^m m! (m+1)!)
    # 4 terms (m=0..3): 1/2 - 1/16 + 1/384 - 1/18432
    # 5 terms (m=0..4): + 1/1474560
    j1_lo = (D // 2) - (D // 16) + (D // 384) - (D // 18432)
    j1_hi = j1_lo + (D // 1474560)
    # v'(1) = J_0(1)/2 - J_1(1) in [(j0_lo - 2*j1_hi)/(2D), (j0_hi - 2*j1_lo)/(2D)]
    vp_lo_2D = j0_lo - 2 * j1_hi
    vp_hi_2D = j0_hi - 2 * j1_lo
    vp_abs_2D = max(abs(vp_lo_2D), abs(vp_hi_2D))
    # E(1) * 4 D^2 = 5 * (J_0(1)*D)^2 + (2*D*v'(1))^2 <= 5 * j0_hi^2 + vp_abs_2D^2
    # Must be strictly < (3/4) * 4 D^2 = 3 * D^2!
    lhs = 5 * j0_hi * j0_hi + vp_abs_2D * vp_abs_2D
    rhs = 3 * D * D
    assert lhs < rhs, f"E(1) bound failed: {lhs} >= {rhs}"
    return lhs, rhs


def radius_interval_scaled(P, Q):
    s33_in = 33 * SCALE * SCALE
    s33_lo = math.isqrt(s33_in)
    s33_hi = s33_lo + (1 if s33_lo * s33_lo < s33_in else 0)
    if Q >= 0:
        num_lo = P * SCALE + Q * s33_lo
        num_hi = P * SCALE + Q * s33_hi
    else:
        num_lo = P * SCALE + Q * s33_hi
        num_hi = P * SCALE + Q * s33_lo
    a_lo = (num_lo * SCALE) // 144
    a_hi = (num_hi * SCALE + 143) // 144
    r_lo = math.isqrt(a_lo)
    r_hi = math.isqrt(a_hi)
    if r_hi * r_hi < a_hi:
        r_hi += 1
    return r_lo, r_hi


def j0_j1_center_series(c_int):
    if c_int == 0:
        return (SCALE, SCALE), (0, 0)
    g_bits = (8 * c_int) // 5 + 80
    SH = 1 << (PREC_BITS + g_bits)
    c2 = c_int * c_int

    t_lo = SH
    t_hi = SH
    s_lo = SH
    s_hi = SH
    m = 0
    while True:
        m += 1
        den = 4 * m * m
        t_lo = (t_lo * c2) // den
        t_hi = (t_hi * c2 + den - 1) // den
        if m & 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
        if 4 * m * m > c2 and t_hi <= (1 << (g_bits - 20)):
            if (m + 1) & 1:
                s_lo -= t_hi
            else:
                s_hi += t_hi
            break
    j0_lo = s_lo >> g_bits
    j0_hi = (s_hi + (1 << g_bits) - 1) >> g_bits

    t_lo = (SH * c_int) // 2
    t_hi = (SH * c_int + 1) // 2
    s_lo = t_lo
    s_hi = t_hi
    m = 0
    while True:
        m += 1
        den = 4 * m * (m + 1)
        t_lo = (t_lo * c2) // den
        t_hi = (t_hi * c2 + den - 1) // den
        if m & 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
        if 4 * m * (m + 1) > c2 and t_hi <= (1 << (g_bits - 20)):
            if (m + 1) & 1:
                s_lo -= t_hi
            else:
                s_hi += t_hi
            break
    j1_lo = s_lo >> g_bits
    j1_hi = (s_hi + (1 << g_bits) - 1) >> g_bits
    return (j0_lo, j0_hi), (j1_lo, j1_hi)


def build_taylor_table(c_max, deg=20):
    table = []
    for c in range(c_max + 1):
        if c == 0:
            A = [(0, 0)] * (deg + 1)
            fact2 = 1
            pow4 = 1
            for k in range(deg // 2 + 1):
                if k > 0:
                    fact2 *= k * k
                    pow4 *= 4
                den = pow4 * fact2
                if k & 1:
                    A[2 * k] = (-((SCALE + den - 1) // den), -(SCALE // den))
                else:
                    A[2 * k] = (SCALE // den, (SCALE + den - 1) // den)
            table.append(A)
        else:
            (j0_lo, j0_hi), (j1_lo, j1_hi) = j0_j1_center_series(c)
            A = [(0, 0)] * (deg + 1)
            A[0] = (j0_lo, j0_hi)
            A[1] = (-j1_hi, -j1_lo)
            for n in range(deg - 1):
                den = c * (n + 2) * (n + 1)
                a1_lo, a1_hi = A[n + 1]
                a0_lo, a0_hi = A[n]
                am_lo, am_hi = A[n - 1] if n >= 1 else (0, 0)
                num_lo = -(n + 1) * (n + 1) * a1_hi - c * a0_hi - am_hi
                num_hi = -(n + 1) * (n + 1) * a1_lo - c * a0_lo - am_lo
                A[n + 2] = (num_lo // den, (num_hi + den - 1) // den)
            table.append(A)
    return table


def eval_j0_interval_scaled(x_lo, x_hi, taylor_table, deg=20):
    x_mid = (x_lo + x_hi) // 2
    rad_x = (x_hi - x_lo + 1) // 2
    c = (x_mid + (SCALE >> 1)) // SCALE
    s = x_mid - c * SCALE
    A = taylor_table[c]
    acc_lo, acc_hi = A[deg]
    for n in range(deg - 1, -1, -1):
        if s >= 0:
            p_lo = (acc_lo * s) // SCALE
            p_hi = (acc_hi * s + SCALE - 1) // SCALE
        else:
            p_lo = (acc_hi * s) // SCALE
            p_hi = (acc_lo * s + SCALE - 1) // SCALE
        acc_lo = p_lo + A[n][0]
        acc_hi = p_hi + A[n][1]
    rem_den = (1 << (deg + 1)) * math.factorial(deg + 1)
    rem = (SCALE + rem_den - 1) // rem_den + rad_x
    return acc_lo - rem, acc_hi + rem


def verify_certificate(cert_path):
    ast_audit_zero_float(__file__)
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    probes = cert["probes"]
    assert len(probes) == 1
    pts = [tuple(p) for p in probes[0]]
    N = len(pts)
    assert len(set(pts)) == N, "Duplicate probe vertices"

    # 1. Exact Q(sqrt(33)) distances & unit equilateral triangles
    dist_mat = [[sqdist_q33(pts[i], pts[j]) for j in range(N)] for i in range(N)]
    tris = []
    for i in range(N):
        for j in range(i + 1, N):
            if dist_mat[i][j] != (144, 0):
                continue
            for k in range(j + 1, N):
                if dist_mat[i][k] == (144, 0) and dist_mat[j][k] == (144, 0):
                    tris.append((i, j, k))
    tri_masks = [(1 << i) | (1 << j) | (1 << k) for (i, j, k) in tris]

    # 2. Validate terms: exact integers, no empty mask, no forbidden triangle mask,
    #    exact singleton sum K, exact pair totals w_d, exact zero-sum on all size >= 3 classes!
    terms = cert["terms"][0]
    K_check = 0
    w_by_dist = defaultdict(int)
    class_sums = defaultdict(int)
    seen_masks = set()

    for m, c in terms:
        assert isinstance(m, int) and isinstance(c, int), "Non-integer term"
        assert 1 <= m < (1 << N), f"Out-of-range mask {m}"
        assert m not in seen_masks, f"Duplicate mask {m}"
        seen_masks.add(m)
        pc = m.bit_count()
        if pc == 1:
            K_check += c
        elif pc == 2:
            verts = [i for i in range(N) if (m >> i) & 1]
            w_by_dist[dist_mat[verts[0]][verts[1]]] += c
        else:
            for tm in tri_masks:
                assert (m & tm) != tm, f"Forbidden triangle in higher term {m}"
            sig = canonical_frame_signature(dist_mat, m)
            class_sums[sig] += c

    for sig, total in class_sums.items():
        assert total == 0, f"Non-zero congruence class sum {total} for signature {sig}"

    K_int = cert["K_int"]
    assert K_check == K_int and K_int > 0
    dists = [tuple(x) for x in cert["dists"]]
    w_int = cert["w_int"]
    assert len(dists) == len(w_int)
    for d, w in zip(dists, w_int):
        assert w_by_dist[d] == w
    for d, w in w_by_dist.items():
        if w != 0:
            assert d in dists

    # 3. Exact integer SOS-DP over all 2^N subsets, checking maximum over all triangle-free masks!
    f = [0] * (1 << N)
    for m, c in terms:
        f[m] += c
    for bit in range(N):
        step = 1 << bit
        stride = step << 1
        for mask in range(0, 1 << N, stride):
            for j in range(step):
                f[mask + step + j] += f[mask + j]

    # Mark inadmissible masks via bitmask DP
    bad = bytearray(1 << N)
    for tm in tri_masks:
        bad[tm] = 1
    for bit in range(N):
        step = 1 << bit
        stride = step << 1
        for mask in range(0, 1 << N, stride):
            for j in range(step):
                if bad[mask + j]:
                    bad[mask + step + j] = 1

    adm_count = 0
    B_check = None
    for m in range(1 << N):
        if not bad[m]:
            adm_count += 1
            v = f[m]
            if B_check is None or v > B_check:
                B_check = v
    assert B_check == cert["B_tot"], f"B mismatch: {B_check} != {cert['B_tot']}"

    # 4. Exact zero-float Fourier certification on [0, inf)
    lhs_e1, rhs_e1 = verify_ode_energy_constant()
    a0_int = cert["a0_int"]
    assert a0_int > 0
    r_ints = [radius_interval_scaled(P, Q) for (P, Q) in dists]
    r_min_lo = min(r[0] for r in r_ints)
    r_max_hi = max(r[1] for r in r_ints)
    T_cert = cert["T_cert"]

    # Tail check: r_min * T >= 1 and 3 * S_tail^2 <= 4 * a0^2 * SCALE^2 * T
    assert r_min_lo * T_cert >= SCALE
    S_tail_hi = 0
    for (r_lo, _), w in zip(r_ints, w_int):
        if w == 0:
            continue
        q_hi = (SCALE * SCALE * SCALE + r_lo - 1) // r_lo
        inv_sr_hi = math.isqrt(q_hi) + 1
        S_tail_hi += abs(w) * inv_sr_hi
    assert 3 * S_tail_hi * S_tail_hi <= 4 * a0_int * a0_int * SCALE * SCALE * T_cert

    # Compact interval [0, T_cert] check
    c_max = (T_cert * r_max_hi + SCALE - 1) // SCALE + 2
    taylor_table = build_taylor_table(c_max, deg=20)
    M2_num = sum(abs(w) * r_hi * r_hi for (_, r_hi), w in zip(r_ints, w_int))

    eval_cache = {}
    def eval_H_lo(k_num, k_shift):
        key = (k_num, k_shift)
        if key in eval_cache:
            return eval_cache[key]
        h_lo = a0_int * SCALE
        mask_rem = (1 << k_shift) - 1
        for (r_lo, r_hi), w in zip(r_ints, w_int):
            if w == 0:
                continue
            x_lo = (k_num * r_lo) >> k_shift
            x_hi = (k_num * r_hi + mask_rem) >> k_shift
            j_lo, j_hi = eval_j0_interval_scaled(x_lo, x_hi, taylor_table, deg=20)
            h_lo += w * j_lo if w > 0 else w * j_hi
        eval_cache[key] = h_lo
        return h_lo

    stack = [(i, i + 1, 0) for i in range(T_cert - 1, -1, -1)]
    accepted = 0
    while stack:
        a, b, sh = stack.pop()
        assert sh <= 26, f"Bisection failed at [{a}/2^{sh}, {b}/2^{sh}]"
        ha = eval_H_lo(a, sh)
        hb = eval_H_lo(b, sh)
        hm = ha if ha < hb else hb
        den_e = 16 * SCALE * (1 << (2 * sh))
        err = (M2_num + den_e - 1) // den_e
        if hm - err >= 0:
            accepted += 1
        else:
            stack.append((2 * a + 1, 2 * b, sh + 1))
            stack.append((2 * a, 2 * a + 1, sh + 1))

    # 5. Exact integer quadratic Bochner inequality check for claimed bound p / q
    Q2 = a0_int + sum(w_int)
    Q1 = K_int - a0_int
    assert Q2 >= 0 and Q1 > 0
    p_num = cert["bound_p"]
    q_den = cert["bound_q"]
    margin_num = Q2 * p_num * p_num + Q1 * p_num * q_den - B_check * q_den * q_den
    assert margin_num >= 0, f"Quadratic bound failed: margin={margin_num}"

    print("=================================================================")
    print("VERIFIER A (ZERO-FLOAT STDLIB + EXACT SOS-DP): 100% PASS!")
    print(f"  AST Zero-Float Self-Audit : PASSED")
    print(f"  Probe                     : N={N}, triangles={len(tris)}, admissible={adm_count}")
    print(f"  Polynomial                : terms={len(terms)}, higher_classes={len(class_sums)} (all sum == 0)")
    print(f"  Exact Integer Totals      : K={K_int}, B={B_check}, a0={a0_int}, Q2={Q2}")
    print(f"  ODE Energy at x=1         : E(1) <= {lhs_e1}/{4*(1474560**2)} < 3/4 (EXACT)")
    print(f"  Fourier Positivity        : [0, {T_cert}] certified in {accepted} dyadic intervals + [{T_cert}, inf) tail")
    print(f"  Certified Upper Bound     : C_100 <= {p_num}/{q_den} (margin_num={margin_num} >= 0)")
    print("=================================================================")


if __name__ == "__main__":
    verify_certificate(sys.argv[1])
