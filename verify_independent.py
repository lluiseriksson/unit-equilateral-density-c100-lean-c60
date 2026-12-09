#!/usr/bin/env python3
"""
Verifier B (Independent Zero-Float Cross-Check Verifier) for C_100 (m_Delta(R^2)).
100% Python stdlib exact integer arithmetic -- ZERO floats, ZERO math.sqrt, ZERO third-party libs.

Uses completely independent algorithms from Verifier A for every single step:
  1. Independent complex-norm algebra in Q(sqrt(3), sqrt(11)) to verify squared distances & unit triangles.
  2. Explicit distance-preserving bijections (NOT canonical signatures!) between members of each
     size >= 3 congruence class, verifying exact zero-sum on every class.
  3. Independent recursive Gray/DFS traversal over all triangle-free subsets (NO Fast Zeta / SOS-DP!)
     to verify max_{M in A} P(M) == B.
  4. Independent 160-bit midpoint-Lipschitz Fourier verifier using degree-24 Bessel recurrence +
     first-derivative bound |J_0'(x)| <= 1 (i.e. |H'(k)| <= sum_d |w_d| r_d) on adaptive intervals
     covering [0, T], plus independent exact ODE-energy tail check |J_0(x)| <= sqrt(3/(4x)) for x >= 1.
  5. Independent exact integer check of Q2*p^2 + (K - a0)*p*q >= B*q^2.
"""
import ast
import json
import math
import sys
from collections import defaultdict

PREC = 160
S160 = 1 << PREC


def ast_audit_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Forbidden float() reference at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in ("sqrt", "cos", "sin", "exp", "log"):
            raise AssertionError(f"Forbidden math.{node.attr} at line {node.lineno}")


def sqdist_independent(p, q):
    """Independent derivation from explicit real & imaginary parts in Q(sqrt(3), sqrt(11)):
    12*(a + b*w + c*eta + e*w*eta) = (12a+6b+10c+5e) - e*sqrt(33) + i*((6b+5e)*sqrt(3) + (2c+e)*sqrt(11)).
    Square real part + imaginary part directly."""
    a, b, c, e = p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3]
    re0 = 12 * a + 6 * b + 10 * c + 5 * e
    re1 = -e  # coeff of sqrt(33)
    im3 = 6 * b + 5 * e  # coeff of sqrt(3)
    im11 = 2 * c + e     # coeff of sqrt(11)
    # Re^2 = (re0^2 + 33*re1^2) + 2*re0*re1*sqrt(33)
    # Im^2 = (3*im3^2 + 11*im11^2) + 2*im3*im11*sqrt(33)
    P = re0 * re0 + 33 * re1 * re1 + 3 * im3 * im3 + 11 * im11 * im11
    Q = 2 * (re0 * re1 + im3 * im11)
    return (P, Q)


def find_explicit_bijection(dist_mat, mask_a, mask_b):
    """Find an explicit bijection phi: A -> B preserving ALL pairwise Q(sqrt(33)) squared distances!"""
    va = [i for i in range(len(dist_mat)) if (mask_a >> i) & 1]
    vb = [i for i in range(len(dist_mat)) if (mask_b >> i) & 1]
    k = len(va)
    if k != len(vb):
        return None
    # Quick degree-multiset filter
    sig_a = [tuple(sorted(dist_mat[u][v] for v in va if v != u)) for u in va]
    sig_b = [tuple(sorted(dist_mat[u][v] for v in vb if v != u)) for u in vb]
    if sorted(sig_a) != sorted(sig_b):
        return None
    # Order va by rarest distance-signature first for instant backtracking
    cnt_b = defaultdict(list)
    for idx_b, sb in enumerate(sig_b):
        cnt_b[sb].append(vb[idx_b])
    order = sorted(range(k), key=lambda idx: len(cnt_b[sig_a[idx]]))
    va_ord = [va[i] for i in order]
    cands = [cnt_b[sig_a[i]] for i in order]

    mapping = [0] * k
    used = set()

    def dfs(pos):
        if pos == k:
            return True
        u = va_ord[pos]
        for cand_v in cands[pos]:
            if cand_v in used:
                continue
            ok = True
            for prev in range(pos):
                if dist_mat[u][va_ord[prev]] != dist_mat[cand_v][mapping[prev]]:
                    ok = False
                    break
            if ok:
                mapping[pos] = cand_v
                used.add(cand_v)
                if dfs(pos + 1):
                    return True
                used.remove(cand_v)
        return False

    if dfs(0):
        # Independently verify ALL k*(k-1)/2 pairwise distances!
        for i in range(k):
            for j in range(i + 1, k):
                assert dist_mat[va_ord[i]][va_ord[j]] == dist_mat[mapping[i]][mapping[j]]
        return dict(zip(va_ord, mapping))
    return None


def verify_congruence_classes_by_bijection(dist_mat, higher_terms):
    """Partition higher_terms into congruence classes via explicit distance-preserving bijections
    and check that EVERY class sums to EXACT ZERO."""
    # Pre-bucket by (size, sorted_all_pairwise_distances) for O(1) candidate lookup
    buckets = defaultdict(list)
    for m, c in higher_terms:
        vs = [i for i in range(len(dist_mat)) if (m >> i) & 1]
        k = len(vs)
        ds = tuple(sorted(dist_mat[vs[i]][vs[j]] for i in range(k) for j in range(i + 1, k)))
        buckets[(k, ds)].append((m, c))

    n_classes = 0
    n_bijections = 0
    for key, items in buckets.items():
        # Split bucket into exact isomorphism classes using explicit bijections
        reps = []  # list of (rep_mask, sum_coef)
        for m, c in items:
            matched = False
            for idx, (rm, rsum) in enumerate(reps):
                if find_explicit_bijection(dist_mat, rm, m) is not None:
                    reps[idx] = (rm, rsum + c)
                    n_bijections += 1
                    matched = True
                    break
            if not matched:
                reps.append((m, c))
        for rm, total in reps:
            assert total == 0, f"Class of rep {rm} has nonzero sum {total}"
            n_classes += 1
    return n_classes, n_bijections


def exact_dfs_max_independent(N, tri_masks, terms):
    """Independent recursive active-term DFS over all triangle-free subsets (NO SOS-DP!).
    At each vertex bit, filters the active term list so terms containing an excluded bit are
    pruned immediately and completed terms (highest bit == bit) are accumulated on the fly."""
    tris_by_hb = [[] for _ in range(N)]
    for tm in tri_masks:
        tris_by_hb[tm.bit_length() - 1].append(tm)

    # Precompute (m, hb, c)
    init_terms = [(m, m.bit_length() - 1, c) for (m, c) in terms]

    adm_count = 0
    max_val = None

    def dfs(bit, mask, cur_val, active):
        nonlocal adm_count, max_val
        if bit == N:
            adm_count += 1
            if max_val is None or cur_val > max_val:
                max_val = cur_val
            return
        bmask = 1 << bit
        # Branch 0: vertex `bit` excluded -> drop any term requiring `bit`
        act0 = [t for t in active if not (t[0] & bmask)]
        dfs(bit + 1, mask, cur_val, act0)
        # Branch 1: vertex `bit` included -> check no forbidden triangle closes at `bit`
        nmask = mask | bmask
        for tm in tris_by_hb[bit]:
            if (nmask & tm) == tm:
                return
        add = 0
        act1 = []
        for t in active:
            if t[1] == bit:
                add += t[2]
            else:
                act1.append(t)
        dfs(bit + 1, nmask, cur_val + add, act1)

    dfs(0, 0, 0, init_terms)
    return adm_count, max_val


def radius_160(P, Q):
    s33_in = 33 * S160 * S160
    s33_lo = math.isqrt(s33_in)
    s33_hi = s33_lo + (1 if s33_lo * s33_lo < s33_in else 0)
    if Q >= 0:
        n_lo = P * S160 + Q * s33_lo
        n_hi = P * S160 + Q * s33_hi
    else:
        n_lo = P * S160 + Q * s33_hi
        n_hi = P * S160 + Q * s33_lo
    a_lo = (n_lo * S160) // 144
    a_hi = (n_hi * S160 + 143) // 144
    r_lo = math.isqrt(a_lo)
    r_hi = math.isqrt(a_hi)
    if r_hi * r_hi < a_hi:
        r_hi += 1
    return r_lo, r_hi


def j0_j1_160(c_int):
    if c_int == 0:
        return (S160, S160), (0, 0)
    g_bits = (8 * c_int) // 5 + 96
    SH = 1 << (PREC + g_bits)
    c2 = c_int * c_int
    # J_0
    t_lo = t_hi = s_lo = s_hi = SH
    m = 0
    while True:
        m += 1
        den = 4 * m * m
        t_lo = (t_lo * c2) // den
        t_hi = (t_hi * c2 + den - 1) // den
        if m & 1:
            s_lo -= t_hi; s_hi -= t_lo
        else:
            s_lo += t_lo; s_hi += t_hi
        if 4 * m * m > c2 and t_hi <= (1 << (g_bits - 24)):
            if (m + 1) & 1:
                s_lo -= t_hi
            else:
                s_hi += t_hi
            break
    j0_lo = s_lo >> g_bits
    j0_hi = (s_hi + (1 << g_bits) - 1) >> g_bits
    # J_1
    t_lo = (SH * c_int) // 2
    t_hi = (SH * c_int + 1) // 2
    s_lo = t_lo; s_hi = t_hi
    m = 0
    while True:
        m += 1
        den = 4 * m * (m + 1)
        t_lo = (t_lo * c2) // den
        t_hi = (t_hi * c2 + den - 1) // den
        if m & 1:
            s_lo -= t_hi; s_hi -= t_lo
        else:
            s_lo += t_lo; s_hi += t_hi
        if 4 * m * (m + 1) > c2 and t_hi <= (1 << (g_bits - 24)):
            if (m + 1) & 1:
                s_lo -= t_hi
            else:
                s_hi += t_hi
            break
    j1_lo = s_lo >> g_bits
    j1_hi = (s_hi + (1 << g_bits) - 1) >> g_bits
    return (j0_lo, j0_hi), (j1_lo, j1_hi)


def build_taylor_deg24(c_max):
    deg = 24
    table = []
    for c in range(c_max + 1):
        if c == 0:
            A = [(0, 0)] * (deg + 1)
            f2 = 1; p4 = 1
            for k in range(deg // 2 + 1):
                if k > 0:
                    f2 *= k * k; p4 *= 4
                den = p4 * f2
                A[2 * k] = (-((S160 + den - 1) // den), -(S160 // den)) if (k & 1) else (S160 // den, (S160 + den - 1) // den)
            table.append(A)
        else:
            (j0_lo, j0_hi), (j1_lo, j1_hi) = j0_j1_160(c)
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


def eval_j0_and_deriv_160(x_lo, x_hi, table):
    """Evaluate BOTH J_0(x) and J_0'(x) at x in [x_lo/S160, x_hi/S160] via degree-24 Taylor + derivative."""
    deg = 24
    x_mid = (x_lo + x_hi) // 2
    rad_x = (x_hi - x_lo + 1) // 2
    c = (x_mid + (S160 >> 1)) // S160
    s = x_mid - c * S160
    A = table[c]
    # J_0(c + s) = sum_{n=0}^deg A_n s^n
    acc_lo, acc_hi = A[deg]
    for n in range(deg - 1, -1, -1):
        if s >= 0:
            p_lo = (acc_lo * s) // S160
            p_hi = (acc_hi * s + S160 - 1) // S160
        else:
            p_lo = (acc_hi * s) // S160
            p_hi = (acc_lo * s + S160 - 1) // S160
        acc_lo = p_lo + A[n][0]
        acc_hi = p_hi + A[n][1]
    rem_den = (1 << (deg + 1)) * math.factorial(deg + 1)
    rem = (S160 + rem_den - 1) // rem_den + rad_x
    j0_intv = (acc_lo - rem, acc_hi + rem)

    # J_0'(c + s) = sum_{n=1}^deg n * A_n * s^{n-1}
    d_lo, d_hi = deg * A[deg][0], deg * A[deg][1]
    for n in range(deg - 1, 0, -1):
        if s >= 0:
            p_lo = (d_lo * s) // S160
            p_hi = (d_hi * s + S160 - 1) // S160
        else:
            p_lo = (d_hi * s) // S160
            p_hi = (d_lo * s + S160 - 1) // S160
        d_lo = p_lo + n * A[n][0]
        d_hi = p_hi + n * A[n][1]
    # Derivative remainder: |R'(s)| <= 2^{-deg} / deg! + rad_x (since |J_0''| <= 1/2 < 1)
    drem_den = (1 << deg) * math.factorial(deg)
    drem = (S160 + drem_den - 1) // drem_den + rad_x
    dj0_intv = (d_lo - drem, d_hi + drem)
    return j0_intv, dj0_intv


def verify_independent(cert_path):
    ast_audit_zero_float(__file__)
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    pts = [tuple(p) for p in cert["probes"][0]]
    N = len(pts)
    assert len(set(pts)) == N

    dist_mat = [[sqdist_independent(pts[i], pts[j]) for j in range(N)] for i in range(N)]
    tris = []
    for i in range(N):
        for j in range(i + 1, N):
            if dist_mat[i][j] != (144, 0):
                continue
            for k in range(j + 1, N):
                if dist_mat[i][k] == (144, 0) and dist_mat[j][k] == (144, 0):
                    tris.append((i, j, k))
    tri_masks = [(1 << i) | (1 << j) | (1 << k) for (i, j, k) in tris]

    terms = cert["terms"][0]
    K_check = 0
    w_by_dist = defaultdict(int)
    higher_terms = []
    seen = set()
    for m, c in terms:
        assert isinstance(m, int) and isinstance(c, int)
        assert 1 <= m < (1 << N) and m not in seen
        seen.add(m)
        pc = m.bit_count()
        if pc == 1:
            K_check += c
        elif pc == 2:
            vs = [i for i in range(N) if (m >> i) & 1]
            w_by_dist[dist_mat[vs[0]][vs[1]]] += c
        else:
            for tm in tri_masks:
                assert (m & tm) != tm
            higher_terms.append((m, c))

    assert K_check == cert["K_int"] and K_check > 0
    dists = [tuple(x) for x in cert["dists"]]
    w_int = cert["w_int"]
    for d, w in zip(dists, w_int):
        assert w_by_dist[d] == w

    n_cls, n_bij = verify_congruence_classes_by_bijection(dist_mat, higher_terms)

    # Independent DFS maximum (NO SOS-DP!)
    adm_count, B_dfs = exact_dfs_max_independent(N, tri_masks, terms)
    assert B_dfs == cert["B_tot"], f"DFS B mismatch: {B_dfs} != {cert['B_tot']}"

    # Independent 160-bit Midpoint-Lipschitz Fourier verification on [0, T] + ODE-energy tail!
    a0_int = cert["a0_int"]
    T_cert = cert["T_cert"]
    r_ints = [radius_160(P, Q) for (P, Q) in dists]
    r_min_lo = min(r[0] for r in r_ints)
    r_max_hi = max(r[1] for r in r_ints)
    assert r_min_lo * T_cert >= S160
    S_tail_hi = 0
    for (r_lo, _), w in zip(r_ints, w_int):
        if w == 0:
            continue
        q_hi = (S160 * S160 * S160 + r_lo - 1) // r_lo
        S_tail_hi += abs(w) * (math.isqrt(q_hi) + 1)
    assert 3 * S_tail_hi * S_tail_hi <= 4 * a0_int * a0_int * S160 * S160 * T_cert

    c_max = (T_cert * r_max_hi + S160 - 1) // S160 + 2
    table = build_taylor_deg24(c_max)
    # Midpoint Taylor-1 + quadratic remainder:
    #   H(k) >= H(mid) - |H'(mid)| * (h/2) - (1/2) * M2 * (h/2)^2 = H(mid) - |H'(mid)|*(h/2) - M2*h^2/8
    # where M2 <= (1/2) sum_d |w_d| r_d^2 (since |J_0''(x)| <= 1/2)!
    M2_num = sum(abs(w) * r_hi * r_hi for (_, r_hi), w in zip(r_ints, w_int))

    stack = [(i, 0) for i in range(T_cert - 1, -1, -1)]
    accepted = 0
    while stack:
        a, sh = stack.pop()
        assert sh <= 26, f"Midpoint bisection exceeded depth at {a}/2^{sh}"
        k_num = 2 * a + 1
        k_sh = sh + 1
        mask_rem = (1 << k_sh) - 1
        h_lo = a0_int * S160
        dh_lo = 0
        dh_hi = 0
        for (r_lo, r_hi), w in zip(r_ints, w_int):
            if w == 0:
                continue
            x_lo = (k_num * r_lo) >> k_sh
            x_hi = (k_num * r_hi + mask_rem) >> k_sh
            (j_lo, j_hi), (dj_lo, dj_hi) = eval_j0_and_deriv_160(x_lo, x_hi, table)
            h_lo += w * j_lo if w > 0 else w * j_hi
            # Contribution of w * r_d * J_0'(k r_d) scaled by S160
            # Interval product of [r_lo, r_hi]/S160 and [dj_lo, dj_hi]
            cands = [r_lo * dj_lo, r_lo * dj_hi, r_hi * dj_lo, r_hi * dj_hi]
            p_lo = min(cands) // S160
            p_hi = (max(cands) + S160 - 1) // S160
            if w > 0:
                dh_lo += w * p_lo
                dh_hi += w * p_hi
            else:
                dh_lo += w * p_hi
                dh_hi += w * p_lo
        dh_abs = max(abs(dh_lo), abs(dh_hi))
        # Half-width h/2 = 1 / 2^(sh+1)
        lin_err = (dh_abs + (1 << k_sh) - 1) >> k_sh
        # Quadratic remainder M2 * h^2 / 8 * S160 = M2_num / (16 * S160 * 4^sh)
        den_q = 16 * S160 * (1 << (2 * sh))
        quad_err = (M2_num + den_q - 1) // den_q
        if h_lo - lin_err - quad_err >= 0:
            accepted += 1
        else:
            stack.append((2 * a + 1, sh + 1))
            stack.append((2 * a, sh + 1))

    Q2 = a0_int + sum(w_int)
    Q1 = K_check - a0_int
    p_num = cert["bound_p"]
    q_den = cert["bound_q"]
    margin = Q2 * p_num * p_num + Q1 * p_num * q_den - B_dfs * q_den * q_den
    assert Q2 >= 0 and Q1 > 0 and margin >= 0

    print("=================================================================")
    print("VERIFIER B (INDEPENDENT DFS + EXPLICIT BIJECTIONS + 160b LIPSCHITZ): 100% PASS!")
    print(f"  AST Zero-Float Self-Audit : PASSED")
    print(f"  Probe                     : N={N}, triangles={len(tris)}, admissible={adm_count}")
    print(f"  Explicit Bijections       : {n_bij} verified across {n_cls} higher classes (all sum == 0)")
    print(f"  Independent DFS Max       : B={B_dfs} == {cert['B_tot']} (NO SOS-DP)")
    print(f"  160-bit Midpoint Fourier  : [0, {T_cert}] certified in {accepted} intervals + [{T_cert}, inf) tail")
    print(f"  Certified Upper Bound     : C_100 <= {p_num}/{q_den} (margin={margin} >= 0)")
    print("=================================================================")


if __name__ == "__main__":
    verify_independent(sys.argv[1])
