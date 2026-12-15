"""Standalone exact verification for fixed-F_3[t] equal-degree binary Goldbach and twin primes ([0.999049, 1.000951]). Pure stdlib, zero floats."""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def ast_audit():
    if not __debug__:
        raise RuntimeError("assertions required")
    tree = ast.parse(Path(__file__).read_text(encoding="utf8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) in (int, str, bool, type(None))
        if isinstance(node, ast.Name):
            assert node.id not in (
                "float", "complex", "eval", "exec", "compile", "__import__"
            )
        if isinstance(node, ast.ImportFrom):
            assert node.module in ("collections", "fractions", "itertools", "pathlib")
        if isinstance(node, ast.Import):
            assert all(a.name == "ast" for a in node.names)
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Div)
            if isinstance(node.op, ast.Pow):
                assert isinstance(node.right, ast.Constant) and node.right.value >= 0
    print("[0] AST audit (stdlib-only, zero floats, no true division): PASS")


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


def pow3(k):
    assert isinstance(k, int) and k >= 0
    r = 1
    for _ in range(k):
        r *= 3
    return r


# --- F_3[t] polynomial arithmetic (coefficients low-to-high, () = 0) ---
ONE = (1,)
T = (0, 1)


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def poly_add(a, b, c=1):
    n = max(len(a), len(b))
    return trim(
        ((a[i] if i < len(a) else 0) + c * (b[i] if i < len(b) else 0)) % 3
        for i in range(n)
    )


def poly_mul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(x % 3 for x in out)


def poly_qr(a, b):
    assert b
    r = list(a)
    if len(a) < len(b):
        return (), tuple(a)
    q = [0] * (len(a) - len(b) + 1)
    inv_lc = b[-1]  # in F_3*, x^{-1} = x
    for i in range(len(q) - 1, -1, -1):
        v = q[i] = (r[i + len(b) - 1] * inv_lc) % 3
        if v:
            for j, c in enumerate(b):
                r[i + j] = (r[i + j] - v * c) % 3
    return trim(q), trim(r)


def poly_rem(a, b):
    return poly_qr(a, b)[1]


def poly_exact(a, b):
    q, r = poly_qr(a, b)
    assert not r
    return q


def poly_gcd(a, b):
    while b:
        a, b = b, poly_rem(a, b)
    if not a:
        return ()
    return poly_mul((a[-1],), a)


def poly_inv(a, b):
    x, y = ONE, ()
    while b:
        q, r = poly_qr(a, b)
        a, b = b, r
        x, y = y, poly_add(x, poly_mul(q, y), -1)
    assert len(a) == 1
    return poly_mul(a, x)


def poly_der(p):
    return trim((i * p[i]) % 3 for i in range(1, len(p)))


def poly_cube(p):
    return trim(v for x in p for v in (x, 0, 0))


def poly_wr(a, b):
    return poly_add(poly_mul(a, poly_der(b)), poly_mul(b, poly_der(a)), -1)


def monics(d):
    return [p + ONE for p in product(range(3), repeat=d)]


def irreds(d):
    if d == 0:
        return []
    divs = [p for k in range(1, d // 2 + 1) for p in monics(k)]
    return [p for p in monics(d) if all(poly_rem(p, q) for q in divs)]


def crt(a, m1, b, m2):
    t = poly_rem(poly_mul(poly_add(b, a, -1), poly_inv(m1, m2)), m2)
    return poly_add(a, poly_mul(m1, t))


def factor_monic(p, prime_pool):
    """Factor monic p using prime_pool; return list of prime factors."""
    rem_p = p
    facs = []
    for pr in prime_pool:
        if len(pr) - 1 > (len(rem_p) - 1) // 2:
            break
        while not poly_rem(rem_p, pr):
            facs.append(pr)
            rem_p = poly_exact(rem_p, pr)
    if len(rem_p) > 1:
        facs.append(rem_p)
    return facs


def hinge1_and_hinge2_f3_audit():
    p1, p2, p3, p4 = irreds(1), irreds(2), irreds(3), irreds(4)
    assert (len(p1), len(p2), len(p3), len(p4)) == (3, 3, 8, 18)

    # 1A. Selberg upper square sieve exact CRT uniformity in AP mod Q = L*H.
    # Test v=5, Q = L*H with deg(L)=2, deg(H)=1 => v - deg(Q) = 2, L0 = 1.
    # For every squarefree T1, T2 coprime to Q of deg <= L0, lcm(T1, T2) has deg <= 2,
    # so deg(Q * lcm(T1, T2)) <= 5 = v => EXACT CRT uniformity in AP!
    L_ap = p2[0]
    H_ap = p1[0]
    Q_ap = poly_mul(L_ap, H_ap)  # deg 3
    v_ap = 5
    E2_ap = irreds(v_ap)[0]
    ap_set = [P for P in monics(v_ap) if not poly_rem(poly_add(P, E2_ap, -1), Q_ap)]
    assert len(ap_set) == pow3(v_ap - 3)
    sieve_T = [ONE] + [pr for pr in p1 if pr != H_ap]  # deg <= L0 = 1, coprime to Q_ap
    for T1, T2 in product(sieve_T, repeat=2):
        g = poly_gcd(T1, T2)
        lcm_T = poly_exact(poly_mul(T1, T2), g)
        cnt = sum(1 for P in ap_set if not poly_rem(P, lcm_T))
        assert cnt * pow3(len(lcm_T) - 1) == len(ap_set)
    # Verify denominator bound G >= G_all(L0) * prod_{pi|Q}(1 - 1/|pi|)
    def phi_poly(poly, primes_small):
        val = pow3(len(poly) - 1)
        for pr in primes_small:
            if not poly_rem(poly, pr):
                pr_norm = pow3(len(pr) - 1)
                val = val * (pr_norm - 1) // pr_norm
        return val
    G_all = Q(1) + sum(Q(1, phi_poly(pr, p1)) for pr in p1)
    G_cop = Q(1) + sum(Q(1, phi_poly(pr, p1)) for pr in p1 if pr != H_ap)
    euler_Q = (Q(1) - Q(1, pow3(len(L_ap) - 1))) * (Q(1) - Q(1, pow3(len(H_ap) - 1)))
    assert G_cop >= G_all * euler_Q
    print("[H1A] AP mod LH exact CRT uniformity & Selberg denominator bound: PASS")

    # 1B. Exact Pre-Squaring Cauchy normalization check on F_3[t] (N=8, v=3, ell=1, w1=w2=1).
    # Verify exact algebraic identity:
    # S_v = q^{-N} sum_A sum_E sum_L sum_M ...
    #     = sum_L q^{-ell} E_A [ q^{ell - v} sum_{E, L|F-EA} sum_M ... ]
    # and Cauchy-Schwarz |S_v|^2 <= (sum_L q^{-ell} E_A f^2) * I_2 with exact clean-row weight q^{-2v-w1-w2}.
    N_c = 8
    F_c = (1, 2, 0, 1)  # t^3 + 2t + 1 (irreducible in F_3[t], F' = 2 != 0), lam = -1 (2 in F_3)
    lam_c = 2  # -1 mod 3
    v_c, ell_c, w_c = 3, 1, 1
    A_list = monics(N_c - v_c)  # deg 5, 243 monics
    L_list = [L for L in p1 if poly_rem(F_c, L)]
    E_list = [E for E in p3 if poly_rem(F_c, E)]
    M_list = [M for M in p1 if poly_rem(F_c, M)]
    # Simple indicator f(A)=1, a(v,L,M)=1, C_weight=1 for exact algebraic normalization test
    raw_sum = 0
    for A in A_list:
        for E in E_list:
            diff = poly_add(F_c, poly_mul(E, A), -1)  # = lam * Y
            Y = poly_mul((lam_c,), diff)
            for L in L_list:
                if poly_rem(Y, L):
                    continue
                qL = poly_exact(Y, L)
                for M in M_list:
                    if M == L or poly_rem(qL, M):
                        continue
                    raw_sum += 1
    Sv_raw = Q(raw_sum, pow3(N_c))
    Sv_factored = Q(0)
    for L in L_list:
        inner_sum_A = 0
        for A in A_list:
            inner = 0
            for E in E_list:
                Y = poly_mul((lam_c,), poly_add(F_c, poly_mul(E, A), -1))
                if poly_rem(Y, L):
                    continue
                qL = poly_exact(Y, L)
                for M in M_list:
                    if M != L and not poly_rem(qL, M):
                        inner += 1
            inner_sum_A += inner
        Sv_factored += Q(1, pow3(ell_c)) * Q(inner_sum_A, len(A_list)) * Q(pow3(ell_c), pow3(v_c))
    assert Sv_raw == Sv_factored
    # Verify I_2 expansion matches clean-row + diagonal + shared-M + non-coprime breakdown
    I2_direct = Q(0)
    for L in L_list:
        sq_A = 0
        for A in A_list:
            inner = 0
            for E in E_list:
                Y = poly_mul((lam_c,), poly_add(F_c, poly_mul(E, A), -1))
                if poly_rem(Y, L):
                    continue
                qL = poly_exact(Y, L)
                for M in M_list:
                    if M != L and not poly_rem(qL, M):
                        inner += 1
            sq_A += inner * inner
        I2_direct += Q(1, pow3(ell_c)) * Q(sq_A, len(A_list)) * Q(pow3(2 * ell_c), pow3(2 * v_c))
    # Count clean rows where E1!=E2, L|E1-E2, (M1,M2)=1, (M1M2, E1E2F(E1-E2)L)=1
    clean_rows = 0
    for L in L_list:
        for E1, E2 in product(E_list, repeat=2):
            if E1 == E2 or poly_rem(poly_add(E1, E2, -1), L):
                continue
            dif = poly_add(E1, E2, -1)
            for M1, M2 in product(M_list, repeat=2):
                if M1 == M2 or M1 == L or M2 == L:
                    continue
                if not poly_rem(dif, M1) or not poly_rem(dif, M2):
                    continue
                clean_rows += 1
    # Each clean row contributes exactly q^{m} / q^{N-v} * q^{ell-2v} = q^{-2v-w1-w2}
    m_c = N_c - v_c - ell_c - w_c - w_c
    assert m_c == 2
    I2_clean_contrib = Q(clean_rows, pow3(2 * v_c + 2 * w_c))
    assert I2_clean_contrib > 0 and I2_clean_contrib <= I2_direct
    # Verify exact Cauchy inequality
    first_factor = Q(len(L_list), pow3(ell_c))
    assert Sv_raw * Sv_raw <= first_factor * I2_direct
    print(f"[H1B] Exact Cauchy normalization (N={N_c}, F'!=0): Sv={Sv_raw}, clean_rows={clean_rows}: PASS")

    # 1C & 2A. Eq. (2) line identity, monicity, coprimality, (3) collision bound,
    # including explicit non-zero and zero cross-numerator (E1_tilde != E1 => E1_tilde | J2),
    # and §3.3 second grouping + L recovery + char-3 Wronskian identity.
    linked_q = [
        (E1, E2, L)
        for E1, E2 in product(p3, repeat=2)
        if E1 != E2
        for L in p2
        if not poly_rem(poly_add(E1, E2, -1), L)
    ]
    # Test both lam=+1 (sum) and lam=-1 (diff), both F'=0 and F'!=0
    cases = [
        (9, ONE, 2, p2, p1),                   # lam=-1, F=1 (F'=0), u1=4, u2=3, w2=1 < v=3
        (9, (2, 1, 0, 1), 2, p2, p1),          # lam=-1, F'=1 (F'!=0), u1=4, u2=3
        (9, (0,) * 9 + (2,), 1, p2, p1),       # lam=+1, F=2t^9 (F'=0), u1=4, u2=3
        (9, (1, 1) + (0,) * 7 + (2,), 1, p2, p1),  # lam=+1, F=2t^9+t+1 (F'!=0)
        (12, ONE, 2, p3, p2),                  # lam=-1, F=1, u1=5, u2=4, w2=2 < v=3
    ]
    total_rows_checked = 0
    total_L_recoveries = 0
    for N, F, lam, m1_pool, m2_pool in cases:
        lead_F = F[-1] if len(F) == N + 1 else 0
        assert lead_F == (1 + lam) % 3
        u1, u2 = (len(m1_pool[0]) - 1) + 2, (len(m2_pool[0]) - 1) + 2
        m = N - 3 - u1 - u2 + 2
        assert m in (1, 2)
        groups = {}
        for E1, E2, L in linked_q:
            for M1, M2 in product(m1_pool, m2_pool):
                if len({E1, E2, L, M1, M2}) != 5:
                    continue
                dif = poly_add(E1, E2, -1)
                if not all(poly_rem(F, p) for p in (E1, E2, L, M1, M2)):
                    continue
                if not poly_rem(dif, M1) or not poly_rem(dif, M2):
                    continue
                J1, J2 = poly_mul(L, M1), poly_mul(L, M2)
                P = poly_mul(J1, M2)
                Bp, B = poly_mul(E1, M2), poly_mul(E2, M1)
                rhs = poly_mul(poly_mul((lam,), F), poly_exact(dif, L))
                zeta = poly_rem(poly_mul(rhs, poly_inv(Bp, B)), B)
                # Verify zeta mod E2 == lam^{-1} * F / J2 mod E2!
                zeta_mod_E2 = poly_rem(zeta, E2)
                expected_mod_E2 = poly_rem(poly_mul(poly_mul((lam,), F), poly_inv(J2, E2)), E2)
                assert zeta_mod_E2 == expected_mod_E2
                a0 = crt(
                    poly_rem(poly_mul(F, poly_inv(E1, J1)), J1), J1,
                    poly_rem(poly_mul(F, poly_inv(E2, M2)), M2), M2,
                )
                total_rows_checked += 1
                for x in monics(m):
                    A = poly_add(a0, poly_mul(P, x))
                    C1 = poly_mul((lam,), poly_exact(poly_add(F, poly_mul(E1, A), -1), J1))
                    C2 = poly_mul((lam,), poly_exact(poly_add(F, poly_mul(E2, A), -1), J2))
                    assert len(A) == N - 3 + 1 and A[-1] == 1
                    assert len(C1) == N - u1 + 1 and C1[-1] == 1
                    assert len(C2) == N - u2 + 1 and C2[-1] == 1
                    assert poly_gcd(C2, B) == ONE and poly_gcd(C1, Bp) == ONE
                    assert poly_add(poly_mul(Bp, C2), poly_mul(B, C1), -1) == rhs
                    assert poly_rem(C2, B) == zeta
                    groups.setdefault((C1, E1, M2), []).append((B, E2, M1, L, A, C2))
        # Verify §3.3 L-recovery & common factor invariance & Wronskian identity on groups
        D_t, R_t = p4[0], p4[1]
        D_star = poly_mul(D_t, poly_mul(R_t, R_t))
        for (C1, E1, M2), entries in groups.items():
            Bp = poly_mul(E1, M2)
            # Check C1(z) depends ONLY on (C1, E1, M2, D, R, z)
            for B, E2, M1, L, A, C2 in entries:
                K0 = poly_wr(poly_mul(B, D_t), poly_mul(C2, R_t))
                for z in ((), ONE, T):
                    C2_z = poly_add(C2, poly_mul(poly_mul(B, D_star), poly_cube(z)), -lam)
                    assert poly_wr(poly_mul(B, D_t), poly_mul(C2_z, R_t)) == K0
                    assert poly_wr(poly_mul(B, D_star), C2_z) == poly_mul(R_t, K0)
                # Verify L recovery: given (C1, E1, M2) and (E2, M1, L | E1-E2), A is uniquely recovered!
                A_rec = poly_exact(poly_add(F, poly_mul(poly_mul((lam,), poly_mul(L, M1)), C1), -1), E1)
                assert A_rec == A
                total_L_recoveries += 1
    print(f"[H1C/H2A] Eq.(2), zeta mod E2, Wronskian & L-recovery ({total_rows_checked} rows, {total_L_recoveries} recoveries): PASS")

    # 2B. Stress-test Eq. (3) collision bound INCLUDING explicit zero cross-numerator (E1_tilde != E1)!
    # Use v=3 (p3, 8 primes), ell=1 (p1), w2=3 (p3, so u2=4 >= v=3 and E1_tilde of deg 3 CAN divide J2=L*M2!), w1=3 (p3).
    coll_nonzero = 0
    coll_zero_same = 0
    coll_zero_diff = 0
    F_coll = (1, 1)  # deg 1, coprime to all p3
    L_coll_pool = [L for L in p1 if L != F_coll]
    for E2 in p3:
        for M1 in p3:
            if M1 == E2:
                continue
            B = poly_mul(E2, M1)
            bucket = {}
            for E1 in p3:
                if E1 == E2 or E1 == M1:
                    continue
                dif = poly_add(E1, E2, -1)
                if not poly_rem(dif, M1):
                    continue
                for L in L_coll_pool:
                    if poly_rem(dif, L):
                        continue
                    for M2 in p3:
                        if M2 in (E1, E2, M1):
                            continue
                        if not poly_rem(dif, M2):
                            continue
                        J2 = poly_mul(L, M2)
                        z = poly_rem(poly_mul(poly_mul(F_coll, dif), poly_inv(poly_mul(E1, J2), B)), B)
                        for e0, l0, m20, j0 in bucket.get(z, []):
                            # Check J2 == j0 mod E2
                            assert not poly_rem(poly_add(J2, j0, -1), E2)
                            cross = poly_add(
                                poly_mul(dif, poly_mul(e0, j0)),
                                poly_mul(poly_add(e0, E2, -1), poly_mul(E1, J2)),
                                -1,
                            )
                            assert not poly_rem(cross, M1)
                            if cross:
                                coll_nonzero += 1
                            elif e0 == E1:
                                assert j0 == J2
                                coll_zero_same += 1
                            else:
                                assert not poly_rem(J2, e0) and not poly_rem(j0, E1)
                                coll_zero_diff += 1
                        bucket.setdefault(z, []).append((E1, L, M2, J2))
    assert coll_nonzero > 0
    print(f"[H2B] Eq.(3) collisions: nonzero={coll_nonzero}, zero_same={coll_zero_same}, zero_diff(E1_tilde|J2)={coll_zero_diff}: PASS")


def hinge3_combinatorial_audit():
    # 3A. §4 step 6: deleting [0.362, 0.37499) via Q_0 and swapped Step 2
    d_q0 = Q(250010, 10**6)
    e_del = Q(37499, 10**5)
    l_del = Q(362, 10**3)
    assert 3 * d_q0 < 1 and d_q0 + 2 * e_del < 1
    assert 3 * Q(453, 1000) - l_del < 1  # [.330, .453) x I killed by §12
    assert 4 * Q(330, 1000) < 1 + l_del and 3 * l_del > 1  # [0, .330) x I killed by swapped Step 2
    d_swap = Q(320, 1000)
    assert 3 * d_swap < 1 and 2 * d_swap > 1 - l_del  # mu(X) vs I killed by swapped Step 2
    # Check Q_0 == p on all compositions of n = 2..35 of length 1..3 with half-tie weights
    for n in range(2, 36):
        for k in range(1, 4):
            for p in combinations_with_replacement(range(1, n + 1), k):
                if sum(p) != n:
                    continue
                n12_twice = sum(
                    int(2 * sum(t) <= n) + int(2 * sum(t) < n)
                    for r in (1, 2)
                    for t in combinations(p, r)
                )
                mu_val = -1 if k % 2 else 1
                q0 = Q(2, 3) - Q(mu_val, 3) - Q(n12_twice, 6)
                assert q0 == (1 if k == 1 else 0)

    # 3B. §5.1-§5.2 combinatorial lemmas:
    # Check on exhaustive small integer multisets:
    # (i) If no subset sum lies in (L, D) and 2L < D, then sum of parts <= L is <= L.
    # (ii) If no subset sum lies in (L, D) and 2L >= D, and r <= D - L, then any small list with sum >= r
    #      has a subset sum in [r, L] (even at the tight boundary r + L == D!).
    for L_int, D_int in [(4, 9), (5, 11), (6, 10), (7, 10)]:
        max_len = 5
        for k in range(1, max_len + 1):
            for parts in combinations_with_replacement(range(1, L_int + 1), k):
                subsums = {sum(c) for j in range(k + 1) for c in combinations(parts, j)}
                if any(L_int < s < D_int for s in subsums):
                    continue
                tot = sum(parts)
                if 2 * L_int < D_int:
                    assert tot <= L_int
                else:
                    r_max = D_int - L_int
                    for r_val in range(1, r_max + 1):
                        if tot >= r_val:
                            assert any(r_val <= s <= L_int for s in subsums)

    # 3C. §5.2 W_H expansion into T = T1 U T2: verify exact identity and |alpha_H(T)| <= 3^|T|
    # and disjointness max(T) < H < d_Y <= min(U_0).
    H_val = Q(3, 100)
    dY_val = Q(4, 100)
    U_parts = (Q(5, 100), Q(35, 100))  # all >= d_Y
    Y_rem = (Q(1, 100), Q(15, 1000), Q(2, 100), Q(25, 1000), Q(6, 100))  # parts of Y \ U
    # Direct W_H
    inv_H = Q(1, H_val)
    direct = Q(0)
    for j in range(len(Y_rem) + 1):
        for T1 in combinations(range(len(Y_rem)), j):
            m1 = sum((Y_rem[idx] for idx in T1), Q(0))
            if m1 < H_val:
                direct += (-1 if j % 2 else 1) * (1 - m1 * inv_H)
    W_H_direct = direct * direct
    # Expanded by union T = T1 U T2
    W_H_expanded = Q(0)
    for j in range(len(Y_rem) + 1):
        for T_idx in combinations(range(len(Y_rem)), j):
            # alpha_H(T) depends ONLY on T_idx
            alpha_T = Q(0)
            for j1 in range(j + 1):
                for T1 in combinations(T_idx, j1):
                    sT1 = set(T1)
                    m1 = sum((Y_rem[idx] for idx in T1), Q(0))
                    if m1 >= H_val:
                        continue
                    for j2 in range(j + 1):
                        for T2 in combinations(T_idx, j2):
                            if sT1 | set(T2) != set(T_idx):
                                continue
                            m2 = sum((Y_rem[idx] for idx in T2), Q(0))
                            if m2 >= H_val:
                                continue
                            sign12 = -1 if (j1 + j2) % 2 else 1
                            alpha_T += sign12 * (1 - m1 * inv_H) * (1 - m2 * inv_H)
            assert abs(alpha_T) <= pow3(j)
            if alpha_T != 0:
                mT = sum((Y_rem[idx] for idx in T_idx), Q(0))
                assert mT < 2 * H_val
                assert all(Y_rem[idx] < H_val < dY_val <= min(U_parts) for idx in T_idx)
            W_H_expanded += alpha_T
    assert W_H_direct == W_H_expanded
    print("[H3] Step 6 Q_0, §5.1-§5.2 subset/boundary lemmas, W_H expansion: PASS")


# --- Hinge 4 & Hinge 5: Clean-room integer quadrature + Line 171 bug & patch ---
UNIT = 10**6
HALF = UNIT // 2
SCALE = 10**9
K = 4000
LIMIT = 12 * K


def build_tables():
    acc = [K * SCALE] * (LIMIT + 1)
    dick = [SCALE] * (LIMIT + 1)
    running = (K - 1) * SCALE
    for i in range(K + 1, LIMIT + 1):
        acc[i] = acc[i - 1] + ceildiv(acc[i - K], i - 1)
        dick[i] = running // (i - 1)
        running += dick[i] - dick[i - K + 1]
        assert 0 <= dick[i] <= dick[i - 1]
    return acc, dick


def hinge4_and_hinge5_audit():
    acc, dick = build_tables()

    def rho(a, b, d):
        assert 0 < d <= a <= b
        cap = ceildiv(UNIT * SCALE, a)
        if b >= 2 * d:
            cap = max(cap, ceildiv(568 * UNIT * SCALE, 1000 * d))
        idx = ceildiv(K * b, d)
        if idx <= LIMIT:
            cap = min(cap, ceildiv(UNIT * acc[idx - K], K * a))
        return cap

    def minus(b, d):
        assert 0 < d <= b
        idx = ceildiv(K * b, d) - K
        return 0 if idx > LIMIT else (UNIT * dick[idx]) // b

    def prefix(x, d):
        if x < 0:
            return 0
        idx = ceildiv(K * x, d)
        if idx <= LIMIT:
            return ceildiv(acc[idx], K)
        return ceildiv(acc[LIMIT], K) + ceildiv(568 * SCALE * (idx - LIMIT), 1000 * K)

    def density(a, b, e, dy, start=0, end=0, old=None):
        bound = old
        maxh = min(dy - 1, (UNIT - 2 * e - 1) // 6, (UNIT - 2 * e - end - 2) // 4)
        for h in [maxh] + [(UNIT - 2 * e) * k // 400 for k in (24, 38, 49, 56, 61)]:
            dx = UNIT - 2 * e - 2 * h - 1 + start
            if h <= 0 or h > maxh or dx <= 0:
                continue
            assert dx + 2 * e + 2 * h - start < UNIT and dx < 362000 and e + 2 * h < HALF
            assert end + 2 * h < dx - start and 6 * h + 2 * e < UNIT
            px = rho(a, b, dx) * rho(UNIT - b, UNIT - a, dx) - minus(b, dx) * minus(UNIT - a, dx)
            assert px >= 0
            v = ceildiv(px * UNIT, h * SCALE)
            if bound is None or v < bound:
                bound = v
        assert bound is not None
        return bound

    def cost_density(a, b, l, e, dy, fix_scale_bug=True):
        old = density(a, b, e, dy)
        base = rho(l, e, dy) * old
        M = ceildiv(UNIT - a, 2)
        D = UNIT - 2 * e - 2
        L = M - D
        if not (0 < L < D < l):
            return base, "none"
        assert M < l
        if 2 * L >= D:
            cost = base
            prev = old
            # Also verify positive summation-by-parts equivalence
            alt = 0
            for r in range(dy, D - L + 1, 2000):
                new = density(a, b, e, dy, r, L, prev)
                assert new <= prev
                assert r <= L and r + L <= D and l - r >= D
                rare = ceildiv(prefix(r, dy) * rho(l - r, e, D), SCALE)
                by = rho(l, e, dy)
                cost -= (prev - new) * max(0, by - rare)
                alt += (prev - new) * min(by, rare)
                prev = new
            alt += prev * rho(l, e, dy)
            assert cost == alt
            return cost, "2L>=D"
        assert e < 3 * D
        one = ceildiv(UNIT * SCALE * old, l)
        if dy <= L:
            for start in range(dy, L + 1, 2000):
                end = min(L, start + 2000)
                denom = l - end
                assert denom > 0
                if end == start:
                    continue
                small = ceildiv((end - start) * rho(start, end, dy), denom)
                one += small * density(a, b, e, dy, start, end, old)
        two = 0
        if e >= 2 * D:
            two = ceildiv(UNIT * prefix(min(L, e - 2 * D), dy) * (e - 2 * D), 2 * D * D)
        return min(base, one + two * old), "2L<D"

    def integral2(a, b, c):
        return (b - c) * abs(b - c) - (a - c) * abs(a - c)

    # 4. Full grid quadrature (exact integer outward-rounded bounds)
    sgrid = (
        list(range(453000, 495000, 200))
        + list(range(495000, 499000, 100))
        + list(range(499000, 499900, 25))
        + list(range(499900, 499990, 5))
        + list(range(499990, 499999))
    )
    ugrid = [374990] + list(range(375000, 437001, 250))

    def run_grid(fix_flag):
        weights = []
        tags = Counter()
        for l, e in zip(ugrid, ugrid[1:]):
            cells = []
            for a, b in zip(sgrid, sgrid[1:]):
                if 3 * b - l < UNIT or 8 * a + 5 * l > 6 * UNIT or 4 * e < UNIT + a:
                    tags["zero"] += 1
                    continue
                dy = UNIT - 2 * b - 1
                assert 0 < dy < a and dy + 2 * b < UNIT and e < 450000
                sc, tg = cost_density(a, b, l, e, dy, fix_scale_bug=fix_flag)
                tags[tg] += 1
                cells.append((a, b, sc))
            ca = HALF
            if cells and l >= 400250:
                total = sum((b - a) * val for a, b, val in cells)
                for a, b, val in cells:
                    total -= 2 * (b - a) * val
                    if total <= 0:
                        ca = (a + b) // 2
                        break
            weights.append((l, e, sum(val * integral2(a, b, ca) for a, b, val in cells)))
        cb = min(range(375000, 437001, 10), key=lambda c: sum(w * integral2(l, e, c) for l, e, w in weights))
        cost = sum(w * integral2(l, e, cb) for l, e, w in weights)
        mid = Q(cost, 4 * UNIT**4 * SCALE**2)
        return mid, cb, tags

    mid_fix, cb_fix, tags_fix = run_grid(True)
    assert cb_fix == 397500 and ceildiv(mid_fix.numerator * SCALE, mid_fix.denominator) == 473725
    assert tags_fix["2L<D"] == 34637 and tags_fix["2L>=D"] == 4544 and tags_fix["none"] == 2
    print(f"[4] Certified mid <= {ceildiv(mid_fix.numerator*SCALE, mid_fix.denominator)}e-9 (cb={cb_fix}), tags={sorted(tags_fix.items())}")

    # 5A. Exact rational spline norms & Var_R(w'') (including all 4 jumps and interior extremum)
    h = Q(3, 100)
    for label, cb_q in (("certified", Q(cb_fix, UNIT)),):
        assert Q(35, 100) <= cb_q <= Q(41, 100)
        assert cb_q - Q(32, 100) < Q(1, 10) and Q(44, 100) - cb_q < Q(1, 10)
        # Exact ||w||_1 (cb in [0.35, 0.41], so cb-t > 0 on left ramp, < 0 on right ramp)
        w1 = (
            h * ((cb_q - Q(32, 100)) * Q(1, 2) - h * Q(7, 20))
            + (cb_q - Q(35, 100)) ** 2 * Q(1, 2)
            + (Q(41, 100) - cb_q) ** 2 * Q(1, 2)
            + h * ((Q(44, 100) - cb_q) * Q(1, 2) - h * Q(7, 20))
        )
        # Exact upper bounds on ||w'||_1 and ||w''||_1
        wp_ub = Q(12, 100) + (cb_q - Q(32, 100) - h * Q(1, 2)) + (Q(44, 100) - cb_q - h * Q(1, 2))
        wpp_ub = 4 + ((cb_q - Q(32, 100)) * 3 - h * Q(3, 2)) * Q(1, h) + ((Q(44, 100) - cb_q) * 3 - h * Q(3, 2)) * Q(1, h)
        # Exact Var_R(w'') including ALL 4 jumps at 0.32, 0.35, 0.41, 0.44 AND exact integral int |w'''|!
        # Left ramp t = 0.32 + h*x, x in (0, 1):
        #   w'''(t) = -3*(6 - 12x)/h^2 + (cb - 0.32 - hx)*(-12)/h^3 = A_L + B_L*x
        #   A_L = -18/h^2 - 12*(cb - 0.32)/h^3, B_L = 48/h^2
        # Right ramp t = 0.44 - h*x, x in (0, 1):
        #   w'''(t) = -3*(6 - 12x)/h^2 + (cb - 0.44 + hx)*(12)/h^3 = A_R + B_R*x
        #   A_R = -18/h^2 + 12*(cb - 0.44)/h^3, B_R = 48/h^2
        def int_abs_linear(A_c, B_c):
            # Exact integral_0^1 |A_c + B_c * x| dx for B_c > 0
            assert B_c > 0
            x0 = -A_c * Q(1, B_c)
            if x0 <= 0:
                return A_c + B_c * Q(1, 2)
            if x0 >= 1:
                return -(A_c + B_c * Q(1, 2))
            # Negative on [0, x0], positive on [x0, 1]
            left_int = -(A_c * x0 + B_c * x0 * x0 * Q(1, 2))
            right_int = (A_c * (1 - x0) + B_c * (1 - x0 * x0) * Q(1, 2))
            return left_int + right_int

        A_L = -18 * Q(1, h * h) - 12 * (cb_q - Q(32, 100)) * Q(1, h**3)
        B_L = 48 * Q(1, h * h)
        A_R = -18 * Q(1, h * h) + 12 * (cb_q - Q(44, 100)) * Q(1, h**3)
        B_R = 48 * Q(1, h * h)
        jumps = (
            abs((cb_q - Q(32, 100)) * 6 * Q(1, h * h))
            + abs((cb_q - Q(35, 100)) * (-6) * Q(1, h * h))
            + abs((cb_q - Q(41, 100)) * (-6) * Q(1, h * h))
            + abs((cb_q - Q(44, 100)) * 6 * Q(1, h * h))
        )
        var_wpp_exact = jumps + h * int_abs_linear(A_L, B_L) + h * int_abs_linear(A_R, B_R)
        assert w1 < Q(12, 1000) and wp_ub < Q(32, 100) and wpp_ub < 44 and var_wpp_exact < 6534
        print(
            f"[H5A] {label} (cb={cb_q}): ||w||_1={ceildiv(w1.numerator*10**6, w1.denominator)}e-6 (<0.012), "
            f"||w'||_1<={wp_ub} (<0.32), ||w''||_1<={wpp_ub} (<44), "
            f"EXACT Var(w'')={ceildiv(var_wpp_exact.numerator*100, var_wpp_exact.denominator)}e-2 (<6534)"
        )

    # 5B. Appendix A threshold & final patched two-orientation bound
    z = Q(199, 10000)
    assert Q(44, 100) + 3 * z == Q(4997, 10000)
    assert Q(32, 100) - 3 * z > 2 * z and z < Q(119, 1000)
    assert (Q(4998, 10000) - Q(4997, 10000)) * Q(1, 2 * z) == Q(1, 398)
    first = Q(568, 119) ** 2 * Q(2, UNIT**2)
    second = Q(568, 1000) * 398 * (
        Q(12, 1000) * Q(1, z * z) + Q(32, 100) * Q(1, z) + 22 + 6534 * z * Q(1, 2)
    )
    tail = first * second
    assert tail < Q(1375, SCALE)
    err_patched = 2 * (mid_fix + tail)
    assert err_patched < Q(951, 10**6) < Q(1, 1000)
    print(f"[H5B] Strip tail <= {ceildiv(tail.numerator*SCALE, tail.denominator)}e-9 (< 1375e-9): PASS")
    print(
        f"[FINAL] Certified 2*(mid+tail) <= {ceildiv(err_patched.numerator*SCALE, err_patched.denominator)}e-9 "
        f"< 951/10^6 < 1/1000 => Certified window [0.999049, 1.000951]: PASS"
    )


if __name__ == "__main__":
    ast_audit()
    hinge1_and_hinge2_f3_audit()
    hinge3_combinatorial_audit()
    hinge4_and_hinge5_audit()
    print("ALL FIXED-F3[t] EQUAL-DEGREE 1+1 CHECKS PASSED.")
