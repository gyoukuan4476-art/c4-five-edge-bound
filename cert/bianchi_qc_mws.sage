# cert/bianchi_qc_mws.sage
# Sealed Bianchi (2020) Quadratic Chabauty + Mordell-Weil Sieve Engine
#   - Exact non-archimedean local height tree proof (W_q, unresolved_balls == 0)
#   - Cross-check against Sage built-in non_archimedean_local_height
#   - Generator saturation verification (E.saturation([G])[1] == 1)
#   - Defect D3 sealed: even-series odd-coeff assert + u = t^2 deflation + strict tail/coeff precision asserts
#   - Defect D4 sealed: strict MWS good-reduction assert + precision_absolute() >= e_i + 3 assert
#   - Built-in false-negative self-tests (C2, C_s, and external 92b1 x 184b1)

import math
from itertools import product as cart_prod


def search_rat_pts_even_sextic(coeffs, H_max=60):
    a0, a2, a4, a6 = [ZZ(c) for c in coeffs]
    pts = []
    if a6 > 0 and a6.is_square():
        s6 = int(a6.sqrt())
        pts.extend([("oo", s6), ("oo", -s6)])
    if a0 >= 0 and a0.is_square():
        s0 = int(a0.sqrt())
        pts.append((QQ(0), QQ(s0)))
        if s0 != 0:
            pts.append((QQ(0), QQ(-s0)))
    for b in range(1, H_max + 1):
        b2 = b * b; b4 = b2 * b2; b6 = b4 * b2
        for a in range(1, H_max + 1):
            if gcd(a, b) != 1:
                continue
            val = a6 * a^6 + a4 * a^4 * b2 + a2 * a^2 * b4 + a0 * b6
            if val >= 0 and val.is_square():
                yv = val.sqrt()
                vq = QQ(a) / QQ(b)
                yq = QQ(yv) / QQ(b^3)
                for sv in (vq, -vq):
                    pts.append((sv, yq))
                    if yq != 0:
                        pts.append((sv, -yq))
    return pts


def silverman_local_height_nonarch(E, q, Q):
    if Q.is_zero():
        return QQ(0)
    a1, a2, a3, a4, a6 = [QQ(c) for c in E.a_invariants()]
    b2, b4, b6, b8 = [QQ(c) for c in E.b_invariants()]
    c4 = QQ(E.c_invariants()[0])
    N_val = ZZ(E.discriminant()).valuation(q)
    xQ, yQ = QQ(Q[0]), QQ(Q[1])
    A_v = 3*xQ^2 + 2*a2*xQ + a4 - a1*yQ
    B_v = 2*yQ + a1*xQ + a3
    C_v = 3*xQ^4 + b2*xQ^3 + 3*b4*xQ^2 + 3*b6*xQ + b8

    def val_q(z):
        return 999999 if z == 0 else QQ(z).valuation(q)

    if val_q(A_v) <= 0 or val_q(B_v) <= 0:
        return QQ(max(0, -val_q(xQ))) / QQ(2)
    if val_q(c4) == 0:
        n_v = min(val_q(B_v), QQ(N_val) / QQ(2))
        return -n_v * (N_val - n_v) / (2 * N_val)
    vB = val_q(B_v); vC = val_q(C_v)
    if vC >= 3 * vB:
        return -QQ(vB) / QQ(3)
    return -QQ(vC) / QQ(8)


def verify_local_height_vs_sage_builtin(E, G, bad_qs, k_max=15):
    for q in bad_qs:
        log_q = RealField(100)(q).log()
        for k in range(1, k_max + 1):
            Q = k * G
            r_silv = silverman_local_height_nonarch(E, q, Q)
            lh_sage = Q.non_archimedean_local_height(q, prec=100, weighted=False)
            diff_q = QQ(RR(lh_sage / log_q - RealField(100)(2 * r_silv)).nearby_rational(max_error=1e-18))
            assert diff_q == 0, f"Local height mismatch vs Sage built-in on {E.cremona_label()} q={q} k={k}: diff={diff_q}"


def compute_exact_bad_prime_Wq(a0, a2, a4, a6, f6_p, E1, E2, iso1, iso2, pts_info, q):
    Qq = Qp(q, prec=35)

    def val_qq(z):
        return 999999 if z == 0 else int(z.valuation())

    def r_q_min_Qp(E, xQ, yQ):
        a1, a2e, a3, a4e, a6e = [Qq(c) for c in E.a_invariants()]
        b2, b4, b6, b8 = [Qq(c) for c in E.b_invariants()]
        c4 = Qq(E.c_invariants()[0])
        N_val = ZZ(E.discriminant()).valuation(q)
        A_v = 3*xQ^2 + 2*a2e*xQ + a4e - a1*yQ
        B_v = 2*yQ + a1*xQ + a3
        C_v = 3*xQ^4 + b2*xQ^3 + 3*b4*xQ^2 + 3*b6*xQ + b8
        if val_qq(A_v) <= 0 or val_qq(B_v) <= 0:
            return QQ(max(0, -val_qq(xQ))) / QQ(2)
        if val_qq(c4) == 0:
            n_v = min(val_qq(B_v), QQ(N_val) / QQ(2))
            return -n_v * (N_val - n_v) / (2 * N_val)
        vB = val_qq(B_v); vC = val_qq(C_v)
        if vC >= 3 * vB:
            return -QQ(vB) / QQ(3)
        return -QQ(vC) / QQ(8)

    def map_iso_Qp(iso, X_raw, Y_raw):
        ui, ri, si, ti = [Qq(c) for c in iso.tuple()]
        return (X_raw - ri) / (ui^2), (Y_raw - si*(X_raw - ri) - ti) / (ui^3)

    for info in pts_info:
        if info["raw_v"] not in ("oo", 0):
            vv_t, yy_t = QQ(info["raw_v"]), QQ(info["raw_y"])
            x1_t, _ = map_iso_Qp(iso1, Qq(a6*vv_t^2), Qq(a6*yy_t))
            assert (x1_t - Qq(info["Q1"][0])).valuation() >= 20
            x2_t, _ = map_iso_Qp(iso2, Qq(a0/vv_t^2), Qq(a0*yy_t/vv_t^3))
            assert (x2_t - Qq(info["Q2"][0])).valuation() >= 20
            break

    N1 = ZZ(E1.discriminant()).valuation(q)
    N2 = ZZ(E2.discriminant()).valuation(q)
    M_tail = max(6, N1 + 4, N2 + 4, abs(QQ(a0).valuation(q)) + 4, abs(QQ(a6).valuation(q)) + 4)
    Wq_vals = set()

    if Qq(a6).is_square():
        v_big = Qq(q)^(-M_tail)
        y_big = (Qq(a6)*v_big^6 + Qq(a4)*v_big^4 + Qq(a2)*v_big^2 + Qq(a0)).sqrt()
        for ys in (y_big, -y_big):
            x1, y1 = map_iso_Qp(iso1, Qq(a6)*v_big^2, Qq(a6)*ys)
            x2, y2 = map_iso_Qp(iso2, Qq(a0)/v_big^2, Qq(a0)*ys/v_big^3)
            r_t1 = r_q_min_Qp(E1, x1, y1) - r_q_min_Qp(E2, x2, y2) + QQ(-M_tail)
            v_big2 = Qq(q)^(-(M_tail + 20))
            y_big2 = (Qq(a6)*v_big2^6 + Qq(a4)*v_big2^4 + Qq(a2)*v_big2^2 + Qq(a0)).sqrt()
            if (y_big2 / v_big2^3 - ys / v_big^3).valuation() < 5:
                y_big2 = -y_big2
            x1b, y1b = map_iso_Qp(iso1, Qq(a6)*v_big2^2, Qq(a6)*y_big2)
            x2b, y2b = map_iso_Qp(iso2, Qq(a0)/v_big2^2, Qq(a0)*y_big2/v_big2^3)
            r_t2 = r_q_min_Qp(E1, x1b, y1b) - r_q_min_Qp(E2, x2b, y2b) + QQ(-(M_tail + 20))
            assert r_t1 == r_t2
            Wq_vals.add(r_t1)

    if Qq(a0).is_square():
        v_sm = Qq(q)^(M_tail)
        y_sm = (Qq(a6)*v_sm^6 + Qq(a4)*v_sm^4 + Qq(a2)*v_sm^2 + Qq(a0)).sqrt()
        for ys in (y_sm, -y_sm):
            x1, y1 = map_iso_Qp(iso1, Qq(a6)*v_sm^2, Qq(a6)*ys)
            x2, y2 = map_iso_Qp(iso2, Qq(a0)/v_sm^2, Qq(a0)*ys/v_sm^3)
            r_t1 = r_q_min_Qp(E1, x1, y1) - r_q_min_Qp(E2, x2, y2) + QQ(M_tail)
            v_sm2 = Qq(q)^(M_tail + 20)
            y_sm2 = (Qq(a6)*v_sm2^6 + Qq(a4)*v_sm2^4 + Qq(a2)*v_sm2^2 + Qq(a0)).sqrt()
            if (y_sm2 - ys).valuation() < 5:
                y_sm2 = -y_sm2
            x1b, y1b = map_iso_Qp(iso1, Qq(a6)*v_sm2^2, Qq(a6)*y_sm2)
            x2b, y2b = map_iso_Qp(iso2, Qq(a0)/v_sm2^2, Qq(a0)*y_sm2/v_sm2^3)
            r_t2 = r_q_min_Qp(E1, x1b, y1b) - r_q_min_Qp(E2, x2b, y2b) + QQ(M_tail + 20)
            assert r_t1 == r_t2
            Wq_vals.add(r_t1)

    E1_inv = ([Qq(c) for c in E1.a_invariants()], [Qq(c) for c in E1.b_invariants()], Qq(E1.c_invariants()[0]), N1)
    E2_inv = ([Qq(c) for c in E2.a_invariants()], [Qq(c) for c in E2.b_invariants()], Qq(E2.c_invariants()[0]), N2)
    u1q, _, s1q, _ = [Qq(c) for c in iso1.tuple()]
    u2q, _, s2q, _ = [Qq(c) for c in iso2.tuple()]
    f6_derivs = [f6_p.derivative(m) / factorial(m) for m in range(7)]

    def check_E_const_on_ball(E_invs, x0, y0, vx_err, vy_err):
        (a1, a2e, a3, a4e, a6e), (b2, b4, b6, b8), c4, Nv = E_invs
        vx0 = min(0, val_qq(x0))
        vA_err = min(vx_err + vx0, vy_err)
        vB_err = min(vy_err + (1 if q == 2 else 0), vx_err)
        vC_err = vx_err + 3 * vx0
        A0 = 3*x0^2 + 2*a2e*x0 + a4e - a1*y0
        B0 = 2*y0 + a1*x0 + a3
        C0 = 3*x0^4 + b2*x0^3 + 3*b4*x0^2 + 3*b6*x0 + b8
        vA = val_qq(A0); vB = val_qq(B0); vC = val_qq(C0); vx = val_qq(x0)

        if (vA <= 0 and vA < vA_err) or (vB <= 0 and vB < vB_err):
            if vx < vx_err:
                return True, QQ(max(0, -vx)) / QQ(2)
            elif vx >= 0 and vx_err >= 0:
                return True, QQ(0)
            return False, None
        if not ((vA > 0 and vA_err > 0) and (vB > 0 and vB_err > 0)):
            return False, None
        if val_qq(c4) == 0:
            if 2 * vB >= Nv and 2 * vB_err >= Nv:
                n_v = QQ(Nv) / QQ(2)
                return True, -n_v * (Nv - n_v) / (2 * Nv)
            if 2 * vB < Nv and vB < vB_err:
                n_v = QQ(vB)
                return True, -n_v * (Nv - n_v) / (2 * Nv)
            return False, None
        if vB < vB_err and vC < vC_err:
            return True, (-QQ(vB) / QQ(3) if vC >= 3 * vB else -QQ(vC) / QQ(8))
        if vB < vB_err and vC >= 3 * vB and vC_err >= 3 * vB:
            return True, -QQ(vB) / QQ(3)
        return False, None

    max_depth = 14
    unresolved_balls = 0

    def explore_ball(k, u0, depth):
        nonlocal unresolved_balls
        v0 = Qq(q)^k * Qq(u0)
        veps = k + depth
        fv0 = Qq(a6)*v0^6 + Qq(a4)*v0^4 + Qq(a2)*v0^2 + Qq(a0)
        v_df = min(val_qq(Qq(f6_derivs[m](v0))) + m * veps for m in range(1, 7))
        vf0 = val_qq(fv0)
        sq_margin = 3 if q == 2 else 1

        if vf0 < v_df - sq_margin + 1:
            if not fv0.is_square():
                return
            y0 = fv0.sqrt()
            vy_err = v_df - (vf0 // 2) - (1 if q == 2 else 0)
            vX1r_err = val_qq(Qq(a6)) + min(k + veps, 2 * veps)
            vY1r_err = val_qq(Qq(a6)) + vy_err
            vX2r_err = val_qq(Qq(a0)) + min(veps - 3*k, 2*veps - 4*k)
            vY2r_err = val_qq(Qq(a0)) + min(vy_err - 3*k, (vf0 // 2) + veps - 4*k)
            vu1 = val_qq(u1q); vu2 = val_qq(u2q)
            vx1_err = vX1r_err - 2*vu1; vy1_err = min(vY1r_err, val_qq(s1q) + vX1r_err) - 3*vu1
            vx2_err = vX2r_err - 2*vu2; vy2_err = min(vY2r_err, val_qq(s2q) + vX2r_err) - 3*vu2
            both_ok = True
            for ys in (y0, -y0):
                x1, y1 = map_iso_Qp(iso1, Qq(a6)*v0^2, Qq(a6)*ys)
                x2, y2 = map_iso_Qp(iso2, Qq(a0)/v0^2, Qq(a0)*ys/v0^3)
                ok1, r1v = check_E_const_on_ball(E1_inv, x1, y1, vx1_err, vy1_err)
                ok2, r2v = check_E_const_on_ball(E2_inv, x2, y2, vx2_err, vy2_err)
                if ok1 and ok2:
                    Wq_vals.add(r1v - r2v + QQ(k))
                else:
                    both_ok = False
                    break
            if both_ok:
                return

        if depth >= max_depth:
            vy_w_err = v_df // 2
            vX1r_err = val_qq(Qq(a6)) + min(k + veps, 2 * veps)
            vY1r_err = val_qq(Qq(a6)) + vy_w_err
            vX2r_err = val_qq(Qq(a0)) + min(veps - 3*k, 2*veps - 4*k)
            vY2r_err = val_qq(Qq(a0)) + min(vy_w_err - 3*k, vy_w_err + veps - 4*k)
            vu1 = val_qq(u1q); vu2 = val_qq(u2q)
            vx1_err = vX1r_err - 2*vu1; vy1_err = min(vY1r_err, val_qq(s1q) + vX1r_err) - 3*vu1
            vx2_err = vX2r_err - 2*vu2; vy2_err = min(vY2r_err, val_qq(s2q) + vX2r_err) - 3*vu2
            x1, y1 = map_iso_Qp(iso1, Qq(a6)*v0^2, Qq(0))
            x2, y2 = map_iso_Qp(iso2, Qq(a0)/v0^2, Qq(0))
            ok1, r1v = check_E_const_on_ball(E1_inv, x1, y1, vx1_err, vy1_err)
            ok2, r2v = check_E_const_on_ball(E2_inv, x2, y2, vx2_err, vy2_err)
            if ok1 and ok2:
                Wq_vals.add(r1v - r2v + QQ(k))
                return
            unresolved_balls += 1
            return

        step_q = q^depth
        for j in range(q):
            explore_ball(k, u0 + j * step_q, depth + 1)

    for k in range(-M_tail + 1, M_tail):
        for u0 in range(1, q):
            explore_ball(k, u0, 1)

    return sorted(Wq_vals), unresolved_balls


def run_sealed_bianchi_qc_mws(
    name, coeffs_0246, primes_list, prec=28,
    expected_W_by_q=None, hide_v_set=None,
    check_builtin_lh=True, expected_known_count=12, mws_max_q=5000
):
    """
    Sealed Bianchi (2020) Quadratic Chabauty + MWS certification for
      C: Y^2 = a6*v^6 + a4*v^4 + a2*v^2 + a0.
    """
    a0, a2, a4, a6 = [QQ(c) for c in coeffs_0246]
    E1_r = EllipticCurve([0, a4, 0, a2*a6, a0*a6^2])
    E2_r = EllipticCurve([0, a2, 0, a4*a0, a6*a0^2])
    E1 = E1_r.minimal_model(); E2 = E2_r.minimal_model()
    iso1 = E1_r.isomorphism_to(E1); iso2 = E2_r.isomorphism_to(E2)

    for E_cur in (E1, E2):
        rk_mw = int(E_cur.rank(only_use_mwrank=True))
        rb = tuple(int(x) for x in E_cur.rank_bounds())
        to = int(E_cur.torsion_order())
        G_cur = E_cur.gens()[0]
        sat_idx = int(E_cur.saturation([G_cur])[1])
        assert rk_mw == 1 and rb == (1, 1) and to == 1 and sat_idx == 1, \
            f"Rank/torsion/saturation check failed on {E_cur.cremona_label()}!"

    G1, G2 = E1.gens()[0], E2.gens()[0]
    u1_q, r1_q, s1_q, t1_q = [QQ(c) for c in iso1.tuple()]
    u2_q, r2_q, s2_q, t2_q = [QQ(c) for c in iso2.tuple()]

    Rv = PolynomialRing(QQ, "vv"); vv = Rv.gen()
    f6_v = a6*vv^6 + a4*vv^4 + a2*vv^2 + a0
    disc_C = ZZ(abs(f6_v.discriminant()))
    bad_primes = sorted(set(
        [int(q) for q, _ in (ZZ(2) * ZZ(abs(a0)) * ZZ(abs(a6)) * disc_C).factor()]
        + [int(q) for q in E1.conductor().prime_factors()]
        + [int(q) for q in E2.conductor().prime_factors()]
    ))

    def phi1(v, y):
        return E1(0) if v == "oo" else iso1(E1_r(a6 * v^2, a6 * y))

    def phi2(v, y):
        if v == "oo":
            return iso2(E2_r(QQ(0), a0 * QQ(y)))
        if v == 0:
            return E2(0)
        return iso2(E2_r(a0 / v^2, a0 * y / v^3))

    all_pts = search_rat_pts_even_sextic([a0, a2, a4, a6], H_max=60)
    if expected_known_count is not None:
        assert len(all_pts) == expected_known_count, f"{name}: expected {expected_known_count} known pts, got {len(all_pts)}"

    tab1 = {k * G1: k for k in range(-12, 13)}
    tab2 = {k * G2: k for k in range(-12, 13)}
    pts_info = []
    for v, y in all_pts:
        Q1, Q2 = phi1(v, y), phi2(v, y)
        pts_info.append({
            "raw_v": v, "raw_y": y, "v": str(v), "y": str(y),
            "Q1": Q1, "Q2": Q2, "n1": tab1.get(Q1), "n2": tab2.get(Q2),
        })

    if check_builtin_lh:
        verify_local_height_vs_sage_builtin(E1, G1, [int(q) for q in E1.conductor().prime_factors()], k_max=15)
        verify_local_height_vs_sage_builtin(E2, G2, [int(q) for q in E2.conductor().prime_factors()], k_max=15)

    W_by_q = {}
    for q in bad_primes:
        Wq_list, unres = compute_exact_bad_prime_Wq(a0, a2, a4, a6, f6_v, E1, E2, iso1, iso2, pts_info, q)
        assert unres == 0, f"{name} q={q}: unresolved_balls={unres}!"
        W_by_q[q] = Wq_list
    if expected_W_by_q is not None:
        assert W_by_q == expected_W_by_q, f"{name}: W_by_q mismatch {W_by_q} vs {expected_W_by_q}"

    for info in pts_info:
        if info["raw_v"] in ("oo", 0):
            continue
        vv_q = QQ(info["raw_v"])
        for q in bad_primes:
            wq_p = silverman_local_height_nonarch(E1, q, info["Q1"]) - silverman_local_height_nonarch(E2, q, info["Q2"]) + QQ(vv_q.valuation(q))
            assert wq_p in W_by_q[q]
        extra_qs = set(ZZ(abs(vv_q.numerator())).prime_factors()) | set(ZZ(vv_q.denominator()).prime_factors())
        for q in extra_qs:
            if q in bad_primes:
                continue
            wq_p = silverman_local_height_nonarch(E1, q, info["Q1"]) - silverman_local_height_nonarch(E2, q, info["Q2"]) + QQ(vv_q.valuation(q))
            assert wq_p == 0

    hide_set = set(hide_v_set) if hide_v_set else set()
    visible_pts = [(info["raw_v"], info["raw_y"]) for info in pts_info if info["raw_v"] == "oo" or info["raw_v"] not in hide_set]
    hidden_pts = [(info["raw_v"], info["raw_y"]) for info in pts_info if info["raw_v"] != "oo" and info["raw_v"] in hide_set]

    per_prime = {}
    for p in primes_list:
        assert p not in bad_primes and E1.is_ordinary(p) and E2.is_ordinary(p)
        Qp_f = Qp(p, prec=prec)
        Fp = GF(p)
        Rfp = PolynomialRing(Fp, "vfp"); vfp = Rfp.gen()
        assert len((Fp(a6)*vfp^6 + Fp(a4)*vfp^4 + Fp(a2)*vfp^2 + Fp(a0)).roots()) == 0, f"{name} p={p}: unexpected Weierstrass root!"

        E1p = E1.change_ring(Fp); E2p = E2.change_ring(Fp)

        def mk_eng(E, G):
            hp = E.padic_height(p, prec=prec)
            hG = Qp_f(hp(G))
            fg = E.formal()
            lfg = fg.log(prec + 12)
            sig = E.padic_sigma(p, N=prec + 10)
            mg = lcm(int(E.change_ring(Fp)(G).order()), lcm([int(c) for c in E.tamagawa_numbers()]))
            Qg = mg * G
            tg = Qp_f(-Qg[0] / Qg[1])
            lG = sum(Qp_f(c) * (tg^i) for i, c in enumerate(lfg.list())) / Qp_f(mg)
            a1, a2e, a3, a4e, a6e = [QQ(c) for c in E.a_invariants()]
            # Verify c_norm == 2 normalization
            d_g = ZZ(Qg[0].denominator()).sqrt()
            sig_g = sum(Qp_f(c) * (tg^i) for i, c in enumerate(sig.list()))
            ratio = Qp_f(hp(Qg)) / (-(sig_g / Qp_f(d_g)).log(0))
            assert (ratio - Qp_f(2)).valuation() >= prec - 8

            def psi_m(m, xv, yv):
                if m == 1:
                    return xv.parent()(1)
                if m % 2 == 1:
                    return E.division_polynomial(m, x=xv, two_torsion_multiplicity=0)
                return (2*yv + a1*xv + a3) * E.division_polynomial(m, x=xv, two_torsion_multiplicity=0)

            return {"alpha": hG / (lG^2), "log_G": lG, "log_fg": lfg, "sigma": sig, "psi_m": psi_m}

        e1 = mk_eng(E1, G1); e2 = mk_eng(E2, G2)
        c_norm = QQ(2)
        Omega_list = []; seen = []
        for tup in cart_prod(*[W_by_q[q] for q in bad_primes]):
            vo = sum((Qp_f(c_norm * rq) * Qp_f(q).log(0) for q, rq in zip(bad_primes, tup) if rq != 0), Qp_f(0))
            if not any((vo - pr).valuation() >= prec - 6 for pr in seen):
                seen.append(vo); Omega_list.append(vo)

        N_deg = prec + 4
        Rt = PowerSeriesRing(Qp_f, "ts", default_prec=N_deg); ts = Rt.gen()

        def slog(s):
            c0 = s[0]; assert c0.valuation() == 0
            u = s / c0 - 1; res = Rt(c0.log(0)); uk = u
            for k in range(1, N_deg + 8):
                if uk.is_zero():
                    break
                res = (res + uk / Qp_f(k)) if k % 2 == 1 else (res - uk / Qp_f(k))
                uk *= u
            return res

        def ssqrt(s):
            c0 = s[0]; r = Rt(c0.sqrt())
            for _ in range(8):
                r = (r + s / r) / Qp_f(2)
            return r

        def ecmul(inv, m, x, y):
            a1, a2e, a3, a4e, a6e = inv
            rx, ry = x, y
            for b in bin(m)[2:][1:]:
                lam = (3*rx^2 + 2*a2e*rx + a4e - a1*ry) / (2*ry + a1*rx + a3)
                nx = lam^2 + a1*lam - a2e - 2*rx; ny = -(lam + a1)*nx - (ry - lam*rx + a3)
                rx, ry = nx, ny
                if b == "1":
                    lam = (y - ry) / (x - rx)
                    nx = lam^2 + a1*lam - a2e - rx - x; ny = -(lam + a1)*nx - (ry - lam*rx + a3)
                    rx, ry = nx, ny
            return rx, ry

        def eval_ll(E, eng, xs, ys, m):
            inv = [Qp_f(c) for c in E.a_invariants()]; a1, a2e, a3, a4e, a6e = inv
            lfg = [Qp_f(c) for c in eng["log_fg"].list()]; scs = [Qp_f(c) for c in eng["sigma"].list()]
            if m == 2:
                A = 3*xs^2 + 2*a2e*xs + a4e - a1*ys; B = 2*ys + a1*xs + a3
                Nx = A^2 + a1*A*B - (a2e + 2*xs)*B^2; Ny = -(A + a1*B)*Nx - B^2*(B*(ys + a3) - A*xs)
                ur = -Nx / Ny; tm = B * ur
                lm = Rt(0); tp = tm
                for k in range(1, len(lfg)):
                    if tp.is_zero(): break
                    if lfg[k] != 0: lm += lfg[k] * tp
                    tp *= tm
                sot = Rt(scs[1]); tp = tm
                for k in range(2, len(scs)):
                    if tp.is_zero(): break
                    if scs[k] != 0: sot += scs[k] * tp
                    tp *= tm
                return lm / Qp_f(2), -Qp_f(c_norm) * slog(ur * sot) / Qp_f(4)
            xA, yA = ecmul(inv, m - 1, xs, ys)
            dx = xA - xs; dy = yA - ys
            Nx = dy^2 + a1*dy*dx - (a2e + xA + xs)*dx^2; Ny = -(dy + a1*dx)*Nx - dx^2*(dx*(ys + a3) - dy*xs)
            ur = -Nx / Ny; tm = dx * ur
            lm = Rt(0); tp = tm
            for k in range(1, len(lfg)):
                if tp.is_zero(): break
                if lfg[k] != 0: lm += lfg[k] * tp
                tp *= tm
            sot = Rt(scs[1]); tp = tm
            for k in range(2, len(scs)):
                if tp.is_zero(): break
                if scs[k] != 0: sot += scs[k] * tp
                tp *= tm
            return lm / Qp_f(m), -Qp_f(c_norm) * slog((Nx/Ny) * (eng["psi_m"](m - 2, xs, ys) / eng["psi_m"](m - 1, xs, ys)^2) * sot) / Qp_f(m^2)

        def tail_lb(m1, m2):
            v1 = min(0, int(e1["alpha"].valuation())); v2 = min(0, int(e2["alpha"].valuation()))
            ls = max(2*ZZ(m1).valuation(p), 2*ZZ(m2).valuation(p), -v1 + 2*ZZ(m1).valuation(p), -v2 + 2*ZZ(m2).valuation(p)) + 1
            return min(n - int(math.floor(math.log(n, p))) for n in range(N_deg, N_deg + max(20, 2*p))) - ls

        def solve_roots(f_ser, tlb, is_even=False, n_len=None):
            if n_len is None:
                n_len = N_deg
            if is_even:
                # D3 SEAL: assert all odd coefficients == 0, substitute u = t^2, explicitly deflate u = 0!
                for ko in range(1, N_deg, 2):
                    assert f_ser[ko].is_zero() or int(f_ser[ko].valuation()) >= prec - 4
                M_u = (N_deg + 1) // 2
                u_cs = [f_ser[2*m] for m in range(M_u)]
                rts_t = []
                if u_cs[0].is_zero() or int(u_cs[0].valuation()) >= prec - 6:
                    rts_t.append(Qp_f(0))
                    h_cs = u_cs[1:]
                else:
                    h_cs = u_cs
                h_vals = [int(c.valuation()) for c in h_cs]; min_vh = min(h_vals)
                assert tlb > min_vh + 2
                if max(i for i, v in enumerate(h_vals) if v == min_vh) > 0:
                    for ur in solve_roots(Rt(h_cs), tlb, is_even=False, n_len=len(h_cs)):
                        if ur.is_zero() or int(ur.valuation()) >= prec - 6:
                            if not any(r.is_zero() for r in rts_t):
                                rts_t.append(Qp_f(0))
                        elif ur.is_square():
                            su = ur.sqrt()
                            rts_t.extend([su, -su])
                return rts_t
            cs = [f_ser[i] for i in range(n_len)]
            vals = [int(c.valuation()) for c in cs]; min_v = min(vals)
            assert tlb > min_v + 2
            for c in cs:
                if c.precision_absolute() != Infinity:
                    assert int(c.precision_absolute()) > min_v + 2
            N_s = max(i for i, v in enumerate(vals) if v == min_v)
            if N_s == 0:
                return []
            sh = Qp_f(p)^(-min_v); g_cs = [c * sh for c in cs]
            Rtp = PolynomialRing(Fp, "tp"); tpv = Rtp.gen()
            gm = sum(Fp(int(g_cs[i].lift()) % p) * (tpv^i) for i in range(N_s + 1))

            def evg(tv):
                val = Qp_f(0); dv = Qp_f(0); pw = Qp_f(1)
                for i in range(len(g_cs)):
                    val += g_cs[i] * pw
                    if i >= 1:
                        dv += Qp_f(i) * g_cs[i] * (tv^(i - 1))
                    pw *= tv
                return val, dv

            out = []
            for rf, mr in gm.roots():
                if mr == 1:
                    tc = Qp_f(int(rf))
                    for _ in range(10):
                        gv, dv = evg(tc)
                        if gv.valuation() >= prec - min_v - 4:
                            break
                        tc = tc - gv / dv
                    assert evg(tc)[0].valuation() >= prec - min_v - 6
                    out.append(tc)
                else:
                    r0q = Qp_f(int(rf)); tsub = r0q + Qp_f(p)*ts; gs = Rt(0); pw = Rt(1)
                    for i in range(len(g_cs)):
                        gs += g_cs[i] * pw; pw *= tsub
                    for sr in solve_roots(gs, tlb - min_v, is_even=False, n_len=n_len):
                        out.append(r0q + Qp_f(p)*sr)
            return out

        def evs(s, tv):
            acc = Qp_f(0); pw = Qp_f(1)
            for k in range(N_deg):
                acc += s[k] * pw; pw *= tv
            return acc

        def iso_Fp(iso, Xr, Yr):
            ui, ri, si, ti = [Fp(c) for c in iso.tuple()]
            return (Xr - ri) / (ui^2), (Yr - si*(Xr - ri) - ti) / (ui^3)

        vis_qp = [("oo", Qp_f(yr), str(vr), str(yr)) if vr == "oo" else (Qp_f(vr), Qp_f(yr), str(vr), str(yr)) for vr, yr in visible_pts]
        hid_qp = [(Qp_f(vr), Qp_f(yr), str(vr), str(yr)) for vr, yr in hidden_pts]

        def match_in(table, is_oo, vv_p, yy_p):
            for kv, ky, sv, sy in table:
                if is_oo:
                    if kv == "oo" and (yy_p - ky).valuation() >= 8:
                        return (sv, sy)
                else:
                    if kv != "oo" and (vv_p - kv).valuation() >= 8 and (yy_p - ky).valuation() >= 8:
                        return (sv, sy)
            return None

        cands = []
        # Type A: v0 in F_p^*
        for v0 in range(1, p):
            vf = Fp(v0); rhs = Fp(a6)*vf^6 + Fp(a4)*vf^4 + Fp(a2)*vf^2 + Fp(a0)
            if not rhs.is_square():
                continue
            for y0 in [rhs.sqrt(), -rhs.sqrt()]:
                vs = Qp_f(v0) + Qp_f(p)*ts
                ys = ssqrt(Qp_f(a6)*vs^6 + Qp_f(a4)*vs^4 + Qp_f(a2)*vs^2 + Qp_f(a0))
                if int(ys[0].lift()) % p != int(y0):
                    ys = -ys
                X1r, Y1r = Qp_f(a6)*vs^2, Qp_f(a6)*ys
                X2r, Y2r = Qp_f(a0)/vs^2, Qp_f(a0)*ys/vs^3
                x1s = (X1r - Qp_f(r1_q)) / Qp_f(u1_q^2); y1s = (Y1r - Qp_f(s1_q)*(X1r - Qp_f(r1_q)) - Qp_f(t1_q)) / Qp_f(u1_q^3)
                x2s = (X2r - Qp_f(r2_q)) / Qp_f(u2_q^2); y2s = (Y2r - Qp_f(s2_q)*(X2r - Qp_f(r2_q)) - Qp_f(t2_q)) / Qp_f(u2_q^3)
                m1 = int(E1p(*iso_Fp(iso1, Fp(a6)*vf^2, Fp(a6)*y0)).order())
                m2 = int(E2p(*iso_Fp(iso2, Fp(a0)/vf^2, Fp(a0)*y0/vf^3)).order())
                l1, lm1 = eval_ll(E1, e1, x1s, y1s, m1)
                l2, lm2 = eval_ll(E2, e2, x2s, y2s, m2)
                rs = e1["alpha"]*l1^2 - e2["alpha"]*l2^2 - (lm1 - lm2 - Qp_f(c_norm)*slog(vs))
                for om in Omega_list:
                    for rt in solve_roots(rs - om, tail_lb(m1, m2), is_even=False):
                        vp = evs(vs, rt); yp = evs(ys, rt)
                        cands.append({
                            "n1": evs(l1, rt) / e1["log_G"], "n2": evs(l2, rt) / e2["log_G"],
                            "known": match_in(vis_qp, False, vp, yp),
                            "hidden": match_in(hid_qp, False, vp, yp),
                        })

        # Type B: v = 0 disks (EVEN series, D3 sealed!)
        if Fp(a0).is_square() and Fp(a0) != 0:
            s0f = Fp(a0).sqrt()
            for y0 in (s0f, -s0f):
                vs = Qp_f(p)*ts
                ys = ssqrt(Qp_f(a6)*vs^6 + Qp_f(a4)*vs^4 + Qp_f(a2)*vs^2 + Qp_f(a0))
                if int(ys[0].lift()) % p != int(y0):
                    ys = -ys
                X1r, Y1r = Qp_f(a6)*vs^2, Qp_f(a6)*ys
                x1s = (X1r - Qp_f(r1_q)) / Qp_f(u1_q^2); y1s = (Y1r - Qp_f(s1_q)*(X1r - Qp_f(r1_q)) - Qp_f(t1_q)) / Qp_f(u1_q^3)
                m1 = int(E1p(*iso_Fp(iso1, Fp(0), Fp(a6)*y0)).order())
                l1, lm1 = eval_ll(E1, e1, x1s, y1s, m1)
                t2ov = -Qp_f(u2_q)*(Qp_f(a0) - Qp_f(r2_q)*vs^2) / (Qp_f(a0)*ys - Qp_f(s2_q)*vs*(Qp_f(a0) - Qp_f(r2_q)*vs^2) - Qp_f(t2_q)*vs^3)
                t2s = vs * t2ov
                lfg2 = [Qp_f(c) for c in e2["log_fg"].list()]; s2c = [Qp_f(c) for c in e2["sigma"].list()]
                l2 = Rt(0); tp = t2s
                for k in range(1, len(lfg2)):
                    if tp.is_zero(): break
                    if lfg2[k] != 0: l2 += lfg2[k] * tp
                    tp *= t2s
                s2ot = Rt(s2c[1]); tp = t2s
                for k in range(2, len(s2c)):
                    if tp.is_zero(): break
                    if s2c[k] != 0: s2ot += s2c[k] * tp
                    tp *= t2s
                rs = e1["alpha"]*l1^2 - e2["alpha"]*l2^2 - lm1 - Qp_f(c_norm)*slog(t2ov * s2ot)
                for om in Omega_list:
                    for rt in solve_roots(rs - om, tail_lb(m1, 1), is_even=True):
                        vp = evs(vs, rt); yp = evs(ys, rt)
                        cands.append({
                            "n1": evs(l1, rt) / e1["log_G"], "n2": evs(l2, rt) / e2["log_G"],
                            "known": match_in(vis_qp, False, vp, yp),
                            "hidden": match_in(hid_qp, False, vp, yp),
                        })

        # Type C: v = oo disks (EVEN series, D3 sealed!)
        if Fp(a6).is_square() and Fp(a6) != 0:
            s6f = Fp(a6).sqrt()
            for yw0 in (s6f, -s6f):
                ws = Qp_f(p)*ts
                yws = ssqrt(Qp_f(a6) + Qp_f(a4)*ws^2 + Qp_f(a2)*ws^4 + Qp_f(a0)*ws^6)
                if int(yws[0].lift()) % p != int(yw0):
                    yws = -yws
                X2r, Y2r = Qp_f(a0)*ws^2, Qp_f(a0)*yws
                x2s = (X2r - Qp_f(r2_q)) / Qp_f(u2_q^2); y2s = (Y2r - Qp_f(s2_q)*(X2r - Qp_f(r2_q)) - Qp_f(t2_q)) / Qp_f(u2_q^3)
                m2 = int(E2p(*iso_Fp(iso2, Fp(0), Fp(a0)*yw0)).order())
                l2, lm2 = eval_ll(E2, e2, x2s, y2s, m2)
                t1ow = -Qp_f(u1_q)*(Qp_f(a6) - Qp_f(r1_q)*ws^2) / (Qp_f(a6)*yws - Qp_f(s1_q)*ws*(Qp_f(a6) - Qp_f(r1_q)*ws^2) - Qp_f(t1_q)*ws^3)
                t1s = ws * t1ow
                lfg1 = [Qp_f(c) for c in e1["log_fg"].list()]; s1c = [Qp_f(c) for c in e1["sigma"].list()]
                l1 = Rt(0); tp = t1s
                for k in range(1, len(lfg1)):
                    if tp.is_zero(): break
                    if lfg1[k] != 0: l1 += lfg1[k] * tp
                    tp *= t1s
                s1ot = Rt(s1c[1]); tp = t1s
                for k in range(2, len(s1c)):
                    if tp.is_zero(): break
                    if s1c[k] != 0: s1ot += s1c[k] * tp
                    tp *= t1s
                rs = e1["alpha"]*l1^2 - e2["alpha"]*l2^2 + Qp_f(c_norm)*slog(t1ow * s1ot) + lm2
                for om in Omega_list:
                    for rt in solve_roots(rs - om, tail_lb(1, m2), is_even=True):
                        wp = evs(ws, rt); ywp = evs(yws, rt)
                        is_oo = (wp.valuation() >= prec - 8)
                        mk = match_in(vis_qp, True, wp, ywp) if is_oo else match_in(vis_qp, False, Qp_f(1)/wp, ywp/(wp^3))
                        mh = None if is_oo else match_in(hid_qp, False, Qp_f(1)/wp, ywp/(wp^3))
                        cands.append({
                            "n1": evs(l1, rt) / e1["log_G"], "n2": evs(l2, rt) / e2["log_G"],
                            "known": mk, "hidden": mh,
                        })

        known_recov = {c["known"] for c in cands if c["known"] is not None}
        assert len(known_recov) == len(visible_pts), \
            f"{name} p={p}: expected {len(visible_pts)} visible known points, recovered {len(known_recov)}!"

        alive = [c for c in cands if c["known"] is None and c["n1"].valuation() >= 0 and c["n2"].valuation() >= 0]

        # MWS with D4 SEAL (strict good reduction + precision_absolute >= e_i + 3!)
        aux = []
        for q in primes(5, mws_max_q):
            q = int(q)
            if q in bad_primes or q == p:
                continue
            m1q = int(E1.change_ring(GF(q))(G1).order())
            m2q = int(E2.change_ring(GF(q))(G2).order())
            ev1, ev2 = int(ZZ(m1q).valuation(p)), int(ZZ(m2q).valuation(p))
            if (ev1 >= 1 and ev2 >= 1) or ev1 >= 2 or ev2 >= 2:
                aux.append((q, m1q, m2q, ev1, ev2))
        aux.sort(key=lambda x: (-(x[3] + x[4]), x[0]))

        for q, m1q, m2q, ev1, ev2 in aux[:35]:
            if not alive:
                break
            assert (disc_C % q != 0) and (ZZ(abs(a0)) % q != 0) and (ZZ(abs(a6)) % q != 0)
            assert (E1.conductor() % q != 0) and (E2.conductor() % q != 0)
            Fq = GF(q); E1q = E1.change_ring(Fq); E2q = E2.change_ring(Fq)
            G1q = E1q(G1); G2q = E2q(G2)
            dl1 = {}; cur = E1q(0)
            for r in range(m1q):
                dl1[cur] = r; cur += G1q
            dl2 = {}; cur = E2q(0)
            for r in range(m2q):
                dl2[cur] = r; cur += G2q

            def iso_q(iso, Xr, Yr):
                ui, ri, si, ti = [Fq(c) for c in iso.tuple()]
                return (Xr - ri) / (ui^2), (Yr - si*(Xr - ri) - ti) / (ui^3)

            p1m, p2m = p^ev1, p^ev2; allowed = set()
            if Fq(a6).is_square():
                s6q = Fq(a6).sqrt()
                for yq in ([Fq(0)] if s6q == 0 else [s6q, -s6q]):
                    Q2c = E2q(*iso_q(iso2, Fq(0), Fq(a0)*yq))
                    if Q2c in dl2:
                        allowed.add((0, dl2[Q2c] % p2m))
            if Fq(a0).is_square():
                s0q = Fq(a0).sqrt()
                for yq in ([Fq(0)] if s0q == 0 else [s0q, -s0q]):
                    Q1c = E1q(*iso_q(iso1, Fq(0), Fq(a6)*yq))
                    if Q1c in dl1:
                        allowed.add((dl1[Q1c] % p1m, 0))
            for vi in range(1, q):
                vf = Fq(vi); rhs = Fq(a6)*vf^6 + Fq(a4)*vf^4 + Fq(a2)*vf^2 + Fq(a0)
                if not rhs.is_square():
                    continue
                for yf in ([Fq(0)] if rhs == 0 else [rhs.sqrt(), -rhs.sqrt()]):
                    Q1c = E1q(*iso_q(iso1, Fq(a6)*vf^2, Fq(a6)*yf))
                    Q2c = E2q(*iso_q(iso2, Fq(a0)/vf^2, Fq(a0)*yf/vf^3))
                    if Q1c in dl1 and Q2c in dl2:
                        allowed.add((dl1[Q1c] % p1m, dl2[Q2c] % p2m))
            nxt = []
            for fc in alive:
                assert int(fc["n1"].precision_absolute()) >= ev1 + 3
                assert int(fc["n2"].precision_absolute()) >= ev2 + 3
                if (int(fc["n1"].lift()) % p1m, int(fc["n2"].lift()) % p2m) in allowed:
                    nxt.append(fc)
            alive = nxt

        hid_surv = [c for c in alive if c["hidden"] is not None]
        fake_surv = [c for c in alive if c["hidden"] is None]
        if hide_set:
            assert len(hid_surv) == len(hidden_pts), f"{name} p={p}: FALSE NEGATIVE {len(hid_surv)}/{len(hidden_pts)}!"
            assert len(fake_surv) == 0, f"{name} p={p}: {len(fake_surv)} fakes survived alongside hidden pts!"
            print(f"    [SELFTEST PASS] {name:24s} p={p:2d} | hidden_survived={len(hid_surv)}/{len(hidden_pts)} | fakes=0")
            per_prime[str(p)] = {
                "hidden_survived": f"{len(hid_surv)}/{len(hidden_pts)}",
                "fakes_remaining": 0,
            }
        else:
            assert len(fake_surv) == 0, f"{name} p={p}: {len(fake_surv)} fakes survived!"
            print(f"    [QC+MWS PASS]   {name:10s} p={p:2d} (prec={prec}) | known={len(known_recov)}/{len(visible_pts)} | fakes=0 | W_q={ {q: [str(x) for x in v] for q, v in W_by_q.items()} }")
            per_prime[str(p)] = {
                "prec": int(prec),
                "known_recovered": f"{len(known_recov)}/{len(visible_pts)}",
                "fakes_remaining": 0,
            }

    return {
        "curve": name,
        "coeffs_0246": [int(c) for c in coeffs_0246],
        "E1": str(E1.cremona_label()),
        "E2": str(E2.cremona_label()),
        "saturation_indices": [1, 1],
        "W_by_q": {str(q): [str(x) for x in v] for q, v in W_by_q.items()},
        "primes": per_prime,
    }


def run_qc_false_negative_selftests():
    print("\n[Self-Test] False-Negative Benchmarks (Hidden True Rational Points Must Survive MWS 100%):")
    st_c2 = run_sealed_bianchi_qc_mws(
        "SELFTEST_C2_hide_2_3", [16, -24, 17, 1], [13], prec=25,
        expected_W_by_q={2: [QQ(0), QQ(1)/2], 53: [QQ(0)]},
        hide_v_set={QQ(2)/3, QQ(-2)/3}, check_builtin_lh=False, expected_known_count=12,
    )
    st_cs = run_sealed_bianchi_qc_mws(
        "SELFTEST_Cs_hide_4_7", [1, 2, 9, 4], [7], prec=25,
        expected_W_by_q={2: [QQ(0), QQ(1)/2], 29: [QQ(0)]},
        hide_v_set={QQ(4)/7, QQ(-4)/7}, check_builtin_lh=False, expected_known_count=12,
    )
    # External rank-(1,1) curve Y^2 = v^6 - 3*v^4 + 2*v^2 + 1 (92b1 x 184b1), hide v = +-2 (4 points)
    st_ext = run_sealed_bianchi_qc_mws(
        "SELFTEST_EXT_92b1x184b1", [1, 2, -3, 1], [7], prec=25,
        expected_W_by_q=None,
        hide_v_set={QQ(2), QQ(-2)}, check_builtin_lh=False, expected_known_count=None,
    )
    return {
        "C2_p13_hide_pm_2_3": st_c2["primes"]["13"],
        "Cs_p7_hide_pm_4_7": st_cs["primes"]["7"],
        "EXT_92b1x184b1_p7_hide_pm_2": st_ext["primes"]["7"],
    }
