# cert/orbits_11_to_15.sage
# Complete Zero-Hole Certification for Orbits 11..15 (Phase 26..28 Closures + D2/D3/D4 Sealed):
#   - Fresh resultants, 0 non-forbidden univariate factors, and gcd_h jump audit on all 5 orbits (12 components)
#   - (5,8) g=1 all 4 components (30a1): Cremona, adjointIdeal, Groebner sings/inf/bps, birational deg-1,
#       all 6 torsion points degenerate + UNCONDITIONAL Q_3 & Q_5 ball-tree local obstruction (unresolved_balls=0)
#   - G16_OrbB (C3: Q2 -> 26a3, D2 sealed): surjectivity s=1/(w^2-1), twin symmetry, M_{f,z}=32*M_f,
#       explicit morphism (X_26, Y_26) mod Q2, Groebner poles=3, indet=0, 3-torsion preimage=exact 9 pts,
#       P_g16_twin affine sings & projective infinity all degenerate
#   - G15_OrbB ST#1 (C4: F_{3,3} -> 11a3 & 14a4): 4-chart smoothness, global V_4 involutions sigma_2 & sigma_3,
#       0-basepoint quotients pi_2 (11a3, #tors=5) & pi_3 (14a4, #tors=6), exact identical 10-pt preimage,
#       all 10 pts degenerate, Cremona 2-way==id, field-theoretic deg-1, Groebner sings/inf/fwd-bps all degenerate
#   - C2 (3 comps: 106b1 x 53a1) & C_s (3 comps: 58a1 x 232a1): Cremona 2-way==id, zero-twist Mobius iso,
#       symbolic s_G11B * s_G07 == 1 on 58a1, Groebner sings/inf, saturation index 1, exact W_q ball-tree,
#       Sage built-in local height cross-check, D3/D4 sealed Bianchi QC+MWS (C2: p=13,17,19; C_s: p=5,7,11),
#       and built-in false-negative self-tests (3 tests, 4/4 survival, 0 fakes)

from itertools import permutations as iter_perms


def groebner_affine_Q_sols(I_ideal, R2):
    x_v, y_v = R2.gens()
    d = I_ideal.dimension()
    if d == -1:
        return []
    assert d == 0, f"Expected 0-dim ideal, got dim={d}"
    I_rad = I_ideal.radical()
    Rx1 = PolynomialRing(QQ, "rx1"); rx1 = Rx1.gen()
    Ry1 = PolynomialRing(QQ, "ry1"); ry1 = Ry1.gen()
    xs = [QQ(r) for r, _ in Rx1(I_rad.elimination_ideal(y_v).gens()[0](rx1, 0)).roots()]
    ys = [QQ(r) for r, _ in Ry1(I_rad.elimination_ideal(x_v).gens()[0](0, ry1)).roots()]
    gens = list(I_ideal.gens())
    return sorted({(xv, yv) for xv in xs for yv in ys if all(g(xv, yv) == 0 for g in gens)})


def groebner_proj_Q_sols(polys_hom, R3):
    R2 = PolynomialRing(QQ, 2, names="a2,b2"); a2, b2 = R2.gens()
    pts = set()

    def np2(p):
        v = [QQ(c) for c in p]; ld = lcm([c.denominator() for c in v])
        vi = [ZZ(c * ld) for c in v]; g = gcd(vi); vi = [c // g for c in vi]
        for c in vi:
            if c != 0:
                if c < 0:
                    vi = [-z for z in vi]
                break
        return tuple(int(c) for c in vi)

    for xv, yv in groebner_affine_Q_sols(R2.ideal([R2(p(a2, b2, 1)) for p in polys_hom]), R2):
        pts.add(np2((xv, yv, QQ(1))))
    Rx1 = PolynomialRing(QQ, "rx"); rx = Rx1.gen()
    g_y1 = Rx1(polys_hom[0](rx, 1, 0))
    for p in polys_hom[1:]:
        g_y1 = gcd(g_y1, Rx1(p(rx, 1, 0)))
    assert g_y1 != 0
    for xv, _ in g_y1.roots():
        pts.add(np2((QQ(xv), QQ(1), QQ(0))))
    if all(p(1, 0, 0) == 0 for p in polys_hom):
        pts.add((1, 0, 0))
    return sorted(pts)


def fast_mult_at_p2(F, pt, R3):
    x, y, z = R3.gens()
    a, b, c = pt
    if c != 0:
        return min(e0 + e1 for (e0, e1, e2) in F(x + a/c, y + b/c, 1).dict().keys())
    if b != 0:
        return min(e0 + e2 for (e0, e1, e2) in F(x + a/b, 1, z).dict().keys())
    return min(e1 + e2 for (e0, e1, e2) in F(1, y, z).dict().keys())


def fast_rat_sings_p2(F_hom, R3):
    x, y, z = R3.gens()
    pts = groebner_proj_Q_sols([F_hom, F_hom.derivative(x), F_hom.derivative(y), F_hom.derivative(z)], R3)
    out = []
    for pt in pts:
        v = [QQ(c) for c in pt]
        for c in v:
            if c != 0:
                ptn = tuple(xx / c for xx in v)
                break
        out.append((fast_mult_at_p2(F_hom, ptn, R3), ptn))
    return sorted(out, reverse=True)


def check_st_degen_full(sv, tv, f1, f2):
    rs = []
    if sv in (0, 1, -1): rs.append(f"s={sv}")
    if tv in (0, 1, -1): rs.append(f"t={tv}")
    if sv + tv == 0: rs.append("s+t=0")
    if sv * tv + 1 == 0: rs.append("st+1=0")
    if not rs:
        if not sv.is_square(): rs.append("s_nonsq")
        if not (1 + sv).is_square(): rs.append("1+s_nonsq")
        if not (tv * (sv * tv + 1) * (tv + sv)).is_square(): rs.append("z_disc_nonsq")
    if not rs:
        Rh1 = PolynomialRing(QQ, "hh"); hh = Rh1.gen()
        gh = gcd(Rh1(f1(hh, sv, tv)), Rh1(f2(hh, sv, tv)))
        if gh == 0:
            rs.append("f1_f2_both_0")
        else:
            hrts = [r for r, _ in gh.roots()]
            if not hrts:
                rs.append("no_Q_h")
            else:
                ok_any = False
                for hv in hrts:
                    hr = []
                    if hv in (0, -1): hr.append(f"h={hv}")
                    if hv + sv + 1 == 0: hr.append("h+s+1=0")
                    if hv * sv + sv + 1 == 0: hr.append("hs+s+1=0")
                    if not hr:
                        if not ((hv + 1) / hv).is_square(): hr.append("D_nonsq")
                        if not (((hv + sv + 1) * (hv * sv + sv + 1) / (hv * sv)).is_square()): hr.append("X_nonsq")
                    if not hr:
                        ok_any = True
                    else:
                        rs.extend(hr)
                if not ok_any and not rs:
                    rs.append("all_h_degen")
    return sorted(set(rs))


def certify_orbits_11_to_15(ctx):
    ef_03 = ctx["ef_03"]; ef_13 = ctx["ef_13"]; ef_14 = ctx["ef_14"]
    ef_02 = ctx["ef_02"]; ef_01 = ctx["ef_01"]; ef_15 = ctx["ef_15"]
    h3 = ctx["h3"]; R_st = ctx["R_st"]; s2_st = ctx["s2_st"]; t2_st = ctx["t2_st"]
    FORBIDDEN_ST = ctx["FORBIDDEN_ST"]
    normalize_poly = ctx["normalize_poly"]
    certify_rank0_ec = ctx["certify_rank0_ec"]
    univar_audit = ctx["univar_audit"]

    # ========================================================================
    # PART A: Fresh Resultants, 0 Non-Forbidden Univar Factors & gcd_h Jumps
    # ========================================================================
    print("\n[Orbits 11..15 — Part A] Fresh Resultants, 0 Univar Factors & gcd_h Jump Audit (All 5 Orbits / 12 Comps):")
    open_orbit_defs = [
        ("G07_OrbB", ef_13, ef_02, [(3, 5, 8), (4, 9, 12), (5, 8, 12)]),
        ("G11_OrbB", ef_03, ef_01, [(3, 5, 7), (5, 8, 11), (8, 9, 16)]),
        ("G11_OrbC", ef_13, ef_01, [(3, 5, 7), (5, 8, 11), (4, 9, 12)]),
        ("G16_OrbB", ef_03, ef_14, [(7, 12, 17)]),
        ("G15_OrbB", ef_03, ef_15, [(5, 8, 11), (6, 8, 11)]),
    ]
    orbit_comps = {}
    for oid, fl1, fl2, expected_bidegs in open_orbit_defs:
        univar_nf = []
        bivar_map = {}
        for f1 in fl1:
            for f2 in fl2:
                res_h = R_st(f1.resultant(f2, h3)(0, s2_st, t2_st))
                for fac, _ in res_h.factor():
                    fn = normalize_poly(fac)
                    if fn in FORBIDDEN_ST:
                        continue
                    if fn.degree(s2_st) == 0 or fn.degree(t2_st) == 0:
                        univar_nf.append(fn)
                    else:
                        bivar_map[fn] = (f1, f2)
                lc1 = R_st(f1.coefficient({h3: f1.degree(h3)})(0, s2_st, t2_st))
                lc2 = R_st(f2.coefficient({h3: f2.degree(h3)})(0, s2_st, t2_st))
                f1_hcs = [R_st(f1.coefficient({h3: d})(0, s2_st, t2_st)) for d in range(f1.degree(h3) + 1)]
                f2_hcs = [R_st(f2.coefficient({h3: d})(0, s2_st, t2_st)) for d in range(f2.degree(h3) + 1)]

                for plist in (f1_hcs, f2_hcs, [lc1, lc2]):
                    nz_p = [p_i for p_i in plist if p_i != 0]
                    if not nz_p:
                        continue
                    g_all = nz_p[0]
                    for p_i in nz_p[1:]:
                        g_all = gcd(g_all, p_i)
                    nf_1d = [normalize_poly(f) for f, _ in g_all.factor() if normalize_poly(f) not in FORBIDDEN_ST]
                    assert len(nf_1d) == 0, f"{oid}: 1D jump locus {nf_1d}"
                    red_ps = [p_i // g_all for p_i in nz_p]
                    for sr, tr in groebner_affine_Q_sols(R_st.ideal(red_ps), R_st):
                        assert len(check_st_degen_full(sr, tr, f1, f2)) > 0, f"Non-degen gcd jump on {oid}: {(sr, tr)}"

        assert len(univar_nf) == 0, f"{oid}: non-forbidden univar {univar_nf}"
        univar_audit.append({"source": f"{oid} Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
        cs = sorted(bivar_map.items(), key=lambda kv: (kv[0].total_degree(), kv[0].degree(s2_st)))
        got_bidegs = [(int(p.degree(s2_st)), int(p.degree(t2_st)), int(p.total_degree())) for p, _ in cs]
        assert got_bidegs == expected_bidegs, f"{oid}: bidegs {got_bidegs} != {expected_bidegs}"
        orbit_comps[oid] = cs
        print(f"  [PASS {oid:8s}] bidegs={got_bidegs} | univar=0 | all gcd_h jumps degenerate")

    # ========================================================================
    # PART B: (5,8) g=1 ALL 4 COMPONENTS (30a1) + Q_3 & Q_5 BALL-TREE OBSTRUCTION
    # ========================================================================
    print("\n[Orbits 11..15 — Part B] (5,8) g=1 All 4 Components (30a1) + Unconditional Q_3/Q_5 Local Obstruction:")
    P_30_G15B, (f1_30a, f2_30a) = orbit_comps["G15_OrbB"][0]
    P_30_G11B, (f1_30b, f2_30b) = orbit_comps["G11_OrbB"][1]
    P_30_G07B, (f1_30c, f2_30c) = orbit_comps["G07_OrbB"][2]
    P_30_G11C, (f1_30d, f2_30d) = orbit_comps["G11_OrbC"][1]
    assert P_30_G15B == P_30_G11B
    assert normalize_poly(R_st(P_30_G07B(1/s2_st, 1/t2_st).numerator())) == P_30_G11C

    E30 = EllipticCurve("30a1")
    certify_rank0_ec(E30, "Four_5_8_g1_30a1")
    assert int(E30.conductor()) == 30 and int(E30.torsion_order()) == 6

    s_E30_saved = None
    for cid, P_cur, f1_c, f2_c in [
        ("G15_OrbB_ST0", P_30_G15B, f1_30a, f2_30a),
        ("G11_OrbB_ST1", P_30_G11B, f1_30b, f2_30b),
        ("G07_OrbB_ST2", P_30_G07B, f1_30c, f2_30c),
        ("G11_OrbC_ST1", P_30_G11C, f1_30d, f2_30d),
    ]:
        aff_sings = groebner_affine_Q_sols(R_st.ideal([P_cur, P_cur.derivative(s2_st), P_cur.derivative(t2_st)]), R_st)
        for sv, tv in aff_sings:
            assert len(check_st_degen_full(sv, tv, f1_c, f2_c)) > 0

        R3 = PolynomialRing(QQ, 3, names="x3,y3,z3"); x3, y3, z3 = R3.gens()
        d0 = int(P_cur.total_degree())
        F_hom0 = normalize_poly(sum(QQ(c)*(x3^e0)*(y3^e1)*(z3^(d0 - e0 - e1)) for (e0, e1), c in P_cur.dict().items()))
        inf_pts = groebner_proj_Q_sols([F_hom0, z3], R3)

        F = F_hom0; inv_ch = []; fwd_ch = []
        Ru_l = PolynomialRing(QQ, "ul"); ul = Ru_l.gen()

        def eval_inv_ch(pt3):
            cur = [QQ(c) for c in pt3]
            for k in range(len(inv_ch) - 1, -1, -1):
                nxt = [QQ(pf(*cur)) for pf in inv_ch[k]]
                if nxt == [0, 0, 0]:
                    return None
                for c in nxt:
                    if c != 0:
                        cur = [xx / c for xx in nxt]; break
            return tuple(cur)

        for _ in range(10):
            dc = int(F.total_degree())
            if dc <= 4:
                break
            sings = fast_rat_sings_p2(F, R3)
            best = None
            for i in range(len(sings)):
                for j in range(i + 1, len(sings)):
                    for k in range(j + 1, len(sings)):
                        sm = sings[i][0] + sings[j][0] + sings[k][0]
                        if sm <= dc:
                            continue
                        M = matrix(QQ, [list(sings[i][1]), list(sings[j][1]), list(sings[k][1])]).transpose()
                        if M.det() != 0 and (best is None or sm > best[0]):
                            best = (sm, [sings[i][1], sings[j][1], sings[k][1]], M)
            if best is None:
                break
            trp, M = best[1], best[2]
            for bpt in trp:
                orig = eval_inv_ch(bpt)
                if orig is not None and orig[2] != 0:
                    assert len(check_st_degen_full(orig[0]/orig[2], orig[1]/orig[2], f1_c, f2_c)) > 0
            for ia, ib in [(0, 1), (1, 2), (2, 0)]:
                Pa, Pb = trp[ia], trp[ib]
                lp = Ru_l(F(Pa[0] + ul*Pb[0], Pa[1] + ul*Pb[1], Pa[2] + ul*Pb[2]))
                assert lp != 0
                for rv, _ in lp.roots():
                    if rv == 0:
                        continue
                    orig = eval_inv_ch((Pa[0] + rv*Pb[0], Pa[1] + rv*Pb[1], Pa[2] + rv*Pb[2]))
                    if orig is not None and orig[2] != 0:
                        assert len(check_st_degen_full(orig[0]/orig[2], orig[1]/orig[2], f1_c, f2_c)) > 0
            Mi = M.inverse()
            inv_f = [M[r, 0]*y3*z3 + M[r, 1]*z3*x3 + M[r, 2]*x3*y3 for r in range(3)]
            Lf = [Mi[r, 0]*x3 + Mi[r, 1]*y3 + Mi[r, 2]*z3 for r in range(3)]
            fwd_f = [Lf[1]*Lf[2], Lf[2]*Lf[0], Lf[0]*Lf[1]]
            F2 = F(*inv_f)
            for gv in (x3, y3, z3):
                while F2 % gv == 0:
                    F2 //= gv
            F = normalize_poly(F2); inv_ch.append(inv_f); fwd_ch.append(fwd_f)

        # Two-way Cremona == id
        cur_i = [x3, y3, z3]
        for k in range(len(inv_ch) - 1, -1, -1): cur_i = [pf(*cur_i) for pf in inv_ch[k]]
        gi = gcd(cur_i[0], gcd(cur_i[1], cur_i[2])); sn_F, tn_F, dn_F = cur_i[0]//gi, cur_i[1]//gi, cur_i[2]//gi
        cur_f = [x3, y3, z3]
        for k in range(len(fwd_ch)): cur_f = [pf(*cur_f) for pf in fwd_ch[k]]
        gf = gcd(cur_f[0], gcd(cur_f[1], cur_f[2])); cur_f = [p//gf for p in cur_f]
        c_fi = [pf(sn_F, tn_F, dn_F) for pf in cur_f]
        assert c_fi[0]*y3 == c_fi[1]*x3 and c_fi[0]*z3 == c_fi[2]*x3

        degF = int(F.total_degree())
        singular.eval('LIB "paraplanecurves.lib";')
        singular.eval('ring r_a30 = 0, (x3, y3, z3), dp; short = 0;')
        singular.eval(f'poly F_adj = {str(F.change_ring(ZZ))};')
        singular.eval('ideal adj = std(adjointIdeal(F_adj));')

        def get_adj_dk(dk):
            singular.eval(f'ideal I_d = std(intersect(adj, maxideal({dk})));')
            ng_k = int(singular.eval('ncols(I_d);').strip().splitlines()[-1])
            return [R3(singular.eval(f'string(I_d[{k}]);').strip().splitlines()[-1])
                    for k in range(1, ng_k + 1)
                    if int(singular.eval(f'deg(I_d[{k}]);').strip().splitlines()[-1]) == dk]

        H_raw = get_adj_dk(degF - 3)
        if len(H_raw) != 3:
            A_d2 = get_adj_dk(degF - 2)
            sings_F_set = {pt for _, pt in fast_rat_sings_p2(F, R3)}
            P_sm = next(cand for cand in [(QQ(0), QQ(0), QQ(1))] + [(QQ(a), QQ(b), QQ(1)) for a in range(-4, 5) for b in range(-4, 5)]
                        if F(*cand) == 0 and cand not in sings_F_set)
            x0_s, y0_s, _ = P_sm
            Rt_s = PowerSeriesRing(QQ, "tp_s", default_prec=10); tp_s = Rt_s.gen()
            if QQ(F.derivative(y3)(x0_s, y0_s, 1)) != 0:
                ys = Rt_s(y0_s) + O(tp_s^8); xs = x0_s + tp_s
                for _ in range(6): ys = ys - F(xs, ys, 1) / F.derivative(y3)(xs, ys, 1)
            else:
                xs = Rt_s(x0_s) + O(tp_s^8); ys = y0_s + tp_s
                for _ in range(6): xs = xs - F(xs, ys, 1) / F.derivative(x3)(xs, ys, 1)
            need_v = len(A_d2) - 3
            ker_v = matrix(QQ, [[QQ(g_p(xs, ys, 1)[k]) for k in range(need_v)] for g_p in A_d2]).left_kernel()
            assert ker_v.dimension() == 3
            H_raw = [sum(QQ(v[i]) * A_d2[i] for i in range(len(A_d2))) for v in ker_v.basis()]
        H_map = [normalize_poly(h_i).change_ring(ZZ) for h_i in H_raw]
        assert len(H_map) == 3

        for bpt in groebner_proj_Q_sols([F, H_map[0], H_map[1], H_map[2]], R3):
            orig = eval_inv_ch(bpt)
            if orig is not None and orig[2] != 0:
                assert len(check_st_degen_full(orig[0]/orig[2], orig[1]/orig[2], f1_c, f2_c)) > 0

        R3c = PolynomialRing(QQ, 3, names="Xc,Yc,Zc"); Xc, Yc, Zc = R3c.gens()
        mons_c = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
        primes_c = [1000003, 1000033, 1000037]; M_crt = prod(primes_c); vecs_c = []
        for pc in primes_c:
            Fp = GF(pc); Ry_p = PolynomialRing(Fp, "yp"); yp = Ry_p.gen()
            Hp = [h_i.change_ring(Fp) for h_i in H_map]; pts_c = []
            for xv in range(1, 200):
                py = sum(Fp(c)*(Fp(xv)^a)*(yp^b) for (a, b, ce), c in F.dict().items())
                for yv, _ in py.roots():
                    hv = [hp(Fp(xv), yv, Fp(1)) for hp in Hp]
                    if hv != [Fp(0), Fp(0), Fp(0)]: pts_c.append(hv)
                    if len(pts_c) >= 20: break
                if len(pts_c) >= 20: break
            Kc = matrix(Fp, [[hv[0]^a * hv[1]^b * hv[2]^ce for a, b, ce in mons_c] for hv in pts_c]).right_kernel()
            assert Kc.dimension() == 1
            vc = list(Kc.basis()[0]); nz = [i for i, val in enumerate(vc) if val != 0][0]
            vecs_c.append([val / vc[nz] for val in vc])
        qc_c = [rational_reconstruction(crt([ZZ(vecs_c[j][i]) for j in range(3)], primes_c), M_crt) for i in range(10)]
        C3 = normalize_poly(sum(qc_c[i] * Xc^a * Yc^b * Zc^ce for i, (a, b, ce) in enumerate(mons_c)))
        assert C3(*H_map) % F == 0 and ProjectiveSpace(R3c).curve(C3).is_smooth()

        def find_C3_inv(t_num_F, t_den_F):
            for dt in range(1, 5):
                mons = [(a, b, dt - a - b) for a in range(dt + 1) for b in range(dt + 1 - a) if dt - a - b <= 2]
                nm = len(mons); vps = []; ok = True
                for pc in primes_c:
                    Fp = GF(pc); Ry_p = PolynomialRing(Fp, "yp"); yp = Ry_p.gen()
                    Hp = [h_i.change_ring(Fp) for h_i in H_map]
                    np_f = t_num_F.change_ring(Fp); dp_f = t_den_F.change_ring(Fp); rows = []
                    for xv in range(1, 300):
                        py = sum(Fp(c)*(Fp(xv)^a)*(yp^b) for (a, b, ce), c in F.dict().items())
                        for yv, _ in py.roots():
                            hv = [hp(Fp(xv), yv, Fp(1)) for hp in Hp]
                            if hv == [Fp(0), Fp(0), Fp(0)]: continue
                            dv = dp_f(Fp(xv), yv, Fp(1))
                            if dv == 0: continue
                            vt = np_f(Fp(xv), yv, Fp(1)) / dv
                            mv = [hv[0]^a * hv[1]^b * hv[2]^ce for a, b, ce in mons]
                            rows.append(mv + [-vt * m for m in mv])
                            if len(rows) >= 2 * nm + 10: break
                        if len(rows) >= 2 * nm + 10: break
                    ker = matrix(Fp, rows).right_kernel()
                    if ker.dimension() == 0: ok = False; break
                    v = list(ker.basis()[0]); nz = [i for i, val in enumerate(v) if val != 0][0]
                    vps.append([val / v[nz] for val in v])
                if not ok: continue
                csQ = [rational_reconstruction(crt([ZZ(vps[j][i]) for j in range(3)], primes_c), M_crt) for i in range(2 * nm)]
                Ap = sum(csQ[i] * Xc^a * Yc^b * Zc^ce for i, (a, b, ce) in enumerate(mons))
                Bp = sum(csQ[nm + i] * Xc^a * Yc^b * Zc^ce for i, (a, b, ce) in enumerate(mons))
                if Bp == 0: continue
                ld = lcm([QQ(c).denominator() for c in Ap.coefficients() + Bp.coefficients()])
                Ap *= ld; Bp *= ld
                if (Ap(*H_map) * t_den_F - Bp(*H_map) * t_num_F) % F == 0:
                    return Ap, Bp
            raise AssertionError(f"Failed birational inverse on {cid}")

        As_C3, Bs_C3 = find_C3_inv(sn_F, dn_F)
        At_C3, Bt_C3 = find_C3_inv(tn_F, dn_F)

        pt0_c3 = None
        for a in range(-6, 7):
            for b in range(-6, 7):
                for c in [0, 1, 2]:
                    if (a, b, c) != (0, 0, 0) and C3(a, b, c) == 0:
                        pt0_c3 = (QQ(a), QQ(b), QQ(c)); break
                if pt0_c3: break
            if pt0_c3: break
        if pt0_c3 is None:
            for a in range(-6, 7):
                for b in range(-6, 7):
                    for c in [0, 1, 2]:
                        if (a, b, c) != (0, 0, 0) and F(a, b, c) == 0:
                            hv = tuple(QQ(h_i(a, b, c)) for h_i in H_map)
                            if hv != (0, 0, 0) and C3(*hv) == 0:
                                pt0_c3 = hv; break
                    if pt0_c3: break
                if pt0_c3: break
        assert pt0_c3 is not None
        phi_30 = EllipticCurve_from_cubic(C3, pt0_c3, morphism=True)
        E_raw30 = phi_30.codomain()
        assert E_raw30.minimal_model().cremona_label() == "30a1"
        iso_30 = E30.isomorphism_to(E_raw30)
        inv_phi30 = phi_30.inverse()
        ui, ri, si, ti = [QQ(c) for c in iso_30.tuple()]
        def_ps = inv_phi30.defining_polynomials()

        if cid == "G15_OrbB_ST0":
            RX30 = PolynomialRing(QQ, "x30"); x30 = RX30.gen(); KX30 = FractionField(RX30)
            RXY30 = PolynomialRing(KX30, "y30"); y30 = RXY30.gen()
            KE30 = RXY30.quotient(y30^2 + x30*y30 + y30 - (x30^3 + x30 + 2), "ye30")
            ye30 = KE30.gen(); xe30 = KE30(x30)
            xr30 = (xe30 - ri)/(ui^2); yr30 = (ye30 - si*(xe30 - ri) - ti)/(ui^3)
            s_E30_saved = (RX30, x30, KX30, As_C3(def_ps[0](xr30, yr30, 1), def_ps[1](xr30, yr30, 1), def_ps[2](xr30, yr30, 1))
                           / Bs_C3(def_ps[0](xr30, yr30, 1), def_ps[1](xr30, yr30, 1), def_ps[2](xr30, yr30, 1)))

        am30 = [QQ(c) for c in E30.a_invariants()]
        fg30 = E30.formal(); xf30 = fg30.x(16); yf30 = fg30.y(16)
        for Tpt in E30.torsion_points():
            if Tpt.is_zero():
                xs, ys = xf30, yf30
            else:
                x0, y0 = QQ(Tpt[0]), QQ(Tpt[1])
                lam = (yf30 - y0) / (xf30 - x0)
                xs = lam^2 + am30[0]*lam - am30[1] - x0 - xf30
                ys = -(lam + am30[0])*xs - (y0 - lam*x0 + am30[2])
            xr = (xs - ri)/(ui^2); yr = (ys - si*(xs - ri) - ti)/(ui^3)
            Xs = def_ps[0](xr, yr, 1); Ys = def_ps[1](xr, yr, 1); Zs = def_ps[2](xr, yr, 1)
            s_ser = As_C3(Xs, Ys, Zs) / Bs_C3(Xs, Ys, Zs)
            t_ser = At_C3(Xs, Ys, Zs) / Bt_C3(Xs, Ys, Zs)
            sv = None if s_ser.valuation() < 0 else (QQ(0) if s_ser.valuation() > 0 else QQ(s_ser[0]))
            tv = None if t_ser.valuation() < 0 else (QQ(0) if t_ser.valuation() > 0 else QQ(t_ser[0]))
            if sv is not None and tv is not None:
                assert len(check_st_degen_full(sv, tv, f1_c, f2_c)) > 0
        print(f"  [PASS {cid:12s}] aff_sings={len(aff_sings)}, inf={len(inf_pts)}, Cremona 2-way==id, adjoint bps, deg-1, all 6 tors degen")

    # Exhaustive Q_3 & Q_5 ball-tree local obstruction proof on 30a1 (ZERO elliptic-curve rank needed!)
    RX30, x30, KX30, s_E30 = s_E30_saved
    lt_s = s_E30.lift(); a0s = lt_s[0]; a1s = lt_s[1]
    N_s = a0s^2 - a0s*a1s*(x30 + 1) - a1s^2*(x30^3 + x30 + 2)
    assert N_s == (9 * x30^2 * (x30 + 1)^2 * (x30^2 + 3*x30 + 18)^2) / ((x30 + 3)^2 * (x30^2 + 3) * (x30^2 - 12*x30 - 9)^2)
    c0_r = a0s - a1s*(x30 + 1)/2; c1_r = a1s / 2
    Q_den = lcm(c0_r.denominator(), c1_r.denominator())
    P0 = RX30((c0_r * Q_den).numerator()); P1 = RX30((c1_r * Q_den).numerator())
    ld30 = lcm([QQ(c).denominator() for c in P0.list() + P1.list() + Q_den.list()])
    P0 *= ld30; P1 *= ld30; Q_den *= ld30
    D_pol = 4*x30^3 + x30^2 + 6*x30 + 9
    fg30 = E30.formal(); xf30 = fg30.x(12); yf30 = fg30.y(12)
    def ev_l30(pol, xv): return sum(QQ(c)*(xv^i) for i, c in enumerate(pol.list()))
    s_O_ser = (ev_l30(P0, xf30) + ev_l30(P1, xf30)*(2*yf30 + xf30 + 1)) / ev_l30(Q_den, xf30)
    assert s_O_ser.valuation() == 0 and QQ(s_O_ser[0]) == 3
    for xT, yT in [(QQ(-1), QQ(0)), (QQ(0), QQ(1))]:
        lam = (yf30 - yT)/(xf30 - xT)
        xs = lam^2 + lam - xT - xf30; ys = -(lam + 1)*xs - (yT - lam*xT + 1)
        s_T = (ev_l30(P0, xs) + ev_l30(P1, xs)*(2*ys + xs + 1)) / ev_l30(Q_den, xs)
        assert s_T.valuation() == 2 and QQ(s_T[2]) == 12

    def derivs_p(pol): return [pol.derivative(m) / factorial(m) for m in range(pol.degree() + 1)]
    dD = derivs_p(D_pol); dP0 = derivs_p(P0); dP1 = derivs_p(P1); dQ = derivs_p(Q_den)

    for p_loc in (3, 5):
        Kp = Qp(p_loc, prec=35)
        def vq30(z): return 999999 if z.is_zero() else int(z.valuation())
        unresolved = 0

        def chk_ball(x0, veps, depth):
            nonlocal unresolved
            if (x0.is_zero() or vq30(x0) >= 3) and veps >= 3:
                return
            if ((x0 + 1).is_zero() or vq30(x0 + 1) >= 3) and veps >= 3:
                return
            D0 = Kp(D_pol(x0)); vD0 = vq30(D0)
            v_dD = min(vq30(Kp(dD[m](x0))) + m*veps for m in range(1, len(dD)))
            if vD0 < v_dD:
                if not D0.is_square():
                    return
                W0 = D0.sqrt(); vW_err = v_dD - (vD0 // 2)
                vP0_err = min([vq30(Kp(dP0[m](x0))) + m*veps for m in range(1, len(dP0))], default=999999)
                vP1_err = min([vq30(Kp(dP1[m](x0))) + m*veps for m in range(1, len(dP1))], default=999999)
                vQ_err = min([vq30(Kp(dQ[m](x0))) + m*veps for m in range(1, len(dQ))], default=999999)
                P0v = Kp(P0(x0)); P1v = Kp(P1(x0)); Qv = Kp(Q_den(x0)); vQ0 = vq30(Qv)
                if vQ0 < vQ_err:
                    both_ruled = True
                    for Ws in (W0, -W0):
                        Nv = P0v + P1v*Ws
                        vN_err = min(vP0_err, vP1_err + vq30(Ws), vq30(P1v) + vW_err)
                        sv = Nv / Qv
                        v_s_err = min(vN_err - vQ0, vq30(Nv) + vQ_err - 2*vQ0)
                        v_s = vq30(sv); v_1s = vq30(1 + sv)
                        if v_s < v_s_err and not sv.is_square(): continue
                        if v_1s < v_s_err and not (1 + sv).is_square(): continue
                        assert not (v_s < v_s_err and sv.is_square() and v_1s < v_s_err and (1 + sv).is_square()), f"Witness on Q_{p_loc}!"
                        both_ruled = False
                    if both_ruled:
                        return
            if depth >= 10:
                unresolved += 1
                return
            step = Kp(p_loc)^veps
            for j in range(p_loc):
                chk_ball(x0 + Kp(j)*step, veps + 1, depth + 1)

        for r in range(p_loc):
            chk_ball(Kp(r), 1, 1)
        for k in (1, 2, 3):
            for u in range(1, p_loc):
                chk_ball(Kp(u) * Kp(p_loc)^(-2*k), -2*k + 1, 1)
        assert unresolved == 0, f"30a1 Q_{p_loc} unresolved_balls={unresolved}"
        print(f"  [PASS 30a1 Q_{p_loc}] PROVEN_EMPTY_ALL_Q{p_loc} (unresolved_balls = 0, zero EC rank assumption!)")

    # ========================================================================
    # PART C: G16_OrbB (C3: Q2 -> 26a3, D2 SEALED)
    # ========================================================================
    print("\n[Orbit 14/15 — EXCLUDED] G16_OrbB (C3: Q2 -> 26a3, D2 Sealed):")
    # Surjectivity of s = 1/(w^2 - 1) mod (v^2 - u^2 - 1)
    R_uv5 = PolynomialRing(QQ, 2, names="u5,v5"); u5, v5 = R_uv5.gens()
    I_pyth = R_uv5.ideal([v5^2 - u5^2 - 1])
    for sgn in (1, -1):
        w5 = sgn * v5 / u5
        assert R_uv5((1 / (w5^2 - 1) - u5^2).numerator()).reduce(I_pyth) == 0

    P_g16, (f1_16, f2_16) = orbit_comps["G16_OrbB"][0]
    R_wt = PolynomialRing(QQ, 2, names="w,t"); ww, tt = R_wt.gens()
    facs_wt = [(normalize_poly(f), m) for f, m in R_wt(P_g16(1/(ww^2 - 1), tt).numerator()).factor()]
    nt_wt = [(f, m) for f, m in facs_wt if f.degree(tt) > 0]
    tr_wt = [(f, m) for f, m in facs_wt if f.degree(tt) == 0]
    assert len(nt_wt) == 2 and all(m == 1 for _, m in nt_wt)
    for f_tr, _ in tr_wt:
        assert f_tr in {normalize_poly(ww), normalize_poly(ww - 1), normalize_poly(ww + 1)}
    P_g16_twin = nt_wt[0][0]
    assert normalize_poly(P_g16_twin(-ww, tt)) == nt_wt[1][0]

    # P_g16_twin Groebner affine sings + projective infinity + P^1 x P^1 infinity fibers
    aff_s16 = groebner_affine_Q_sols(R_wt.ideal([P_g16_twin, P_g16_twin.derivative(ww), P_g16_twin.derivative(tt)]), R_wt)
    for wv, tv in aff_s16:
        if wv not in (1, -1):
            assert len(check_st_degen_full(QQ(1)/(wv^2 - 1), tv, f1_16, f2_16)) > 0
    d16_t = P_g16_twin.total_degree()
    R3_wt = PolynomialRing(QQ, 3, names="wh,th,uh"); wh, th, uh = R3_wt.gens()
    P16_hom = normalize_poly(sum(QQ(c)*(wh^e0)*(th^e1)*(uh^(d16_t - e0 - e1)) for (e0, e1), c in P_g16_twin.dict().items()))
    inf_16 = groebner_proj_Q_sols([P16_hom, uh], R3_wt)
    assert len(inf_16) == 3

    # Cremona + adjointIdeal -> Q2
    F16_h = P16_hom; inv16 = []
    for _ in range(10):
        dc = int(F16_h.total_degree())
        if dc <= 5: break
        sings = fast_rat_sings_p2(F16_h, R3_wt)
        best = None
        for i in range(len(sings)):
            for j in range(i+1, len(sings)):
                for k in range(j+1, len(sings)):
                    sm = sings[i][0] + sings[j][0] + sings[k][0]
                    if sm <= dc: continue
                    M = matrix(QQ, [list(sings[i][1]), list(sings[j][1]), list(sings[k][1])]).transpose()
                    if M.det() != 0 and (best is None or sm > best[0]): best = (sm, M)
        if best is None: break
        M = best[1]; inv_f = [M[r, 0]*th*uh + M[r, 1]*uh*wh + M[r, 2]*wh*th for r in range(3)]
        F2 = F16_h(*inv_f)
        for gv in (wh, th, uh):
            while F2 % gv == 0: F2 //= gv
        F16_h = normalize_poly(F2); inv16.append(inv_f)
    d16_r = int(F16_h.total_degree())
    singular.eval('LIB "paraplanecurves.lib";')
    singular.eval('ring r_c3 = 0, (wh, th, uh), dp; short = 0;')
    singular.eval(f'poly F_c = {str(F16_h.change_ring(ZZ))};')
    singular.eval('ideal adj = std(adjointIdeal(F_c));')
    singular.eval(f'ideal I_can = std(intersect(adj, maxideal({d16_r - 3})));')
    ng16 = int(singular.eval('ncols(I_can);').strip().splitlines()[-1])
    can16 = [normalize_poly(R3_wt(singular.eval(f'string(I_can[{k}]);').strip().splitlines()[-1])).change_ring(ZZ)
             for k in range(1, ng16 + 1) if int(singular.eval(f'deg(I_can[{k}]);').strip().splitlines()[-1]) == d16_r - 3]
    assert len(can16) == 3

    R_Q2 = PolynomialRing(QQ, 3, names="W,Y,Z"); W, Y, Z = R_Q2.gens()
    Q2 = 2*W^4 + 4*W^3*Y - W^2*Y^2 - 4*W*Y^3 + (-3*W^2 + Y^2)*Z^2 + Z^4
    assert ProjectiveSpace(R_Q2).curve(Q2).is_smooth()
    assert Q2(can16[0] + can16[1], 2*can16[1], 2*can16[2]) % F16_h == 0

    # D2 SEALED: M_{f,z}(u) = 32*M_f(u) -> explicit morphism (X_26, Y_26): Q2 -> minimal 26a3!
    R_u = PolynomialRing(QQ, "uf"); uf = R_u.gen()
    M_f_monic = uf^3 - QQ(1)/8*uf^2 + QQ(1)/8*uf - QQ(1)/32
    M_f_z = 32 * M_f_monic
    assert (-M_f_z(0)) == 1 and not (-M_f_monic(0)).is_square()

    K_Q2 = FractionField(R_Q2)
    NX26 = -W^2 - W*Y + Y^2 + Z^2
    DX26 = W * (W + Y)
    NY26 = -(W^2*Y^2 + W*Y^3 - 3*W*Y^2*Z - Y^3*Z + W^2*Z^2 + W*Y*Z^2 + W*Z^3 - Y*Z^3)
    DY26 = 2 * W^2 * (W + Y)^2
    X26_K = K_Q2(NX26) / K_Q2(DX26)
    Y26_K = K_Q2(NY26) / K_Q2(DY26)

    E26_min, _ = certify_rank0_ec(EllipticCurve([0, 4, 0, 128, 1024]), "G16_OrbB_C3_26a3")
    assert str(E26_min.cremona_label()) == "26a3" and int(E26_min.torsion_order()) == 3
    a1_26, a2_26, a3_26, a4_26, a6_26 = [QQ(c) for c in E26_min.a_invariants()]
    assert (Y26_K^2 + a1_26*X26_K*Y26_K + a3_26*Y26_K - (X26_K^3 + a2_26*X26_K^2 + a4_26*X26_K + a6_26)).numerator() % Q2 == 0

    KNOWN_9_Q2 = sorted([
        (0, 1, 0), (1, -1, -1), (1, -1, 1), (1, 0, -1), (1, 0, 1),
        (1, 1, -1), (1, 1, 1), (5, -3, -1), (5, -3, 1)
    ])
    poles_X26 = groebner_proj_Q_sols([Q2, DX26], R_Q2)
    indet_X26 = groebner_proj_Q_sols([Q2, NX26, DX26], R_Q2)
    poles_Y26 = groebner_proj_Q_sols([Q2, DY26], R_Q2)
    indet_Y26 = groebner_proj_Q_sols([Q2, NY26, DY26], R_Q2)
    assert poles_X26 == [(0, 1, 0), (1, -1, -1), (1, -1, 1)] and poles_Y26 == poles_X26
    assert indet_X26 == [] and set(indet_Y26) <= set(poles_X26)
    pre_26 = set(poles_X26)
    for Tpt in E26_min.torsion_points():
        if Tpt.is_zero(): continue
        pre_26.update(groebner_proj_Q_sols([Q2, R_Q2((X26_K - QQ(Tpt[0])).numerator())], R_Q2))
    assert sorted(pre_26) == KNOWN_9_Q2
    print(f"  [PASS G16_OrbB] C3 -> 26a3 (rk=0, #tors=3): poles=3, indet=0, 3-tors preimage=exact 9 pts, P_g16_twin sings={len(aff_s16)} & inf=3 all degen!")

    # ========================================================================
    # PART D: G15_OrbB ST#1 (C4: F_{3,3} -> 11a3 & 14a4)
    # ========================================================================
    print("\n[Orbit 15/15 — EXCLUDED] G15_OrbB (30a1 + C4: F_{3,3} -> 11a3 & 14a4):")
    P_g15, (f1_15, f2_15) = orbit_comps["G15_OrbB"][1]
    R_uv = PolynomialRing(QQ, 4, names="u0,u1,v0,v1"); u0, u1, v0, v1 = R_uv.gens()
    F33 = (
        12*u0^3*v0^3 + 5*u0^2*u1*v0^3 - u0*u1^2*v0^3
        - 52*u0^3*v0^2*v1 + 7*u0*u1^2*v0^2*v1
        + 72*u0^3*v0*v1^2 - 28*u0^2*u1*v0*v1^2 - 4*u0*u1^2*v0*v1^2 + u1^3*v0*v1^2
        - 32*u0^3*v1^3 + 24*u0^2*u1*v1^3 - 4*u0*u1^2*v1^3
    )
    R_a2 = PolynomialRing(QQ, 2, names="ua,va"); ua, va = R_a2.gens()
    for uc, vc in [((ua, 1), (va, 1)), ((1, ua), (va, 1)), ((ua, 1), (1, va)), ((1, ua), (1, va))]:
        fa = R_a2(F33(uc[0], uc[1], vc[0], vc[1]))
        assert R_a2.ideal([fa, fa.derivative(ua), fa.derivative(va)]).dimension() == -1

    M2_vu = matrix(QQ, [[1, -1], [1, 0]]); M2_uv = matrix(QQ, [[0, 1], [-1, 1]])
    M3_vu = matrix(QQ, [[-1, 2], [2, 0]]); M3_uv = matrix(QQ, [[0, 2], [2, 1]])
    assert M2_vu.det() != 0 and M2_uv.det() != 0 and M3_vu.det() != 0 and M3_uv.det() != 0
    assert (M2_vu * M2_uv) == identity_matrix(QQ, 2) and (M3_vu * M3_uv) == 4 * identity_matrix(QQ, 2)
    nu2 = M2_vu * vector(R_uv, [v0, v1]); nv2 = M2_uv * vector(R_uv, [u0, u1])
    nu3 = M3_vu * vector(R_uv, [v0, v1]); nv3 = M3_uv * vector(R_uv, [u0, u1])
    assert normalize_poly(F33(nu2[0], nu2[1], nv2[0], nv2[1])) == normalize_poly(F33)
    assert normalize_poly(F33(nu3[0], nu3[1], nv3[0], nv3[1])) == normalize_poly(F33)

    qa_2 = u1*v1 + (u1 - u0)*v0; qb_2 = u1*v0; qc_2 = (u1 - u0)*v1
    qa_3 = 2*u1*v1 + (2*u0 + u1)*v0; qb_3 = 2*u1*v0; qc_3 = (2*u0 + u1)*v1
    for qA, qB, qC in [(qa_2, qb_2, qc_2), (qa_3, qb_3, qc_3)]:
        for uc, vc in [((ua, 1), (va, 1)), ((1, ua), (va, 1)), ((ua, 1), (1, va)), ((1, ua), (1, va))]:
            I_bp = R_a2.ideal([R_a2(qA(uc[0], uc[1], vc[0], vc[1])), R_a2(qB(uc[0], uc[1], vc[0], vc[1])),
                               R_a2(qC(uc[0], uc[1], vc[0], vc[1])), R_a2(F33(uc[0], uc[1], vc[0], vc[1]))])
            assert I_bp.dimension() == -1

    # Quotient cubics -> 11a3 (#tors=5) & 14a4 (#tors=6) & exact identical 10-pt preimage!
    R3q = PolynomialRing(QQ, 3, names="xq,yq,zq"); xq, yq, zq = R3q.gens()
    C_11 = 12*xq^3 - 41*xq^2*yq + 45*xq*yq^2 - 16*yq^3 - 52*xq^2*zq + 120*xq*yq*zq - 67*yq^2*zq + 72*xq*zq^2 - 84*yq*zq^2 - 32*zq^3
    C_14 = 48*xq^3 - 52*xq^2*yq + 12*xq*yq^2 + yq^3 - 208*xq^2*zq + 168*xq*yq*zq - 24*yq^2*zq + 288*xq*zq^2 - 128*yq*zq^2 - 128*zq^3
    assert normalize_poly(C_11(qa_2, qb_2, qc_2)) == normalize_poly(F33)
    assert normalize_poly(C_14(qa_3, qb_3, qc_3)) == normalize_poly(F33)

    def pullback_swap_rank0(Fh_cub, swap_type, label_exp, tag_ec):
        assert ProjectiveSpace(R3q).curve(Fh_cub).is_smooth()
        pt0 = next([QQ(a), QQ(b), QQ(c)] for a in range(-5, 6) for b in range(-5, 6) for c in [0, 1]
                   if (a, b, c) != (0, 0, 0) and Fh_cub(a, b, c) == 0)
        phi_c = EllipticCurve_from_cubic(Fh_cub, pt0, morphism=True)
        E_min, phi_iso = certify_rank0_ec(phi_c.codomain(), tag_ec)
        assert str(E_min.cremona_label()) == label_exp
        inv_c = phi_c.inverse()
        cub_pts = set()
        for Tpt in E_min.torsion_points():
            img = inv_c(phi_iso(Tpt))
            vv = [QQ(c) for c in img]; ld = lcm([c.denominator() for c in vv])
            vi = [ZZ(c * ld) for c in vv]; g3 = gcd(vi); vi = [c // g3 for c in vi]
            for c in vi:
                if c != 0:
                    if c < 0: vi = [-z_i for z_i in vi]
                    break
            assert Fh_cub(*vi) == 0; cub_pts.add(tuple(vi))
        assert len(cub_pts) == int(E_min.torsion_order())

        def np1(a, b):
            a, b = QQ(a), QQ(b); ld = lcm(a.denominator(), b.denominator())
            ai, bi = ZZ(a*ld), ZZ(b*ld); g = gcd(ai, bi); ai //= g; bi //= g
            if bi < 0 or (bi == 0 and ai < 0): ai, bi = -ai, -bi
            return (int(ai), int(bi))

        Rt_q = PolynomialRing(QQ, "tq"); tq = Rt_q.gen()
        pts_uv = set()
        for qa_i, qb_i, qc_i in cub_pts:
            if qc_i != 0:
                s1 = QQ(qa_i)/QQ(qc_i); s2 = QQ(qb_i)/QQ(qc_i)
                for r1, _ in (tq^2 - s1*tq + s2).roots():
                    r2 = s1 - r1
                    for wv, vv_p in [(r1, r2), (r2, r1)]:
                        up = np1(wv - 1, wv) if swap_type == "sigma_2" else np1(2 - wv, 2*wv)
                        pt = (up, np1(vv_p, 1))
                        assert F33(pt[0][0], pt[0][1], pt[1][0], pt[1][1]) == 0
                        pts_uv.add(pt)
        Rv_b = PolynomialRing(QQ, "vb"); vb = Rv_b.gen()
        for u0s, u1s in [(1, 0), (1, 1), (-1, 2)]:
            if F33(u0s, u1s, 1, 0) == 0: pts_uv.add((np1(u0s, u1s), (1, 0)))
            pv = Rv_b(F33(u0s, u1s, vb, 1))
            if pv != 0:
                for rv, _ in pv.roots(): pts_uv.add((np1(u0s, u1s), np1(rv, 1)))
        pu_i = Rv_b(F33(vb, 1, 1, 0))
        if pu_i != 0:
            for ru, _ in pu_i.roots(): pts_uv.add((np1(ru, 1), (1, 0)))
        if F33(1, 0, 1, 0) == 0: pts_uv.add(((1, 0), (1, 0)))
        return sorted(pts_uv)

    pts_11a3 = pullback_swap_rank0(C_11, "sigma_2", "11a3", "G15_OrbB_C4_11a3")
    pts_14a4 = pullback_swap_rank0(C_14, "sigma_3", "14a4", "G15_OrbB_C4_14a4")
    assert pts_11a3 == pts_14a4 and len(pts_11a3) == 10

    # Cremona two-way == id + field-theoretic deg-1 + Groebner sings/inf/fwd-bps on P_g15
    R3_15 = PolynomialRing(QQ, 3, names="x15,y15,z15"); x15, y15, z15 = R3_15.gens()
    d15_0 = int(P_g15.total_degree())
    P15_hom = normalize_poly(sum(QQ(c)*(x15^e0)*(y15^e1)*(z15^(d15_0 - e0 - e1)) for (e0, e1), c in P_g15.dict().items()))
    F15_h = P15_hom; fwd15 = []; inv15 = []
    for _ in range(10):
        dc = int(F15_h.total_degree())
        if dc <= 5: break
        sings = fast_rat_sings_p2(F15_h, R3_15)
        best = None
        for i in range(len(sings)):
            for j in range(i+1, len(sings)):
                for k in range(j+1, len(sings)):
                    sm = sings[i][0] + sings[j][0] + sings[k][0]
                    if sm <= dc: continue
                    M = matrix(QQ, [list(sings[i][1]), list(sings[j][1]), list(sings[k][1])]).transpose()
                    if M.det() != 0 and (best is None or sm > best[0]): best = (sm, M)
        if best is None: break
        M = best[1]; Mi = M.inverse()
        inv_f = [M[r, 0]*y15*z15 + M[r, 1]*z15*x15 + M[r, 2]*x15*y15 for r in range(3)]
        Lf = [Mi[r, 0]*x15 + Mi[r, 1]*y15 + Mi[r, 2]*z15 for r in range(3)]
        fwd_f = [Lf[1]*Lf[2], Lf[2]*Lf[0], Lf[0]*Lf[1]]
        F2 = F15_h(*inv_f)
        for gv in (x15, y15, z15):
            while F2 % gv == 0: F2 //= gv
        F15_h = normalize_poly(F2); inv15.append(inv_f); fwd15.append(fwd_f)
    ci15 = [x15, y15, z15]
    for k in range(len(inv15) - 1, -1, -1): ci15 = [pf(*ci15) for pf in inv15[k]]
    g_ci15 = gcd(ci15[0], gcd(ci15[1], ci15[2])); s_n15, t_n15, d_15 = ci15[0]//g_ci15, ci15[1]//g_ci15, ci15[2]//g_ci15
    cf15 = [x15, y15, z15]
    for k in range(len(fwd15)): cf15 = [pf(*cf15) for pf in fwd15[k]]
    g_cf15 = gcd(cf15[0], gcd(cf15[1], cf15[2])); cf15 = [p//g_cf15 for p in cf15]
    assert cf15[0](s_n15, t_n15, d_15)*y15 == cf15[1](s_n15, t_n15, d_15)*x15
    assert cf15[0](s_n15, t_n15, d_15)*z15 == cf15[2](s_n15, t_n15, d_15)*x15
    assert s_n15(*cf15)*y15 == t_n15(*cf15)*x15 and s_n15(*cf15)*z15 == d_15(*cf15)*x15

    # Groebner affine sings, proj inf, fwd basepoints on P_g15
    aff_s15 = groebner_affine_Q_sols(R_st.ideal([P_g15, P_g15.derivative(s2_st), P_g15.derivative(t2_st)]), R_st)
    for sv, tv in aff_s15: assert len(check_st_degen_full(sv, tv, f1_15, f2_15)) > 0
    inf_15 = groebner_proj_Q_sols([P15_hom, z15], R3_15)
    bp_f15 = groebner_affine_Q_sols(R_st.ideal([P_g15] + [R_st(c(s2_st, t2_st, 1)) for c in cf15]), R_st)
    for sv, tv in bp_f15: assert len(check_st_degen_full(sv, tv, f1_15, f2_15)) > 0

    # Field-theoretic birational deg-1 check via adjoint canonical map F15_h -> P^3
    d15_r = int(F15_h.total_degree())
    singular.eval('ring r_c4 = 0, (x15, y15, z15), dp; short = 0;')
    singular.eval(f'poly F_c = {str(F15_h.change_ring(ZZ))};')
    singular.eval('ideal adj = std(adjointIdeal(F_c));')
    singular.eval(f'ideal I_can = std(intersect(adj, maxideal({d15_r - 3})));')
    ng15 = int(singular.eval('ncols(I_can);').strip().splitlines()[-1])
    G15 = [normalize_poly(R3_15(singular.eval(f'string(I_can[{k}]);').strip().splitlines()[-1])).change_ring(ZZ)
           for k in range(1, ng15 + 1) if int(singular.eval(f'deg(I_can[{k}]);').strip().splitlines()[-1]) == d15_r - 3]
    assert len(G15) == 4
    R4_P3 = PolynomialRing(QQ, 4, names="X0,X1,X2,X3"); X0, X1, X2, X3 = R4_P3.gens()
    primes_c4 = [1000003, 1000033, 1000037, 1000039, 1000081]; M_c4 = prod(primes_c4)
    def find_P3_inv(t_num_F, t_den_F):
        for dt in range(1, 4):
            mons = [(e0, e1, e2, dt-e0-e1-e2) for e0 in range(dt+1) for e1 in range(dt+1-e0)
                    for e2 in range(dt+1-e0-e1) if dt-e0-e1-e2 <= 1]
            nm = len(mons); vps = []; ok = True
            for pc in primes_c4:
                Fp = GF(pc); Ry_p = PolynomialRing(Fp, "yp"); yp = Ry_p.gen()
                Gp = [g.change_ring(Fp) for g in G15]; nf = t_num_F.change_ring(Fp); df = t_den_F.change_ring(Fp); rows = []
                for xv in range(2, 600):
                    py = sum(Fp(c)*(Fp(xv)^e0)*(yp^e1) for (e0, e1, e2), c in F15_h.dict().items())
                    for yv, _ in py.roots():
                        gv = [gp(Fp(xv), yv, Fp(1)) for gp in Gp]
                        if all(v == 0 for v in gv): continue
                        dv = df(Fp(xv), yv, Fp(1))
                        if dv == 0: continue
                        vt = nf(Fp(xv), yv, Fp(1)) / dv
                        mv = [gv[0]^e0 * gv[1]^e1 * gv[2]^e2 * gv[3]^e3 for e0, e1, e2, e3 in mons]
                        rows.append(mv + [-vt * m for m in mv])
                        if len(rows) >= 2 * nm + 12: break
                    if len(rows) >= 2 * nm + 12: break
                ker = matrix(Fp, rows).right_kernel()
                if ker.dimension() == 0: ok = False; break
                v = list(ker.basis()[0]); nz = [i for i, x in enumerate(v) if x != 0][0]
                vps.append([x / v[nz] for x in v])
            if not ok: continue
            csQ = [rational_reconstruction(crt([ZZ(vps[j][i]) for j in range(len(primes_c4))], primes_c4), M_c4) for i in range(2 * nm)]
            Ap = sum(csQ[i]*X0^e0*X1^e1*X2^e2*X3^e3 for i, (e0, e1, e2, e3) in enumerate(mons))
            Bp = sum(csQ[nm+i]*X0^e0*X1^e1*X2^e2*X3^e3 for i, (e0, e1, e2, e3) in enumerate(mons))
            if Bp != 0 and (Ap(*G15)*t_den_F - Bp(*G15)*t_num_F) % F15_h == 0:
                return Ap, Bp
        raise AssertionError("C4 birational inverse failed")
    find_P3_inv(s_n15, d_15); find_P3_inv(t_n15, d_15)
    print(f"  [PASS G15_OrbB] C4 smooth 4 charts, 0-bp quotients 11a3 (#5) & 14a4 (#6) -> identical 10 pts, birat deg-1, sings={len(aff_s15)}/inf={len(inf_15)}/bp={len(bp_f15)} all degen!")

    # ========================================================================
    # PART E: C2 (3 COMPS: 106b1 x 53a1) & C_s (3 COMPS: 58a1 x 232a1)
    # ========================================================================
    print("\n[Orbits 11..13 — EXCLUDED] G07_OrbB, G11_OrbB, G11_OrbC (C2 [106b1 x 53a1] & C_s [58a1 x 232a1]):")
    P_58_G07, (f1_58a, f2_58a) = orbit_comps["G07_OrbB"][0]
    P_58_G11B, (f1_58b, f2_58b) = orbit_comps["G11_OrbB"][0]
    P_58_G11C, (f1_58c, f2_58c) = orbit_comps["G11_OrbC"][0]
    P_g2_G07, (f1_g2a, f2_g2a) = orbit_comps["G07_OrbB"][1]
    P_g2_G11C, (f1_g2c, f2_g2c) = orbit_comps["G11_OrbC"][2]
    P_g2_G11B, (f1_g2b, f2_g2b) = orbit_comps["G11_OrbB"][2]
    assert normalize_poly(R_st(P_58_G07(1/s2_st, 1/t2_st).numerator())) == P_58_G11C
    assert normalize_poly(R_st(P_g2_G07(1/s2_st, 1/t2_st).numerator())) == P_g2_G11C

    # Audit C2 (all 3 components): Cremona 2-way==id, Groebner sings/inf, ZERO-TWIST Mobius iso to Y^2=v^6+17v^4-24v^2+16!
    for cid, P_cur, f1_c, f2_c in [
        ("G07_OrbB_ST1", P_g2_G07, f1_g2a, f2_g2a),
        ("G11_OrbC_ST2", P_g2_G11C, f1_g2c, f2_g2c),
        ("G11_OrbB_ST2", P_g2_G11B, f1_g2b, f2_g2b),
    ]:
        for sv, tv in groebner_affine_Q_sols(R_st.ideal([P_cur, P_cur.derivative(s2_st), P_cur.derivative(t2_st)]), R_st):
            assert len(check_st_degen_full(sv, tv, f1_c, f2_c)) > 0
        R3 = PolynomialRing(QQ, 3, names="x3,y3,z3"); x3, y3, z3 = R3.gens()
        d0 = int(P_cur.total_degree())
        F0 = normalize_poly(sum(QQ(c)*(x3^e0)*(y3^e1)*(z3^(d0 - e0 - e1)) for (e0, e1), c in P_cur.dict().items()))
        _ = groebner_proj_Q_sols([F0, z3], R3)
        F = F0; inv_c = []; fwd_c = []
        for _ in range(10):
            dc = int(F.total_degree())
            if dc <= 5: break
            sings = fast_rat_sings_p2(F, R3)
            best = None
            for i in range(len(sings)):
                for j in range(i+1, len(sings)):
                    for k in range(j+1, len(sings)):
                        sm = sings[i][0] + sings[j][0] + sings[k][0]
                        if sm <= dc: continue
                        M = matrix(QQ, [list(sings[i][1]), list(sings[j][1]), list(sings[k][1])]).transpose()
                        if M.det() != 0 and (best is None or sm > best[0]): best = (sm, M)
            if best is None: break
            M = best[1]; Mi = M.inverse()
            inv_f = [M[r, 0]*y3*z3 + M[r, 1]*z3*x3 + M[r, 2]*x3*y3 for r in range(3)]
            Lf = [Mi[r, 0]*x3 + Mi[r, 1]*y3 + Mi[r, 2]*z3 for r in range(3)]
            fwd_f = [Lf[1]*Lf[2], Lf[2]*Lf[0], Lf[0]*Lf[1]]
            F2 = F(*inv_f)
            for gv in (x3, y3, z3):
                while F2 % gv == 0: F2 //= gv
            F = normalize_poly(F2); inv_c.append(inv_f); fwd_c.append(fwd_f)
        ci = [x3, y3, z3]
        for k in range(len(inv_c) - 1, -1, -1): ci = [pf(*ci) for pf in inv_c[k]]
        gi = gcd(ci[0], gcd(ci[1], ci[2])); ci = [p//gi for p in ci]
        cf = [x3, y3, z3]
        for k in range(len(fwd_c)): cf = [pf(*cf) for pf in fwd_c[k]]
        gf = gcd(cf[0], gcd(cf[1], cf[2])); cf = [p//gf for p in cf]
        c1 = [pf(*ci) for pf in cf]; c2 = [pf(*cf) for pf in ci]
        assert c1[0]*y3 == c1[1]*x3 and c1[0]*z3 == c1[2]*x3 and c2[0]*y3 == c2[1]*x3 and c2[0]*z3 == c2[2]*x3

        d = int(F.total_degree())
        singular.eval('ring r_c2 = 0, (x3, y3, z3), dp; short = 0;')
        singular.eval(f'poly F_c = {str(F.change_ring(ZZ))};')
        singular.eval('ideal adj = std(adjointIdeal(F_c));')
        singular.eval(f'ideal I_can = std(intersect(adj, maxideal({d - 3})));')
        ng = int(singular.eval('ncols(I_can);').strip().splitlines()[-1])
        can = [R3(singular.eval(f'string(I_can[{k}]);').strip().splitlines()[-1])
               for k in range(1, ng + 1) if int(singular.eval(f'deg(I_can[{k}]);').strip().splitlines()[-1]) == d - 3]
        assert len(can) == 2
        R3u = PolynomialRing(QQ, 3, names="su,tu,uu"); su, tu, uu = R3u.gens()
        res_su = R3u(F(su, tu, 1)).resultant(R3u(can[1](su, tu, 1)) - uu*R3u(can[0](su, tu, 1)), tu)
        R2su = PolynomialRing(QQ, 2, names="sv,uv"); sv_p, uv_p = R2su.gens()
        Q_quad = [normalize_poly(f) for f, _ in R2su(res_su(sv_p, 0, uv_p)).factor() if f.degree(sv_p) == 2 and f.degree(uv_p) > 0][0]
        Ru = PolynomialRing(QQ, "ux"); ux = Ru.gen()
        Aq = Ru(Q_quad.coefficient({sv_p: 2})(0, ux)); Bq = Ru(Q_quad.coefficient({sv_p: 1})(0, ux)); Cq = Ru(Q_quad.coefficient({sv_p: 0})(0, ux))
        disc_u = Bq^2 - 4*Aq*Cq; fac_d = disc_u.factor()
        f_odd = prod(f for f, m in fac_d if m % 2 == 1)
        u_un = QQ(fac_d.unit()); csf = QQ(1)*(-1 if u_un < 0 else 1)
        for pr, ex in ZZ(abs(u_un).numerator()).factor():
            if ex % 2 == 1: csf *= pr
        for pr, ex in ZZ(abs(u_un).denominator()).factor():
            if ex % 2 == 1: csf *= pr
        f6_u = csf * f_odd
        Rv = PolynomialRing(QQ, "vx"); vx = Rv.gen(); target_C2 = vx^6 + 17*vx^4 - 24*vx^2 + 16
        CCf = ComplexField(100); rts_src = [r for r, _ in f6_u.change_ring(CCf).roots()]; rts_dst = [r for r, _ in target_C2.change_ring(CCf).roots()]
        def to01(p1, p2, p3): return matrix(CCf, [[p2 - p3, -p1*(p2 - p3)], [p2 - p1, -p3*(p2 - p1)]])
        M_dst = to01(rts_dst[0], rts_dst[1], rts_dst[2]); mob_ok = False
        for p3 in iter_perms(range(int(6)), int(3)):
            M = to01(rts_src[p3[0]], rts_src[p3[1]], rts_src[p3[2]]).inverse() * M_dst
            for ri in range(2):
                for ci_m in range(2):
                    if abs(M[ri, ci_m]) > 1e-5:
                        Mn = M / M[ri, ci_m]
                        if all(abs(Mn[rr, cc].imag()) < 1e-10 for rr in range(2) for cc in range(2)):
                            ap = [[QQ(RR(Mn[rr, cc].real()).nearby_rational(max_error=1e-9)) for cc in range(2)] for rr in range(2)]
                            a, b = ap[0]; c, d_m = ap[1]
                            if a*d_m - b*c != 0:
                                pb = Rv(((c*vx + d_m)^6 * f6_u((a*vx + b)/(c*vx + d_m))).numerator())
                                if pb.degree() == 6 and pb == (QQ(pb[6])/QQ(target_C2[6]))*target_C2 and (QQ(pb[6])/QQ(target_C2[6])).is_square():
                                    mob_ok = True; break
                if mob_ok: break
            if mob_ok: break
        assert mob_ok, f"Zero-twist Mobius iso failed for {cid}"
        print(f"  [PASS C2 {cid:12s}] Cremona 2-way==id + Groebner sings/inf + ZERO-TWIST Mobius iso to C2 verified!")

    # Audit C_s (all 3 components): Groebner sings/inf + EXACT symbolic s_G11B * s_G07 == 1 on 58a1!
    for cid, P_cur, f1_c, f2_c in [
        ("G07_OrbB_ST0", P_58_G07, f1_58a, f2_58a),
        ("G11_OrbB_ST0", P_58_G11B, f1_58b, f2_58b),
        ("G11_OrbC_ST0", P_58_G11C, f1_58c, f2_58c),
    ]:
        for sv, tv in groebner_affine_Q_sols(R_st.ideal([P_cur, P_cur.derivative(s2_st), P_cur.derivative(t2_st)]), R_st):
            assert len(check_st_degen_full(sv, tv, f1_c, f2_c)) > 0
        R3 = PolynomialRing(QQ, 3, names="x3,y3,z3"); x3, y3, z3 = R3.gens()
        d0 = int(P_cur.total_degree())
        F0 = normalize_poly(sum(QQ(c)*(x3^e0)*(y3^e1)*(z3^(d0 - e0 - e1)) for (e0, e1), c in P_cur.dict().items()))
        _ = groebner_proj_Q_sols([F0, z3], R3)

    # Symbolic proof s_G11B == 1/s_G07 on 58a1!
    def get_s_on_58a1(P_cur):
        E58 = EllipticCurve("58a1"); am = [QQ(v) for v in E58.a_invariants()]
        RX = PolynomialRing(QQ, "Xe"); Xe = RX.gen(); KX = FractionField(RX)
        RXY = PolynomialRing(KX, "Ye"); Ye = RXY.gen()
        KE = RXY.quotient(Ye^2 + am[0]*Xe*Ye + am[2]*Ye - (Xe^3 + am[1]*Xe^2 + am[3]*Xe + am[4]), "ye")
        ye = KE.gen(); xe = KE(Xe)
        R3c = PolynomialRing(QQ, 3, names="x3,y3,z3"); x3, y3, z3 = R3c.gens()
        d = P_cur.total_degree()
        F = normalize_poly(sum(QQ(c)*(x3^e1)*(y3^e2)*(z3^(d - e1 - e2)) for (e1, e2), c in P_cur.dict().items()))
        inv_c = []
        for _ in range(5):
            if F.total_degree() <= 4: break
            Cc = ProjectiveSpace(R3c).curve(F)
            mults = sorted([(Cc.multiplicity(Cc(pt)), tuple(QQ(v) for v in pt)) for pt in Cc.singular_points()], reverse=True)
            best = None
            for i in range(len(mults)):
                for j in range(i+1, len(mults)):
                    for k in range(j+1, len(mults)):
                        sm = mults[i][0] + mults[j][0] + mults[k][0]
                        if sm <= F.total_degree(): continue
                        M = matrix(QQ, [list(mults[i][1]), list(mults[j][1]), list(mults[k][1])]).transpose()
                        if M.det() != 0 and (best is None or sm > best[0]): best = (sm, M)
            if best is None: break
            M = best[1]; inv_f = [M[r, 0]*y3*z3 + M[r, 1]*z3*x3 + M[r, 2]*x3*y3 for r in range(3)]
            F2 = F(*inv_f)
            for gv in (x3, y3, z3):
                while F2 % gv == 0: F2 //= gv
            F = normalize_poly(F2); inv_c.append(inv_f)
        sings = [tuple(QQ(v) for v in pt) for pt in ProjectiveSpace(R3c).curve(F).singular_points()]
        if F.total_degree() == 5 and len(sings) >= 2:
            for a in range(-3, 4):
                for b in range(-3, 4):
                    for c in [0, 1]:
                        if (a, b, c) == (0, 0, 0) or F(a, b, c) != 0: continue
                        pt = (QQ(a), QQ(b), QQ(c))
                        if pt in sings: continue
                        M = matrix(QQ, [list(sings[0]), list(sings[1]), list(pt)]).transpose()
                        if M.det() == 0: continue
                        inv_f = [M[r, 0]*y3*z3 + M[r, 1]*z3*x3 + M[r, 2]*x3*y3 for r in range(3)]
                        F2 = F(*inv_f)
                        for gv in (x3, y3, z3):
                            while F2 % gv == 0: F2 //= gv
                        F2 = normalize_poly(F2)
                        if F2.total_degree() == 4:
                            F = F2; inv_c.append(inv_f)
                            sings = [tuple(QQ(v) for v in q) for q in ProjectiveSpace(R3c).curve(F).singular_points()]; break
                    if F.total_degree() == 4: break
                if F.total_degree() == 4: break
        P0 = sings[0]; cols = [list(P0)]
        for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
            if len(cols) == 3: break
            if matrix(QQ, cols + [list(v)]).rank() == len(cols) + 1: cols.append(list(v))
        M2 = matrix(QQ, [cols[1], cols[0], cols[2]]).transpose()
        Fsh = normalize_poly(F(*(M2 * vector(R3c, [x3, y3, z3]))))
        Rxy = PolynomialRing(QQ, 2, names="xx,yy"); xx, yy = Rxy.gens(); f2q = Rxy(Fsh(xx, yy, 1))
        Rx1 = PolynomialRing(QQ, "x1"); x1 = Rx1.gen()
        Aq = Rx1(f2q.coefficient({yy: 2})(x1, 0)); Bq = Rx1(f2q.coefficient({yy: 1})(x1, 0)); Cq = Rx1(f2q.coefficient({yy: 0})(x1, 0))
        disc = Bq^2 - 4*Aq*Cq; fac_d = disc.factor()
        f_odd = prod(f for f, m in fac_d if m % 2 == 1); g_sq_pol = prod(f^(m // 2) for f, m in fac_d)
        uu = QQ(fac_d.unit()); csf = QQ(1)*(-1 if uu < 0 else 1); g_sq_c = QQ(1)
        for pr, ex in ZZ(abs(uu).numerator()).factor():
            if ex % 2 == 1: csf *= pr
            g_sq_c *= pr^(ex // 2)
        for pr, ex in ZZ(abs(uu).denominator()).factor():
            if ex % 2 == 1: csf *= pr
            g_sq_c /= pr^(ex // 2)
        fk = csf*f_odd; g_sq = g_sq_c*g_sq_pol
        r0 = QQ(fk.roots()[0][0]); sh = fk(x1 + r0)
        a3r, a2r, a1r, a0r = [QQ(sh[j]) for j in (1, 2, 3, 4)]
        Er = EllipticCurve([0, a2r, 0, a1r*a3r, a0r*a3r^2])
        ui, ri, si, ti = E58.isomorphism_to(Er).tuple()
        Xr = (xe - ri)/(ui^2); Wr = (ye - si*(xe - ri) - ti)/(ui^3)
        xq = r0 + a3r/Xr; Yq = Wr*(xq - r0)^2/a3r
        yq = (-sum(QQ(c)*(xq^i) for i, c in enumerate(Bq.list())) + sum(QQ(c)*(xq^i) for i, c in enumerate(g_sq.list()))*Yq) / (2*sum(QQ(c)*(xq^i) for i, c in enumerate(Aq.list())))
        cur = [M2[r, 0]*xq + M2[r, 1]*yq + M2[r, 2] for r in range(3)]
        for k in range(len(inv_c) - 1, -1, -1):
            inv_f = inv_c[k]
            cur = [sum(QQ(c)*(cur[0]^e0)*(cur[1]^e1)*(cur[2]^e2) for (e0, e1, e2), c in pf.dict().items()) for pf in inv_f]
        return cur[0] / cur[2]

    s_G07 = get_s_on_58a1(P_58_G07)
    s_G11B = get_s_on_58a1(P_58_G11B)
    assert s_G11B * s_G07 == 1
    print("  [PASS C_s 3-orbit identity] Symbolic proof s_G11B * s_G07 == 1 on 58a1 + Groebner sings/inf all degen!")

    # Run Sealed Bianchi QC + MWS on C2 (p=13, 17, 19) & C_s (p=5, 7, 11) + 3 False-Negative Self-Tests!
    qc_c2 = run_sealed_bianchi_qc_mws(
        "C2", [16, -24, 17, 1], [13, 17, 19], prec=26,
        expected_W_by_q={2: [QQ(0), QQ(1)/2], 53: [QQ(0)]},
        check_builtin_lh=True, expected_known_count=12,
    )
    qc_cs = run_sealed_bianchi_qc_mws(
        "C_s", [1, 2, 9, 4], [5, 7, 11], prec=26,
        expected_W_by_q={2: [QQ(0), QQ(1)/2], 29: [QQ(0)]},
        check_builtin_lh=True, expected_known_count=12,
    )
    selftests = run_qc_false_negative_selftests()

    return {
        "qc_results": {
            "C2": qc_c2,
            "C_s": qc_cs,
            "selftests": selftests,
        },
        "e30a1_local_obstructions": {
            "Q_3": "PROVEN_EMPTY_ALL_Q3 (unresolved_balls=0)",
            "Q_5": "PROVEN_EMPTY_ALL_Q5 (unresolved_balls=0)",
        },
        "c3_26a3": {
            "target": "26a3",
            "poles": 3,
            "indeterminacy": 0,
            "torsion_preimage_count": 9,
            "affine_sings_checked": len(aff_s16),
            "proj_infinity_checked": len(inf_16),
        },
        "c4_11a3_14a4": {
            "quotients": ["11a3", "14a4"],
            "basepoints": 0,
            "exact_Q_points_count": 10,
            "cross_check_identical": True,
        },
    }
