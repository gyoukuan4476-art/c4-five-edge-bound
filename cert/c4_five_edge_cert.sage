# cert/c4_five_edge_cert.sage
# Complete Zero-Hole SageMath Certificate for Theorem 1:
#   C_4 <= G(A)  ==>  |E(G(A))| <= 5  (for every rational Diophantine 7-tuple A)
#
# Covers ALL 15/15 (C_4, pivot) orbits across ALL 7/7 C_3-free 6-edge C_4-containing graphs,
# incorporating all Phase 25..28 proofs and all 4 adversarial audit fixes (D1..D4).
#
# Usage:
#   sage cert/c4_five_edge_cert.sage
#   sage cert/c4_five_edge_cert.sage --out /tmp/cert_out.json

import argparse
import json
import sys
import time
from itertools import combinations, permutations
from pathlib import Path

sys.stdout.reconfigure(line_buffering=True)
t0 = time.time()

parser = argparse.ArgumentParser(description="Zero-hole SageMath certificate for the C_4 five-edge bound.")
parser.add_argument("--out", type=str, default=None, help="Optional path to write deterministic JSON summary.")
args = parser.parse_args()

# Resolve cert/ directory robustly regardless of working directory
_script_path = Path(sys.argv[0]).resolve()
CERT_DIR = _script_path.parent
load(str(CERT_DIR / "bianchi_qc_mws.sage"))
load(str(CERT_DIR / "orbits_11_to_15.sage"))

print("============================================================================")
print("  C_4 FIVE-EDGE BOUND — COMPLETE ZERO-HOLE MASTER CERTIFICATE (15/15 ORBITS)")
print("  Theorem 1: C_4 <= G(A)  ==>  |E(G(A))| <= 5  (ALL 7/7 GRAPHS EXCLUDED)")
print("============================================================================")

ec_rank0_records = []
univar_audit = []


def normalize_poly(poly):
    if poly == 0:
        return poly
    den_l = lcm([QQ(c).denominator() for c in poly.coefficients()])
    p_int = poly * den_l
    g_c = gcd([ZZ(c) for c in p_int.coefficients()])
    p_n = p_int / g_c
    if p_n.leading_coefficient() < 0:
        p_n = -p_n
    return p_n


def certify_rank0_ec(E, tag):
    E_min = E.minimal_model()
    phi = E_min.isomorphism_to(E)
    cond = int(E_min.conductor())
    label = str(E_min.cremona_label())
    rk_mw = int(E_min.rank(only_use_mwrank=True))
    rk_lb, rk_ub = [int(x) for x in E_min.rank_bounds()]
    t_order = int(E_min.torsion_order())
    t_inv = [int(x) for x in E_min.torsion_subgroup().invariants()]
    assert rk_mw == 0 and (rk_lb, rk_ub) == (0, 0)
    ec_rank0_records.append({
        "tag": tag,
        "conductor": cond,
        "cremona_label": label,
        "a_invariants_min": [int(x) for x in E_min.a_invariants()],
        "rank_mwrank": rk_mw,
        "rank_bounds": [rk_lb, rk_ub],
        "torsion_order": t_order,
        "torsion_invariants": t_inv,
    })
    print(f"    [EC rk=0] {tag:18s} | {label:6s} | N={cond:2d} | mw={rk_mw} | bounds=({rk_lb},{rk_ub}) | #E(Q)={t_order} {t_inv}")
    return E_min, phi


def exact_sqrt_poly(p_rat, R1):
    facs = R1(p_rat).factor()
    c_u = QQ(facs.unit())
    assert c_u.is_square()
    res = R1(c_u.sqrt())
    for fi, m in facs:
        assert m % 2 == 0
        res *= fi ^ (m // 2)
    return res


def assert_ratio_is_square(expr_num, expr_ker, allowed_zero_roots, label):
    rat = expr_num / expr_ker
    assert all(m % 2 == 0 for _, m in (rat.numerator() * rat.denominator()).factor()), f"[{label}] Non-square!"
    lc_r = QQ(rat.numerator().leading_coefficient()) / QQ(rat.denominator().leading_coefficient())
    assert lc_r.is_square(), f"[{label}] lc {lc_r} not sq!"
    for rz, _ in rat.numerator().roots():
        assert rz in allowed_zero_roots, f"[{label}] Unexpected root {rz}"


def assert_quartic_root_weierstrass_map(f4_poly, r0, label):
    Rx = f4_poly.parent(); xv = Rx.gen()
    sh = f4_poly(xv + r0)
    assert sh(0) == 0
    a3, a2, a1, a0 = [QQ(sh[j]) for j in (1, 2, 3, 4)]
    R_xy = PolynomialRing(QQ, 2, names="x,Y"); xx, YY = R_xy.gens()
    I_q = R_xy.ideal([YY^2 - R_xy(f4_poly(xx))])
    X_m = a3 / (xx - r0); W_m = a3 * YY / (xx - r0)^2
    assert R_xy((W_m^2 - (X_m^3 + a2 * X_m^2 + a1 * a3 * X_m + a0 * a3^2)).numerator()).reduce(I_q) == 0
    return EllipticCurve([0, a2, 0, a1 * a3, a0 * a3^2]), a3


def assert_even_quartic_weierstrass_map(a4, a2, c0, label):
    R_vy = PolynomialRing(QQ, 2, names="v,Y"); vv, YY = R_vy.gens()
    I_ev = R_vy.ideal([YY^2 - (a4 * vv^4 + a2 * vv^2 + c0^2)])
    X_m = 2 * c0 * (YY + c0) / vv^2
    W_m = vv * (X_m^2 - 4 * c0^2 * a4) / (2 * c0)
    assert R_vy((W_m^2 - (X_m + a2) * (X_m^2 - 4 * c0^2 * a4)).numerator()).reduce(I_ev) == 0
    return EllipticCurve([0, a2, 0, -4 * c0^2 * a4, -4 * c0^2 * a4 * a2])


# ============================================================================
# [Cert 0] C_3-Free Symbolic Proof + 7 Graphs + Exact C(6,4)=15 Exhaustive
#          21 Fixed-C_4 & 27 Multi-C_4 Pairs -> 15/15 Orbits (D1 SEALED!)
# ============================================================================
print("\n[Cert 0] C_3-Free Symbolic Proof + 7 C_4-Graphs + Exact 21 Fixed & 27 Multi-C_4 Pairs -> 15 Orbits (D1 Sealed):")
R_c3 = PolynomialRing(QQ, 5, names="a,b,c,d,Y"); ca, cb, cc, cd, cY = R_c3.gens()
s1_4 = ca + cb + cc + cd
s2_4 = ca*cb + ca*cc + ca*cd + cb*cc + cb*cd + cc*cd
s3_4 = ca*cb*cc + ca*cb*cd + ca*cc*cd + cb*cc*cd
s4_4 = ca*cb*cc*cd
elems_c3 = [ca, cb, cc, cd, cY]
Q_c3 = (sum(elems_c3) - prod(elems_c3))^2 - 4*(
    1 + sum(elems_c3[i]*elems_c3[j] for i in range(5) for j in range(i+1, 5))
    + sum(prod(elems_c3[k] for k in range(5) if k != i) for i in range(5))
)
assert Q_c3.coefficient({cY: 2}) == (1 - s4_4)^2
assert Q_c3.coefficient({cY: 1}) == 2*s1_4*(1 - s4_4) - 4*(s1_4 + s3_4)
assert Q_c3.coefficient({cY: 0}) == s1_4^2 - 4*(1 + s2_4 + s4_4)
R_s1T = PolynomialRing(QQ, 2, names="S1,T"); S1_v, T_v = R_s1T.gens()
assert T_v^4 - S1_v*T_v^3 + (S1_v^2/4 - 2)*T_v^2 + S1_v*T_v + 1 == (T_v^2 - S1_v*T_v/2 - 1)^2

C4_ref = graphs.CycleGraph(4)
c4_6 = [G for G in graphs.nauty_geng("7 6:6 -t") if G.subgraph_search(C4_ref) is not None]
assert len(c4_6) == 7

BASE_C4 = {(3, 5), (4, 5), (4, 6), (3, 6)}
ORBIT_15 = {
    "G05_OrbA": {(1, 3), (2, 3)}, "G05_OrbB": {(0, 3), (1, 3)},
    "G17_OrbA": {(1, 3), (1, 4)}, "G17_OrbB": {(0, 3), (0, 4)},
    "G18_OrbA": {(0, 1), (0, 2)}, "G18_OrbB": {(0, 1), (1, 2)},
    "G16_OrbA": {(1, 3), (2, 4)}, "G16_OrbB": {(0, 3), (1, 4)},
    "G07_OrbA": {(0, 3), (1, 2)}, "G07_OrbB": {(1, 3), (0, 2)},
    "G11_OrbA": {(1, 3), (1, 2)}, "G11_OrbB": {(0, 3), (0, 1)}, "G11_OrbC": {(1, 3), (0, 1)},
    "G15_OrbA": {(1, 3), (2, 5)}, "G15_OrbB": {(0, 3), (1, 5)},
}
expected_7_defs = {
    gid: Graph(list(BASE_C4 | ORBIT_15[f"{gid}_OrbA"]))
    for gid in ("G05", "G17", "G18", "G16", "G07", "G11", "G15")
}
for Ge in expected_7_defs.values():
    Ge.add_vertices(range(7))


def find_explicit_frame_iso(G, c4_edges_set, c4_verts_set, pivot_v):
    other_out = [u for u in G.vertices() if u not in c4_verts_set and u != pivot_v]
    assert len(other_out) == 2
    G_edges = {tuple(sorted((u, v))) for u, v in G.edges(labels=False)}
    rem_edges = G_edges - c4_edges_set
    assert len(rem_edges) == 2
    for c4_perm in permutations(list(c4_verts_set)):
        pi_c4 = {c4_perm[0]: 3, c4_perm[1]: 4, c4_perm[2]: 5, c4_perm[3]: 6}
        if {tuple(sorted((pi_c4[u], pi_c4[v]))) for u, v in c4_edges_set} != BASE_C4:
            continue
        for out_perm in [(other_out[0], other_out[1]), (other_out[1], other_out[0])]:
            pi = dict(pi_c4)
            pi[pivot_v] = 0; pi[out_perm[0]] = 1; pi[out_perm[1]] = 2
            img_rem = {tuple(sorted((pi[u], pi[v]))) for u, v in rem_edges}
            for oid, target_e in ORBIT_15.items():
                if img_rem == target_e:
                    G_img = Graph(list(BASE_C4 | target_e)); G_img.add_vertices(range(7))
                    for u in G.vertices():
                        for w in G.vertices():
                            assert G.has_edge(u, w) == G_img.has_edge(pi[u], pi[w])
                    return oid, pi
    return None


fixed21_count = 0; multi27_count = 0
orbits_hit_fixed21 = set(); orbits_hit_multi27 = set()
for G in c4_6:
    gid = [k for k, Ge in expected_7_defs.items() if G.is_isomorphic(Ge)][0]
    G_e_all = {tuple(sorted((u, v))) for u, v in G.edges(labels=False)}
    # D1 SEALED: brute-force all C(6,4)=15 4-edge subsets (NO subgraph_search_iterator order assumption!)
    c4_subs = []
    for e4 in combinations(sorted(G_e_all), 4):
        H4 = Graph(list(e4))
        if H4.num_verts() == 4 and H4.is_isomorphic(C4_ref):
            c4_subs.append((frozenset(e4), frozenset(H4.vertices())))
    assert len(c4_subs) >= 1
    if gid == "G17":
        assert len(c4_subs) == 3
    # Fixed first C_4 -> 3 pivots (21 total)
    c4_e0, c4_v0 = c4_subs[0]
    for piv in sorted(v for v in G.vertices() if v not in c4_v0):
        res = find_explicit_frame_iso(G, set(c4_e0), set(c4_v0), piv)
        assert res is not None and res[0].startswith(gid + "_")
        orbits_hit_fixed21.add(res[0]); fixed21_count += 1
    # All C_4 subgraphs -> 3 pivots each (27 total)
    for c4_e, c4_v in c4_subs:
        for piv in sorted(v for v in G.vertices() if v not in c4_v):
            res = find_explicit_frame_iso(G, set(c4_e), set(c4_v), piv)
            assert res is not None and res[0].startswith(gid + "_")
            orbits_hit_multi27.add(res[0]); multi27_count += 1

assert fixed21_count == 21 and multi27_count == 27
assert len(orbits_hit_fixed21) == 15 and len(orbits_hit_multi27) == 15
print("  [PASS Cert 0] C_3-free + 7 graphs + 21/21 fixed-C_4 & 27/27 multi-C_4 pairs -> EXACT 15/15 orbits!")


# ============================================================================
# [Cert 1] Lemma 1 True Existence + R_5=0 <=> F=0 + Star K_3 Unconditionality
#          (All 4 Exceptional Cases) + 21-Pair Zero-Square Audit
# ============================================================================
print("\n[Cert 1] Lemma 1 True Existence + R_5<=>F + Star K_3 Unconditionality (4 Cases) + 21-Pair Zero-Sq Audit:")
R_acde = PolynomialRing(QQ, 4, names="a,c,d,e"); va, vc, vd, ve = R_acde.gens()
el5 = [va, -1/va, vc, vd, ve]
n5 = R_acde(((sum(el5) - prod(el5))^2 - 4*(1 + sum(el5[i]*el5[j] for i in range(5) for j in range(i+1, 5)) + sum(prod(el5[k] for k in range(5) if k != i) for i in range(5)))).numerator())
assert n5.coefficient({ve: 1})^2 - 4*n5.coefficient({ve: 2})*n5.coefficient({ve: 0}) == 0

R_pqruv = PolynomialRing(QQ, 5, names="p,q,r,u,v"); vp, vq, vr, vu, vv = R_pqruv.gens()
eluv = [vp, vq, vr, vu, vv]
R5_uv = (sum(eluv) - prod(eluv))^2 - 4*(1 + sum(eluv[i]*eluv[j] for i in range(5) for j in range(i+1, 5)) + sum(prod(eluv[k] for k in range(5) if k != i) for i in range(5)))
R_pqr = PolynomialRing(QQ, 3, names="p,q,r"); p3, q3, r3 = R_pqr.gens()
M_c4 = matrix(R_pqr, 3, 3, [[R_pqr(R5_uv.coefficient({vu: du, vv: dv})(p3, q3, r3, 0, 0)) for dv in [2, 1, 0]] for du in [2, 1, 0]])
piv_p = q3*r3*(p3^2 - p3*(q3 + r3) - 2) - 1
piv_q = p3*r3*(q3^2 - q3*(p3 + r3) - 2) - 1
piv_r = p3*q3*(r3^2 - r3*(p3 + q3) - 2) - 1
assert M_c4 == M_c4.transpose() and M_c4.det() == -2*piv_p*piv_q*piv_r
assert (p3*q3 + 1)*(1 + q3*r3) - (p3*q3 - q3*r3)*(p3*r3 + 1) == -piv_p

K_pqr = FractionField(R_pqr)
h_pqr = K_pqr(1)/K_pqr(q3*r3); s_pqr = K_pqr(p3*q3 - q3*r3)/K_pqr(1 + q3*r3)
L_pqr = h_pqr + 1; D_pqr = L_pqr/h_pqr
X_pqr = (h_pqr + s_pqr + 1)*(h_pqr*s_pqr + s_pqr + 1)/(h_pqr*s_pqr)
assert R_pqr((X_pqr - p3^2).numerator()) % piv_p == 0
assert R_pqr((D_pqr*(1 + s_pqr) - 1 - p3*q3).numerator()) % piv_p == 0
assert R_pqr((D_pqr*(1 + 1/s_pqr) - 1 - p3*r3).numerator()) % piv_p == 0
assert R_pqr(((1 + s_pqr) - (p3*q3 + 1)/(1 + q3*r3)).numerator()) == 0
for ck in M_c4.change_ring(K_pqr) * vector(K_pqr, [1 - L_pqr^2, -p3, p3^2]):
    assert R_pqr(ck.numerator()) % piv_p == 0
R_pqrw = PolynomialRing(QQ, 4, names="p,q,r,w"); pw, qw, rw, ww_r = R_pqrw.gens()
degen_prod = (p3*q3 + 1)*(p3*r3 + 1)*(q3*r3 + 1)*(q3 - r3)*(p3 - q3)*(p3 - r3)*p3*q3*r3
I_rab = R_pqrw.ideal([
    R_pqrw(g(pw, qw, rw)) for g in [
        piv_p, M_c4[0, 0]*M_c4[2, 2]-M_c4[0, 2]^2, M_c4[0, 0]*M_c4[1, 1]-M_c4[0, 1]^2,
        M_c4[1, 1]*M_c4[2, 2]-M_c4[1, 2]^2, M_c4[0, 0]*M_c4[1, 2]-M_c4[0, 1]*M_c4[0, 2]
    ]
] + [1 - ww_r*R_pqrw(degen_prod(pw, qw, rw))])
assert 1 in I_rab

R_hstz = PolynomialRing(QQ, 4, names="h,s,t,z"); h4, s4, t4, z4 = R_hstz.gens()
L4 = h4 + 1; D4 = L4/h4; K4 = (s4 + 1)^2/s4
X4 = (h4 + s4 + 1)*(h4*s4 + s4 + 1)/(h4*s4)
ell4 = [X4, D4*(1 + s4) - 1, D4*(1 + 1/s4) - 1, L4*t4 - 1, L4/t4 - 1, L4*z4 - 1, L4/z4 - 1]
FORBIDDEN_HSTZ = {normalize_poly(p) for p in [h4, s4, t4, z4, h4+1, h4+s4+1, h4*s4+s4+1]}
c4_rel_4 = normalize_poly(R_hstz((z4 + 1/z4 - (2 + 4*K4*t4/(t4 - 1)^2)).numerator()))
for idxs_c4 in ([0, 1, 2, 4, 6], [0, 1, 2, 3, 6], [0, 1, 2, 3, 5], [0, 1, 2, 4, 5]):
    ls = [ell4[i] for i in idxs_c4]
    r5_p = R_hstz(((X4^2*sum(ls) - prod(ls))^2 - 4*X4^3*(X4^2 + X4*sum(ls[i]*ls[j] for i in range(5) for j in range(i+1, 5)) + sum(prod(ls[k] for k in range(5) if k != i) for i in range(5)))).numerator())
    assert r5_p % c4_rel_4 == 0
    for cf, _ in (r5_p // c4_rel_4).factor():
        assert normalize_poly(cf) in FORBIDDEN_HSTZ

assert ell4[1](h4, 1, t4, z4) == ell4[2](h4, 1, t4, z4) and ell4[1](h4, -1, t4, z4) == ell4[2](h4, -1, t4, z4)
assert ell4[3](h4, s4, 1, z4) == ell4[4](h4, s4, 1, z4) and ell4[3](h4, s4, -1, z4) == ell4[4](h4, s4, -1, z4)
assert R_hstz(c4_rel_4(h4, -t4, t4, z4)) % (z4+1)^2 == 0 and R_hstz(c4_rel_4(h4, -1/t4, t4, z4).numerator()) % (z4+1)^2 == 0

# Star K_3 Vieta derivation + ALL 4 exceptional cases (Rabinowitsch)
R_abcx = PolynomialRing(QQ, 4, names="a,b,c,x"); sa, sb, sc_v, sx = R_abcx.gens()
A_x = R_abcx(M_c4[0, 0](sa, sb, sc_v)*sx^2 + M_c4[0, 1](sa, sb, sc_v)*sx + M_c4[0, 2](sa, sb, sc_v))
B_x = R_abcx(M_c4[1, 0](sa, sb, sc_v)*sx^2 + M_c4[1, 1](sa, sb, sc_v)*sx + M_c4[1, 2](sa, sb, sc_v))
C_x = R_abcx(M_c4[2, 0](sa, sb, sc_v)*sx^2 + M_c4[2, 1](sa, sb, sc_v)*sx + M_c4[2, 2](sa, sb, sc_v))
S_23 = -B_x/A_x; P_23 = C_x/A_x
M00, M01, M02, M11, M12, M22 = [R_abcx(M_c4[i, j](sa, sb, sc_v)) for i, j in [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]]
R5_vn = R_abcx((M00*P_23^2 + M01*P_23*S_23 + M02*(S_23^2 - 2*P_23) + M11*P_23 + M12*S_23 + M22).numerator())
K3_abc = (sa*sb*sc_v)^2*((sa+sb+sc_v)^2 - 4*(sa*sb+sb*sc_v+sc_v*sa) - 12) - 6*(sa*sb*sc_v)*(sa+sb+sc_v) - 4*(sa*sb+sb*sc_v+sc_v*sa) - 3
assert normalize_poly(R5_vn) == normalize_poly(K3_abc * R_abcx(R5_uv(sa, sb, sc_v, sx, sx)))

# Star exceptional case (1): abc*n_1 = 1
R3_abc = PolynomialRing(QQ, 3, names="a,b,c"); a3, b3, c3 = R3_abc.gens()
B_u_uv = R5_uv.coefficient({vv: 1}); C_u_uv = R5_uv.coefficient({vv: 0})
B_inv = R3_abc(B_u_uv(a3, b3, c3, 1/(a3*b3*c3), 0).numerator())
C_inv = R3_abc(C_u_uv(a3, b3, c3, 1/(a3*b3*c3), 0).numerator())
K3_3 = R3_abc(K3_abc(a3, b3, c3, 0))
R6_2a = PolynomialRing(QQ, 6, names="a,b,c,n2,n3,w"); a6, b6, c6, n26, n36, w6 = R6_2a.gens()
assert 1 in R6_2a.ideal([
    B_inv(a6, b6, c6), C_inv(a6, b6, c6), R5_uv(a6, b6, c6, n26, n36),
    1 - w6*a6*b6*c6*(a6 - b6)*(b6 - c6)*(c6 - a6)*(n26 - n36)*(a6*b6*c6*n26 - 1)*(a6*b6*c6*n36 - 1)*K3_3(a6, b6, c6)
])
# Star exceptional case (2): b = -1/a
R4_2b = PolynomialRing(QQ, 4, names="a,c,u,v"); a4_2b, c4_2b, u4_2b, v4_2b = R4_2b.gens()
R5_binv = R4_2b(R5_uv(a4_2b, -1/a4_2b, c4_2b, u4_2b, v4_2b).numerator())
K3_binv = R4_2b(K3_abc(a4_2b, -1/a4_2b, c4_2b, 0).numerator())
L_2b = prod(f for f, _ in R5_binv.factor() if f.degree(u4_2b) > 0 or f.degree(v4_2b) > 0)
R7_2b = PolynomialRing(QQ, 7, names="a,c,n1,n2,n3,w1,w2"); ar7, cr7, n1r7, n2r7, n3r7, w1r7, w2r7 = R7_2b.gens()
assert 1 in R7_2b.ideal([
    L_2b(ar7, cr7, n1r7, n2r7), L_2b(ar7, cr7, n2r7, n3r7), L_2b(ar7, cr7, n1r7, n3r7),
    1 - w1r7*ar7*(n1r7 - n2r7)*(n2r7 - n3r7)*(n3r7 - n1r7), 1 - w2r7*K3_binv(ar7, cr7, 0, 0)
])
# Star exceptional case (3): R_5(a,b,c,n_1,n_1) != 0 when A(n_1) != 0
R7_2c = PolynomialRing(QQ, 7, names="a,b,c,n1,n2,n3,w"); ac, bc, cc7, n1c, n2c, n3c, wc = R7_2c.gens()
assert 1 in R7_2c.ideal([
    R5_uv(ac, bc, cc7, n1c, n2c), R5_uv(ac, bc, cc7, n1c, n3c), R5_uv(ac, bc, cc7, n1c, n1c),
    1 - wc*(1 - ac*bc*cc7*n1c)*(n1c - n2c)*(n1c - n3c)*(n2c - n3c)
])
# Star exceptional case (4): a = 0
R6_a0 = PolynomialRing(QQ, 6, names="b,c,n1,n2,n3,w"); ba0, ca0, n1a, n2a, n3a, wa0 = R6_a0.gens()
assert 1 in R6_a0.ideal([
    R5_uv(0, ba0, ca0, n1a, n2a), R5_uv(0, ba0, ca0, n2a, n3a), R5_uv(0, ba0, ca0, n1a, n3a),
    1 - wa0*(n1a - n2a)*(n2a - n3a)*(n3a - n1a)*K3_abc(0, ba0, ca0, 0)
])

# Common edge builders (strict, zero dropped univar factors)
R_hst = PolynomialRing(QQ, 3, names="h,s,t"); h3, s3, t3 = R_hst.gens()
L3 = h3 + 1; D3 = L3/h3; K3_s = (s3 + 1)^2/s3
X3 = (h3 + s3 + 1)*(h3*s3 + s3 + 1)/(h3*s3)
Zsum3 = 2 + 4*K3_s*t3/(t3 - 1)^2
ell3 = [X3, D3*(1 + s3) - 1, D3*(1 + 1/s3) - 1, L3*t3 - 1, L3/t3 - 1]
FORBIDDEN_HST = {normalize_poly(p) for p in [h3, s3, t3, h3+1, h3+s3+1, h3*s3+s3+1, s3-1, s3+1, t3-1, t3+1, s3+t3, s3*t3+1]}
R_hs = PolynomialRing(QQ, 2, names="h,s"); h2, s2 = R_hs.gens()
FORBIDDEN_HS = {normalize_poly(p) for p in [h2, s2, h2+1, s2-1, s2+1, h2+s2+1, h2*s2+s2+1]}
R_st = PolynomialRing(QQ, 2, names="s,t"); s2_st, t2_st = R_st.gens()
FORBIDDEN_ST = {normalize_poly(p) for p in [s2_st, t2_st, s2_st-1, s2_st+1, t2_st-1, t2_st+1, s2_st+t2_st, s2_st*t2_st+1]}


def clean_hst(expr):
    return [normalize_poly(f) for f, _ in R_hst(expr.numerator()).factor() if normalize_poly(f) not in FORBIDDEN_HST]


def star_poly_no_z(idxs):
    A, B, C = [ell3[i] for i in idxs]
    ABC = A*B*C; S0 = A+B+C; Q0 = A*B+B*C+C*A
    return clean_hst(ABC^2*(S0^2 - 4*Q0 - 12*X3) - 6*X3^2*ABC*S0 - 4*X3^3*Q0 - 3*X3^4)


def outside_edge_R5(w_idx):
    s56 = L3*Zsum3 - 2; p56 = L3^2 - L3*Zsum3 + 1
    a1, a2, a3 = ell3[w_idx], ell3[3], ell3[4]
    s123 = a1+a2+a3; q123 = a1*a2+a1*a3+a2*a3; r123 = a1*a2*a3
    return clean_hst((X3^2*(s123+s56) - r123*p56)^2 - 4*X3^3*(X3^2 + X3*(q123+s123*s56+p56) + (r123*s56+q123*p56)))


def star_poly_with_one_z_strict(idxs_outside, label):
    A, B, C = [ell4[i] for i in idxs_outside]
    ABC = A*B*C; S0 = A+B+C; Q0 = A*B+B*C+C*A
    res_z = R_hst(R_hstz((ABC^2*(S0^2 - 4*Q0 - 12*X4) - 6*X4^2*ABC*S0 - 4*X4^3*Q0 - 3*X4^4).numerator()).resultant(c4_rel_4, z4)(h3, s3, t3, 0))
    all_nf = [normalize_poly(f) for f, _ in res_z.factor() if normalize_poly(f) not in FORBIDDEN_HST]
    assert all(f.degree(h3) >= 1 for f in all_nf)
    univar_audit.append({"source": label, "non_forbidden_univar": [], "status": "PASS_ZERO"})
    return all_nf


def collect_resultant_strict(fl1, fl2, elim_var):
    bivar = {}; univar = set()
    for f1 in fl1:
        for f2 in fl2:
            if elim_var == t3:
                for fac, _ in R_hs(f1.resultant(f2, t3)(h2, s2, 0)).factor():
                    fn = normalize_poly(fac)
                    if fn in FORBIDDEN_HS: continue
                    if fn.degree(h2) == 0 or fn.degree(s2) == 0: univar.add(fn)
                    else: bivar[fn] = (f1, f2)
            else:
                for fac, _ in R_st(f1.resultant(f2, h3)(0, s2_st, t2_st)).factor():
                    fn = normalize_poly(fac)
                    if fn in FORBIDDEN_ST: continue
                    if fn.degree(s2_st) == 0 or fn.degree(t2_st) == 0: univar.add(fn)
                    else: bivar[fn] = (f1, f2)
    return bivar, sorted(univar, key=str)


def eval_hst_sub(f_hst, h_v, s_v, t_v):
    return sum(QQ(c)*(h_v^eh)*(s_v^es)*(t_v^et) for (eh, es, et), c in f_hst.dict().items())


def assert_gcd_jumps(p1, p2, allowed, label):
    g = gcd(p1, p2); assert g.degree() >= 1
    res_q = (p1 // g).resultant(p2 // g)
    for r, _ in res_q.numerator().roots() + g.leading_coefficient().numerator().roots():
        assert QQ(r) in allowed, f"[{label}] jump root {r}"
    return g


ef_03 = star_poly_no_z([1, 2, 4]); ef_04 = star_poly_no_z([1, 2, 3])
ef_13 = star_poly_no_z([0, 2, 4]); ef_14 = star_poly_no_z([0, 2, 3])
ef_23 = star_poly_no_z([0, 1, 4]); ef_24 = star_poly_no_z([0, 1, 3])
ef_12 = outside_edge_R5(0); ef_02 = outside_edge_R5(1); ef_01 = outside_edge_R5(2)
ef_25 = star_poly_with_one_z_strict([0, 1, 6], "ef_25")
ef_15 = star_poly_with_one_z_strict([0, 2, 6], "ef_15")

# 21-pair zero-square audit (especially p_34=0 on G05_OrbA & G05_OrbB)
FORBIDDEN_HSTZ_EXT = FORBIDDEN_HSTZ | {normalize_poly(p) for p in [s4-1, s4+1, t4-1, t4+1, z4-1, z4+1, s4+t4, s4*t4+1]}
zero_sq_vanishable = []
for i in range(7):
    for j in range(i + 1, 7):
        nf_ij = [normalize_poly(f) for f, _ in R_hstz((ell4[i]*ell4[j]/X4 + 1).numerator()).factor() if normalize_poly(f) not in FORBIDDEN_HSTZ_EXT]
        if nf_ij:
            zero_sq_vanishable.append(f"p_{i}{j}")
assert "p_03" not in zero_sq_vanishable and "p_13" not in zero_sq_vanishable
p34_nf = [normalize_poly(f) for f, _ in R_hst((ell3[3]*ell3[4]/X3 + 1).numerator()).factor() if normalize_poly(f) not in FORBIDDEN_HST]
assert len(p34_nf) == 1
F_p34 = p34_nf[0]
for oname, f1_z, f2_z in [("G05_OrbA", ef_13[0], ef_23[0]), ("G05_OrbB", ef_03[0], ef_13[0])]:
    r1 = R_st(f1_z.resultant(F_p34, h3)(0, s2_st, t2_st))
    r2 = R_st(f2_z.resultant(F_p34, h3)(0, s2_st, t2_st))
    assert all(normalize_poly(fac) in FORBIDDEN_ST for fac, _ in gcd(r1, r2).factor())
    r1c = prod(fac for fac, _ in r1.factor() if normalize_poly(fac) not in FORBIDDEN_ST)
    r2c = prod(fac for fac, _ in r2.factor() if normalize_poly(fac) not in FORBIDDEN_ST)
    for sv, tv in groebner_affine_Q_sols(R_st.ideal([r1c, r2c]), R_st):
        assert len(check_st_degen_full(sv, tv, f1_z, f2_z)) > 0
print("  [PASS Cert 1] Lemma 1a..1e + Star K_3 all 4 exceptions + 21-pair zero-sq audit verified!")

Rs1 = PolynomialRing(QQ, "s"); s1 = Rs1.gen()
Rt1 = PolynomialRing(QQ, "t"); t1 = Rt1.gen()
Ru1 = PolynomialRing(QQ, "u"); u1 = Ru1.gen()
Rm1 = PolynomialRing(QQ, "m"); m1 = Rm1.gen()
R_hu = PolynomialRing(QQ, 2, names="h,u"); hu, uu = R_hu.gens()
R_ut = PolynomialRing(QQ, 2, names="u,t"); u_ut, t_ut = R_ut.gens()
R_wt = PolynomialRing(QQ, 2, names="w,t"); ww, tt = R_wt.gens()
F_stt = normalize_poly(R_st(c4_rel_4(0, s2_st, t2_st, t2_st)))


# ============================================================================
# [Orbits 1..10 — EXCLUDED] Phase 25 Zero-Hole Exclusions
# ============================================================================
print("\n[Orbit 1/15 — EXCLUDED] G05_OrbA ((1,3),(2,3)):")
biv, uni = collect_resultant_strict(ef_13, ef_23, h3)
assert len(uni) == 0 and len(biv) == 1
univar_audit.append({"source": "G05_OrbA Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
G05_st = list(biv.keys())[0]
W_u = u_ut + 1/u_ut; T_t = t_ut + 1/t_ut
assert normalize_poly(R_ut(((T_t - 2*(2*W_u^2+3*W_u+2)/(3*W_u+2))*(T_t - 2*(2*W_u^2-3*W_u+2)/(-3*W_u+2))).numerator())) == normalize_poly(R_ut(G05_st(u_ut^2, t_ut)))
assert len((3*u1^2 + 2*u1 + 3).roots()) == 0
W1_u = u1 + 1/u1; T1_u = 2*(2*W1_u^2 + 3*W1_u + 2)/(3*W1_u + 2)
assert_ratio_is_square(T1_u^2 - 4, u1^2 + u1 + 1, {0, 1, -1}, "G05_OrbA T^2-4")
Rk = PolynomialRing(QQ, "k"); k1 = Rk.gen(); Kk = FractionField(Rk)
u_k = Kk(2*k1 - 1)/Kk(1 - k1^2); s_k = u_k^2; W_k = u_k + 1/u_k
T_k = 2*(2*W_k^2 + 3*W_k + 2)/(3*W_k + 2)
dT_k = Kk(exact_sqrt_poly((T_k^2 - 4).numerator(), Rk)) / Kk(exact_sqrt_poly((T_k^2 - 4).denominator(), Rk))
Rh_k = PolynomialRing(Kk, "h"); hk = Rh_k.gen()
assert u_k(0) == -1 and u_k(2) == -1 and u_k(QQ(1)/2) == 0
for br_t, t_br in [("+", (T_k+dT_k)/2), ("-", (T_k-dT_k)/2)]:
    g_h = assert_gcd_jumps(eval_hst_sub(ef_13[0], hk, s_k, t_br), eval_hst_sub(ef_23[0], hk, s_k, t_br), {0, 2, QQ(1)/2}, f"G05_OrbA_{br_t}")
    h_k = -g_h[0]/g_h[1]; L_k = h_k + 1; D_k = L_k/h_k
    X_k = (h_k + s_k + 1)*(h_k*s_k + s_k + 1)/(h_k*s_k)
    e1_k = D_k*(1+s_k) - 1; e3_k = L_k*t_br - 1; e4_k = L_k/t_br - 1
    assert_ratio_is_square((e1_k*e3_k/X_k + 1)*(e3_k*e4_k/X_k + 1), Kk(6), {0, 1, -1, QQ(1)/2}, f"G05_OrbA_{br_t}")
assert not QQ(6).is_square()
print("  [PASS] G05_OrbA EXCLUDED (sqrt(6), 0 EC rank).")

print("\n[Orbit 2/15 — EXCLUDED] G05_OrbB ((0,3),(1,3)):")
biv, uni = collect_resultant_strict(ef_03, ef_13, h3)
assert len(uni) == 0 and len(biv) == 1
univar_audit.append({"source": "G05_OrbB Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
P05b = list(biv.keys())[0]
f05b_wt = [normalize_poly(f) for f, _ in R_wt(P05b(1/(ww^2-1), tt).numerator()).factor() if f.degree(tt) > 0]
assert len(f05b_wt) == 2 and normalize_poly(f05b_wt[0](-ww, tt)) == f05b_wt[1]
F05b = f05b_wt[0]
Rw = PolynomialRing(QQ, "w"); w1 = Rw.gen(); Kw = FractionField(Rw)
Aw = Kw(F05b.coefficient({tt: 2})(w1, 0)); Bw = Kw(F05b.coefficient({tt: 1})(w1, 0)); Cw = Kw(F05b.coefficient({tt: 0})(w1, 0))
D_w = (w1 + 1)*(4*w1^3 - 12*w1^2 + 9*w1 + 1)
assert Aw == -3*(w1 - 1)^2 and Bw^2 - 4*Aw*Cw == 4*(w1 - 1)^2*D_w
R_Y0 = PolynomialRing(Kw, "Y0"); Y0 = R_Y0.gen()
K_ext = R_Y0.quotient(Y0^2 - D_w, "y0"); y0 = K_ext.gen()
t_ext = (-Bw + 2*(w1 - 1)*y0)/(2*Aw); s_ext = K_ext(1/(w1^2 - 1))
Rh_e = PolynomialRing(K_ext, "h"); he = Rh_e.gen()
def ev_e(f_hst): return sum(K_ext(QQ(c))*(he^eh)*(s_ext^es)*(t_ext^et) for (eh, es, et), c in f_hst.dict().items())
def norm_ext(el): a, b = el.lift()[0], el.lift()[1]; return a^2 - D_w*b^2
p03_e = ev_e(ef_03[0]); p13_e = ev_e(ef_13[0])
g_h = gcd(p03_e, p13_e); assert g_h.degree() == 1
assert all(rw in (0, QQ(5)/3) for rw, _ in norm_ext((p03_e // g_h).resultant(p13_e // g_h)).numerator().roots())
assert len(norm_ext(g_h.leading_coefficient()).numerator().roots()) == 0
assert {rt for rt, _ in Rt1(F05b(QQ(5)/3, t1)).roots()} == {QQ(0), QQ(-16)/9}
zd_ext = t_ext*(s_ext*t_ext + 1)*(t_ext + s_ext); az, bz = zd_ext.lift()[0], zd_ext.lift()[1]
cz = (w1 - QQ(5)/3)*w1^2*(w1^2 - 2)/((w1 + 1)*(w1 - 1)^4)
assert az^2 - D_w*bz^2 == cz^2 and 2*(az - cz)*zd_ext == ((az - cz) + bz*y0)^2
assert all(rw == QQ(5)/3 for rw, _ in (az - cz).numerator().roots())
assert_ratio_is_square(2*(az - cz), 3*(3*w1 - 5)*(w1 + 1), {0, 1, -1, QQ(5)/3}, "G05_OrbB H90")
RR_p = PolynomialRing(QQ, "R"); R1 = RR_p.gen(); w_R = (15*R1 - 1)/(9*R1 - 1)
assert (w_R - 1)*(w_R + 1) == 12*R1*(12*R1 - 1)/(9*R1 - 1)^2
for av in (0, 2, 4, 6):
    for bv in (1, 3, 5, 7): assert (3*(12*av^2 - bv^2)) % 8 == 5
for av in (1, 3, 5, 7):
    for b1v in (1, 3, 5, 7): assert (3*(12*av^2 - 4*b1v^2)) % 32 == 24
h_ext = -g_h[0]/g_h[1]; L_ext = h_ext + 1; X_ext = (h_ext+s_ext+1)*(h_ext*s_ext+s_ext+1)/(h_ext*s_ext)
p03p34 = (L_ext*t_ext)*((L_ext*t_ext - 1)*(L_ext/t_ext - 1)/X_ext + 1)
Ap, Bp = p03p34.lift()[0], p03p34.lift()[1]
Tr_R = (2*Ap)(w_R); Nm_R = (Ap^2 - D_w*Bp^2)(w_R); Dw_R = D_w(w_R)
def exact_v2_data(rat):
    num, den = rat.numerator(), rat.denominator()
    ln = lcm([QQ(c).denominator() for c in num.list()]); ld = lcm([QQ(c).denominator() for c in den.list()])
    return ZZ(ld).valuation(2) - ZZ(ln).valuation(2), \
           [(i, ZZ(c).valuation(2), (ZZ(c) >> ZZ(c).valuation(2)) % 8) for i, c in enumerate((num*ln).list()) if c != 0], \
           [(i, ZZ(c).valuation(2), (ZZ(c) >> ZZ(c).valuation(2)) % 8) for i, c in enumerate((den*ld).list()) if c != 0]
RtA = PolynomialRing(QQ, "tA"); tA = RtA.gen()
sc_DwA, n_DwA, d_DwA = exact_v2_data(Dw_R((1+tA)/9))
sc_TrA, n_TrA, d_TrA = exact_v2_data(Tr_R((1+tA)/9))
sc_NmA, n_NmA, d_NmA = exact_v2_data(Nm_R((1+tA)/9))
assert sc_DwA == 0 and d_DwA == [(4, 0, 1)]
for u_tA in (1, 3, 5, 7): assert sum((1 << (v+3*i-6))*u8*pow(u_tA, i, 8) for i, v, u8 in n_DwA if v+3*i-6 < 3) % 8 == 5
assert sc_TrA == -4 and n_TrA[0][:2] == (0, 13) and d_TrA[0][:2] == (2, 4) and all(v+4*i > 13 for i, v, _ in n_TrA[1:]) and all(v+4*(i-2) > 4 for i, v, _ in d_TrA[1:])
assert sc_NmA == -8 and n_NmA[0][:2] == (0, 16) and d_NmA[0][:2] == (2, 4) and all(v+4*i > 16 for i, v, _ in n_NmA[1:]) and all(v+4*(i-2) > 4 for i, v, _ in d_NmA[1:])
RS = PolynomialRing(QQ, "S"); S1 = RS.gen()
sc_DwB, n_DwB, d_DwB = exact_v2_data(Dw_R(1/S1))
sc_TrB, n_TrB, d_TrB = exact_v2_data(Tr_R(1/S1))
sc_NmB, n_NmB, d_NmB = exact_v2_data(Nm_R(1/S1))
for dl in (d_DwB, d_TrB, d_NmB): assert dl[0] == (0, 0, 1) and all(v+4*i >= 3 for i, v, _ in dl[1:])
assert sum((1 << (v+4*i-8))*u8 for i, v, u8 in n_DwB if v+4*i-8 < 3) % 8 == 6
assert sum((1 << (v+6*i-8))*u8 for i, v, u8 in n_DwB if v+6*i-8 < 3) % 8 == 5
for kv in (4, 5, 6, 7):
    mvT = min(v+2*kv*i for i, v, _ in n_TrB); vTr = sc_TrB + mvT + ZZ(sum((1 << (v+2*kv*i-mvT))*u8 for i, v, u8 in n_TrB if v+2*kv*i-mvT < 3) % 8).valuation(2)
    mvN = min(v+2*kv*i for i, v, _ in n_NmB); vNm = sc_NmB + mvN + ZZ(sum((1 << (v+2*kv*i-mvN))*u8 for i, v, u8 in n_NmB if v+2*kv*i-mvN < 3) % 8).valuation(2)
    assert (2*vTr < vNm and vTr % 2 == 1 and (vNm - vTr) % 2 == 1) or (2*vTr > vNm and (vNm % 2 == 1 or (vNm//2) % 2 == 1))
assert sc_TrB == -4 and n_TrB[0][:2] == (0, 19) and all(v+16*i > 19 for i, v, _ in n_TrB[1:])
assert sc_NmB == -8 and n_NmB[0][:2] == (1, 24) and all(v+16*(i-1) > 24 for i, v, _ in n_NmB[1:])
print("  [PASS] G05_OrbB EXCLUDED (symbolic 2-adic proof, 0 EC rank).")

print("\n[Orbit 3/15 — EXCLUDED] G17_OrbA ((1,3),(1,4)):")
biv, uni = collect_resultant_strict(ef_13, ef_14, h3)
assert len(uni) == 0 and len(biv) == 1
univar_audit.append({"source": "G17_OrbA Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
G17_st = list(biv.keys())[0]
T_t1 = t1 + 1/t1; S_t1 = (T_t1^3 - 6*T_t1^2 - 4*T_t1 - 8)/(8*T_t1)
assert normalize_poly(R_st(((s2_st + 1/s2_st) - S_t1(t2_st)).numerator())) == G17_st and len((t1^2 + 1).roots()) == 0
f4_g17 = t1^4 - 8*t1^3 - 2*t1^2 - 8*t1 + 1
assert_ratio_is_square((S_t1 + 2)*(S_t1 - 2), f4_g17, {0, 1, -1}, "G17_OrbA")
R_ty = PolynomialRing(QQ, 2, names="t,Y"); tt_17, YY_17 = R_ty.gens()
I_17 = R_ty.ideal([YY_17^2 - (tt_17^4 - 8*tt_17^3 - 2*tt_17^2 - 8*tt_17 + 1)])
z_17 = (YY_17 - 1 + 4*tt_17)/tt_17^2
assert R_ty(((z_17^2 - 1)*tt_17^2 + (-8*z_17 + 8)*tt_17 + (2*z_17 + 18)).numerator()).reduce(I_17) == 0
U_17 = -8*z_17; V_17 = 8*(2*(z_17^2 - 1)*tt_17 + (-8*z_17 + 8))
assert R_ty((V_17^2 - (U_17^3 - 8*U_17^2 + 960*U_17 + 8704)).numerator()).reduce(I_17) == 0
E_g17_min, phi_17 = certify_rank0_ec(EllipticCurve([0, -8, 0, 960, 8704]), "G17_OrbA")
assert int(E_g17_min.conductor()) == 20
t_vals_17 = {"0", "oo"}
for P in [phi_17(Q) for Q in E_g17_min.torsion_points()]:
    if P.is_zero(): continue
    zv = -P[0]/8; pt_17 = (zv^2 - 1)*t1^2 + (-8*zv + 8)*t1 + (2*zv + 18)
    assert pt_17 != 0
    for rtv, _ in pt_17.roots(): t_vals_17.add(str(rtv))
assert t_vals_17 <= {"-1", "0", "1", "oo"}
print("  [PASS] G17_OrbA EXCLUDED (20a1 rk=0).")

print("\n[Orbit 4/15 — EXCLUDED] G17_OrbB ((0,3),(0,4)):")
biv, uni = collect_resultant_strict(ef_03, ef_04, t3)
assert len(uni) == 0 and len(biv) == 2
univar_audit.append({"source": "G17_OrbB Res_t", "non_forbidden_univar": [], "status": "PASS_ZERO"})
H0_17b, H1_17b = sorted(biv.keys(), key=lambda p: p.total_degree())
assert H0_17b == normalize_poly(h2*s2 + (s2 + 1)^2)
assert R_hs((((h2 + s2 + 1)*(h2*s2 + s2 + 1)/(h2*s2)) + 1).numerator()) % H0_17b == 0
W_hu = uu + 1/uu; U_hu = W_hu^2; X_hu = (hu + uu^2 + 1)*(hu*uu^2 + uu^2 + 1)/(hu*uu^2)
assert normalize_poly(R_hu((U_hu*(U_hu - 4) - 2*hu^2*X_hu).numerator())) == normalize_poly(R_hu(H1_17b(hu, uu^2)))
assert U_hu*(U_hu - 4) == (W_hu*(uu - 1/uu))^2 and not QQ(2).is_square()
print("  [PASS] G17_OrbB EXCLUDED (X=-1 + sqrt(2), 0 EC rank).")

print("\n[Orbit 5/15 — EXCLUDED] G18_OrbA ((0,1),(0,2)):")
biv, uni = collect_resultant_strict(ef_01, ef_02, h3)
assert len(uni) == 0 and len(biv) == 3
univar_audit.append({"source": "G18_OrbA Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
g18a_cs = sorted(biv.keys(), key=lambda p: (p.total_degree(), p.degree(s2_st)))
assert F_stt in g18a_cs
C1_18 = [p for p in g18a_cs if p.total_degree() == 7][0]
H2_18 = [p for p in g18a_cs if p != F_stt and p != C1_18][0]
A18 = Rs1(C1_18.coefficient({t2_st: 4})(s1, 0)); B18 = Rs1(C1_18.coefficient({t2_st: 3})(s1, 0))
C18 = Rs1((C1_18.coefficient({t2_st: 2}) - 2*C1_18.coefficient({t2_st: 4}))(s1, 0))
assert normalize_poly(R_st((A18(s2_st)*(t2_st + 1/t2_st)^2 + B18(s2_st)*(t2_st + 1/t2_st) + C18(s2_st)).numerator())) == C1_18
assert A18 == s1*(s1 - 1)^2 and B18^2 - 4*A18*C18 == 16*s1*(s1 + 1)^4*(s1^2 - s1 + 1)
E_18c1_min, phi_18c1 = certify_rank0_ec(EllipticCurve([0, -1, 0, 1, 0]), "G18_OrbA_C1")
assert int(E_18c1_min.conductor()) == 24 and all(phi_18c1(P)[0] in (0, 1) for P in E_18c1_min.torsion_points() if not P.is_zero())
A2_18 = Rt1(H2_18.coefficient({s2_st: 2})(0, t1)); B2_18 = Rt1(H2_18.coefficient({s2_st: 1})(0, t1)); C2_18 = Rt1(H2_18.coefficient({s2_st: 0})(0, t1))
assert_ratio_is_square(B2_18^2 - 4*A2_18*C2_18, t1^4 + 14*t1^2 + 1, {0, 1, -1}, "G18_OrbA_H2")
E_24_8 = assert_even_quartic_weierstrass_map(QQ(1), QQ(14), QQ(1), "G18_OrbA_H2")
E_24_8_min, phi_24_8 = certify_rank0_ec(E_24_8, "G18_OrbA_H2")
vals_24_8 = {"0", "oo"} | {"oo_or_0" if phi_24_8(P)[0]^2 == 4 else str(2*phi_24_8(P)[1]/(phi_24_8(P)[0]^2 - 4)) for P in E_24_8_min.torsion_points() if not P.is_zero()}
assert vals_24_8 <= {"-1", "0", "1", "oo", "oo_or_0"}
print("  [PASS] G18_OrbA EXCLUDED (Collision + 24a4 + 24a1).")

print("\n[Orbit 6/15 — EXCLUDED] G18_OrbB ((0,1),(1,2)):")
biv, uni = collect_resultant_strict(ef_01, ef_12, h3)
assert len(uni) == 0 and len(biv) == 3
univar_audit.append({"source": "G18_OrbB Res_h", "non_forbidden_univar": [], "status": "PASS_ZERO"})
assert F_stt in biv
P18b_0, P18b_2 = sorted([p for p in biv.keys() if p != F_stt], key=str)
assert normalize_poly(R_st(P18b_0(s2_st, 1/t2_st).numerator())) == P18b_2
R_mt = PolynomialRing(QQ, 2, names="m,t"); mm_18, tt_18 = R_mt.gens()
facs_18mt = [normalize_poly(f) for f, _ in R_mt(P18b_0(4*mm_18^2/(mm_18^2-1)^2, tt_18).numerator()).factor() if f.degree(tt_18) > 0]
assert len(facs_18mt) == 2
E_44_min, phi_44 = certify_rank0_ec(EllipticCurve([0, 1, 0, 3, -1]), "G18_OrbB_44a1")
assert int(E_44_min.conductor()) == 44 and {"oo" if P.is_zero() else str(phi_44(P)[0]) for P in E_44_min.torsion_points()} <= {"1", "oo"}
for fac in facs_18mt:
    At = Rm1(fac.coefficient({tt_18: 2})(m1, 0)); Bt = Rm1(fac.coefficient({tt_18: 1})(m1, 0)); Ct = Rm1(fac.coefficient({tt_18: 0})(m1, 0))
    assert all(r in (0, 1, -1) for r, _ in At.roots())
    dt = Bt^2 - 4*At*Ct
    assert dt == 4*m1^2*(m1^6 + m1^4 + 3*m1^2 - 1) or dt == -4*(m1^6 - 3*m1^4 - m1^2 - 1)
print("  [PASS] G18_OrbB EXCLUDED (Collision + Twin 44a1 rk=0).")

print("\n[Orbit 7/15 — EXCLUDED] G16_OrbA ((1,3),(2,4)):")
biv, uni = collect_resultant_strict(ef_13, ef_24, t3)
assert len(uni) == 0 and len(biv) == 2
univar_audit.append({"source": "G16_OrbA Res_t", "non_forbidden_univar": [], "status": "PASS_ZERO"})
G1_16, G2_16 = sorted(biv.keys(), key=lambda p: p.total_degree())
assert G1_16 == normalize_poly(h2^2*s2 - (s2 + 1)^2)
g2_hu = [normalize_poly(f) for f, _ in R_hu(G2_16(hu, uu^2)).factor()]
assert len(g2_hu) == 2 and normalize_poly(R_hu(g2_hu[0](hu, -uu))) == g2_hu[1]
Au16 = Ru1(g2_hu[0].coefficient({hu: 2})(0, u1)); Bu16 = Ru1(g2_hu[0].coefficient({hu: 1})(0, u1)); Cu16 = Ru1(g2_hu[0].coefficient({hu: 0})(0, u1))
assert_ratio_is_square(Bu16^2 - 4*Au16*Cu16, 2*(u1^2 + 1), {0, 1, -1}, "G16_OrbA_G2")
assert all(r in (0, 1, -1) for r, _ in Au16.roots()) and not QQ(2).is_square()
Ku16 = FractionField(Ru1); Rt16 = PolynomialRing(Ku16, "t"); tu16 = Rt16.gen()
def to_ut(gt):
    dg = lcm([c.denominator() for c in gt.list()])
    return normalize_poly(sum(QQ(cq)*(u_ut^du)*(t_ut^dt) for dt, cu in enumerate(gt.list()) for du, cq in enumerate(Ru1(cu*dg).list())))
gp16 = assert_gcd_jumps(eval_hst_sub(ef_13[0], Ku16(u1+1/u1), Ku16(u1^2), tu16), eval_hst_sub(ef_24[0], Ku16(u1+1/u1), Ku16(u1^2), tu16), set(), "G16_G1+")
gm16 = assert_gcd_jumps(eval_hst_sub(ef_13[0], Ku16(-(u1+1/u1)), Ku16(u1^2), tu16), eval_hst_sub(ef_24[0], Ku16(-(u1+1/u1)), Ku16(u1^2), tu16), set(), "G16_G1-")
P_p16 = to_ut(gp16); assert to_ut(gm16) == normalize_poly(P_p16(-u_ut, t_ut))
R_Xt = PolynomialRing(QQ, 2, names="X,t"); Xv16, tX16 = R_Xt.gens()
Q_Xt16 = 4*(Xv16^4 + tX16^2) + 2*Xv16^2*(tX16 + 1)^2 - Xv16*(Xv16^2 + 1)*(tX16 - 1)^2
assert R_ut(Q_Xt16(u_ut*t_ut, t_ut)) in (P_p16*t_ut, -P_p16*t_ut)
RX16 = PolynomialRing(QQ, "X"); X1_16 = RX16.gen()
AX16 = RX16(Q_Xt16.coefficient({tX16: 2})(X1_16, 0)); BX16 = RX16(Q_Xt16.coefficient({tX16: 1})(X1_16, 0)); CX16 = RX16(Q_Xt16.coefficient({tX16: 0})(X1_16, 0))
assert BX16^2 - 4*AX16*CX16 == 16*X1_16*(X1_16 - 1)^2*(X1_16^2 + 1)^2 and len(AX16.roots()) == 0 and -BX16(1)/(2*AX16(1)) == -1
Rw16 = PolynomialRing(QQ, "w"); w1_16 = Rw16.gen()
t_w16 = (-BX16(w1_16^2) + 4*w1_16*(w1_16^2 - 1)*(w1_16^4 + 1))/(2*AX16(w1_16^2)); u_w16 = w1_16^2/t_w16
assert len((2*w1_16^3 - w1_16^2 + 1).roots()) == 0 and len((w1_16^3 - w1_16 + 2).roots()) == 0
assert 1 + u_w16^2 == (w1_16^2 + 1)^2*(w1_16^4 + 1)/(2*w1_16^3 - w1_16^2 + 1)^2
E_f = assert_even_quartic_weierstrass_map(QQ(1), QQ(0), QQ(1), "G16_OrbA_Fermat")
E_f_min, phi_f = certify_rank0_ec(E_f, "G16_OrbA_Fermat")
assert int(E_f_min.conductor()) == 64 and all(phi_f(P)[0] in (0, 2, -2) for P in E_f_min.torsion_points() if not P.is_zero())
print("  [PASS] G16_OrbA EXCLUDED (sqrt(2) + Fermat 64a1).")

print("\n[Orbit 8/15 — EXCLUDED] G07_OrbA ((0,3),(1,2)):")
biv, uni = collect_resultant_strict(ef_03, ef_12, t3)
assert uni == [normalize_poly(3*h2 + 4)] and len(biv) == 4
f03_m43 = R_st(ef_03[0](QQ(-4)/3, s2_st, t2_st).numerator())
for f12_i in ef_12:
    f12_m43 = R_st(f12_i(QQ(-4)/3, s2_st, t2_st).numerator())
    gm = gcd(f03_m43, f12_m43)
    if gm.total_degree() > 0:
        assert normalize_poly(gm) == normalize_poly(3*t2_st + 1) and (QQ(-4)/3 + 1)/(QQ(-1)/3) - 1 == 0
    else:
        for rs_v, _ in Rs1(R_st(f03_m43.resultant(f12_m43, t2_st))(s1, 0)).roots():
            assert rs_v in (0, 1, -1) or not rs_v.is_square()
univar_audit.append({"source": "G07_OrbA Res_t", "non_forbidden_univar": ["3*h + 4"], "status": "PASS_EXCLUDED_INDIVIDUALLY"})
C0_07, C1_07, C2_07, C3_07 = sorted(biv.keys(), key=lambda p: (p.total_degree(), p.degree(h2)))
assert C0_07 == normalize_poly(h2^2*s2 + (s2 + 1)^2)
Rh07 = PolynomialRing(QQ, "h"); h1_07 = Rh07.gen()
assert normalize_poly(R_hu(((3*hu + 4)*(uu + 1/uu)^2 - hu^3).numerator())) == normalize_poly(R_hu(C1_07(hu, uu^2)))
U1_07 = h1_07^3/(3*h1_07 + 4); f4_07c1 = h1_07*(h1_07 + 1)*(h1_07 - 4)*(3*h1_07 + 4)
assert_ratio_is_square((U1_07 - 4)*h1_07*(h1_07 + 1), f4_07c1, {0, -1, -2, 4}, "G07_C1")
E_07c1, a3_07c1 = assert_quartic_root_weierstrass_map(f4_07c1, QQ(0), "G07_C1")
E_07c1_min, phi_07c1 = certify_rank0_ec(E_07c1, "G07_OrbA_C1")
assert ({"0", "oo"} | {str(a3_07c1/phi_07c1(Q)[0]) for Q in E_07c1_min.torsion_points() if not Q.is_zero() and phi_07c1(Q)[0] != 0}) <= {"-1", "-4/3", "0", "4", "oo"}
assert normalize_poly(R_hu((4*(5*hu - 4)*(uu + 1/uu)^2 - (hu - 4)^3).numerator())) == normalize_poly(R_hu(C2_07(hu, uu^2)))
U2_07 = (h1_07 - 4)^3/(4*(5*h1_07 - 4)); X2_07 = (h1_07^2 + (h1_07 + 1)*U2_07)/h1_07
f4_07c2 = h1_07*(5*h1_07 - 4)*(h1_07^2 + h1_07 - 4)
assert_ratio_is_square(X2_07, f4_07c2, {0, -4}, "G07_C2")
E_07c2, a3_07c2 = assert_quartic_root_weierstrass_map(f4_07c2, QQ(0), "G07_C2")
E_07c2_min, phi_07c2 = certify_rank0_ec(E_07c2, "G07_OrbA_C2")
assert ({"0", "oo"} | {str(a3_07c2/phi_07c2(Q)[0]) for Q in E_07c2_min.torsion_points() if not Q.is_zero() and phi_07c2(Q)[0] != 0}) <= {"0", "4", "4/5", "oo"}
R_hU = PolynomialRing(QQ, 2, names="h,U"); hh07, UU07 = R_hU.gens()
Q0_07 = 3*hh07^6 + 16*hh07^5 + 2*hh07^4*UU07 - 24*hh07^3*UU07 - 13*hh07^2*UU07^2 - 8*hh07*UU07^2 + 4*UU07^3 - 16*UU07^2
assert normalize_poly(R_hu((uu^6*Q0_07(hu, (uu + 1/uu)^2)).numerator())) == normalize_poly(R_hu(C3_07(hu, uu^2)))
R_hy = PolynomialRing(QQ, 2, names="h,y"); hy07, yy07 = R_hy.gens()
F_hy07 = 4*hy07^2*yy07^3 - 13*hy07^2*yy07^2 + 2*hy07^2*yy07 - 8*hy07*yy07^2 + 3*hy07^2 - 24*hy07*yy07 - 16*yy07^2 + 16*hy07
assert Q0_07(hy07, yy07*hy07^2) == hy07^4*F_hy07 and F_hy07(hy07, 1) == -4*(hy07 + 2)^2
Ry07 = PolynomialRing(QQ, "y"); y1_07 = Ry07.gen()
Ay07 = Ry07(F_hy07.coefficient({hy07: 2})(0, y1_07)); By07 = Ry07(F_hy07.coefficient({hy07: 1})(0, y1_07)); Cy07 = Ry07(F_hy07.coefficient({hy07: 0})(0, y1_07))
assert Ay07 == (y1_07 - 3)*(4*y1_07^2 - y1_07 - 1) and By07^2 - 4*Ay07*Cy07 == 256*(y1_07 + 1)*(y1_07 - 1)^4
assert not QQ(3).is_square() and len((4*y1_07^2 - y1_07 - 1).roots()) == 0
for df in (m1^2 - 3, 3*m1^2 - 1, m1^4 - 8*m1^2 - 1, m1^4 + 8*m1^2 - 1): assert len(df.roots()) == 0
y_m07 = (2*m1/(m1^2 - 1))^2; z_m07 = (m1^2 + 1)/(m1^2 - 1)
for sg, bn, f4_c3, am in [(1, "+", m1^4 + 2*m1^2 - 3, {"-1", "1", "oo"}), (-1, "-", -3*m1^4 + 2*m1^2 + 1, {"-1", "0", "1"})]:
    hm = (-By07(y_m07) + sg*16*(y_m07 - 1)^2*z_m07)/(2*Ay07(y_m07))
    assert F_hy07(hm, y_m07) == 0 and len(hm.denominator().roots()) == 0
    assert_ratio_is_square((hm^2 + (hm + 1)*y_m07*hm^2)/hm, f4_c3, {0, 1, -1}, f"G07_C3_{bn}")
    E3, a3_3 = assert_quartic_root_weierstrass_map(f4_c3, QQ(1), f"G07_C3_{bn}")
    E3_min, phi3 = certify_rank0_ec(E3, f"G07_OrbA_C3_{bn}")
    assert ({"1"} | {"oo" if phi3(Q)[0] == 0 else str(1 + a3_3/phi3(Q)[0]) for Q in E3_min.torsion_points() if not Q.is_zero()}) <= am
print("  [PASS] G07_OrbA EXCLUDED (3h+4 + Real + 80a1 + 17a4 + 24a4 x2).")

print("\n[Orbit 9/15 — EXCLUDED] G11_OrbA ((1,3),(1,2)):")
biv, uni = collect_resultant_strict(ef_13, ef_12, t3)
assert len(uni) == 0 and len(biv) == 4
univar_audit.append({"source": "G11_OrbA Res_t", "non_forbidden_univar": [], "status": "PASS_ZERO"})
(C0_11, _), (C1_11, (f1_11c1, f2_11c1)), (C2_11, (f1_11c2, f2_11c2)), (C3_11, _) = sorted(biv.items(), key=lambda x: (x[0].total_degree(), x[0].degree(h2)))
assert C0_11 == normalize_poly(h2^2*s2 + (s2 + 1)^2)
R_Zs = PolynomialRing(QQ, 2, names="Z,s"); Zv, sv_z = R_Zs.gens()
RZ11 = PolynomialRing(QQ, "Z"); Z1_11 = RZ11.gen(); KZ11 = FractionField(RZ11)
F1_11 = [normalize_poly(f) for f, _ in R_Zs(C1_11(Zv*(sv_z+1)/sv_z, sv_z).numerator()).factor() if normalize_poly(f) not in {normalize_poly(Zv), normalize_poly(sv_z), normalize_poly(sv_z+1)}][0]
assert F1_11 == normalize_poly((3*Zv - 1)*sv_z - Zv^2*(Zv - 3)) and F1_11(QQ(1)/3, sv_z) != 0
s_Z11 = KZ11(Z1_11^2*(Z1_11 - 3))/KZ11(3*Z1_11 - 1); h_Z11 = KZ11((Z1_11 - 1)^3)/KZ11(Z1_11*(Z1_11 - 3))
RtZ11 = PolynomialRing(KZ11, "t"); tZ11 = RtZ11.gen()
gt11_1 = assert_gcd_jumps(eval_hst_sub(f1_11c1, h_Z11, s_Z11, tZ11), eval_hst_sub(f2_11c1, h_Z11, s_Z11, tZ11), {0, 1, -1}, "G11_C1")
t_Z11 = -gt11_1[0]/gt11_1[1]; assert t_Z11 == 1/Z1_11
f4_11c1 = 3*Z1_11^4 - 19*Z1_11^3 + 36*Z1_11^2 - 19*Z1_11 + 3
assert_ratio_is_square(s_Z11*t_Z11*(s_Z11*t_Z11 + 1)*(t_Z11 + s_Z11), f4_11c1, {0, 1, -1, 3}, "G11_C1")
Rv11 = PolynomialRing(QQ, "v"); v1_11 = Rv11.gen()
g_ev11 = Rv11(((1 - v1_11)^4*f4_11c1((1 + v1_11)/(1 - v1_11))).numerator())
a4_11, a2_11 = QQ(g_ev11[4]), QQ(g_ev11[2])
E_11c1 = assert_even_quartic_weierstrass_map(a4_11, a2_11, QQ(2), "G11_C1")
E_11c1_min, phi_11c1 = certify_rank0_ec(E_11c1, "G11_OrbA_C1")
assert ({"-1", "1"} | {"oo" if 4*phi_11c1(Q)[1]/(phi_11c1(Q)[0]^2 - 16*a4_11) == 1 else str((1 + 4*phi_11c1(Q)[1]/(phi_11c1(Q)[0]^2 - 16*a4_11))/(1 - 4*phi_11c1(Q)[1]/(phi_11c1(Q)[0]^2 - 16*a4_11))) for Q in E_11c1_min.torsion_points() if not Q.is_zero() and phi_11c1(Q)[0]^2 != 16*a4_11}) <= {"-1", "0", "1", "1/3", "3", "oo"}

F2_11 = [normalize_poly(f) for f, _ in R_Zs(C2_11(Zv*(sv_z+1)/sv_z, sv_z).numerator()).factor() if normalize_poly(f) not in {normalize_poly(Zv), normalize_poly(sv_z), normalize_poly(sv_z+1)}][0]
AZ11 = RZ11(F2_11.coefficient({sv_z: 2})(Z1_11, 0)); BZ11 = RZ11(F2_11.coefficient({sv_z: 1})(Z1_11, 0))
assert all(not rs.is_square() for rs, _ in Rs1(F2_11(QQ(1)/15, s1)).roots()) and len((3*Z1_11^2 - 26*Z1_11 + 3).roots()) == 0
Ku11 = FractionField(Ru1); Z_u11 = (2*u1 - 14)/(u1^2 - 1); y_u11 = 1 - u1*Z_u11
s_u11 = (-BZ11(Z_u11) + (3*Z1_11^2 - 26*Z1_11 + 3)(Z_u11)*y_u11)/(2*AZ11(Z_u11))
assert F2_11(Z_u11, s_u11) == 0 and s_u11 == -QQ(3)/4*(u1 - QQ(1)/3)*(u1 - 7)^2/((u1 - 11)*(u1 - 1)^2)
h_u11 = Z_u11*(s_u11 + 1)/s_u11; Rtu11 = PolynomialRing(Ku11, "t"); tu11 = Rtu11.gen()
gt11_2 = assert_gcd_jumps(eval_hst_sub(f1_11c2, h_u11, s_u11, tu11), eval_hst_sub(f2_11c2, h_u11, s_u11, tu11), {3, 7, -5}, "G11_C2")
t_u11 = -gt11_2[0]/gt11_2[1]
u_m11 = (11*m1^2 + 1)/(m1^2 + 3)
assert_ratio_is_square((1 + s_u11)(u_m11), (m1^2 + 1)*(m1^4 + 14*m1^2 + 1), {0, 1, -1}, "G11_C2_1+s")
assert_ratio_is_square((t_u11*(s_u11*t_u11 + 1)*(t_u11 + s_u11))(u_m11), 3*(3*m1^2 + 1)*(m1^2 + 3)*(m1^4 + 14*m1^2 + 1), {0, 1, -1}, "G11_C2_zd")
for pm in (1, 3, 5, 7):
    for qm in (1, 3, 5, 7): assert (6*(3*pm^2 + qm^2)*(pm^2 + 3*qm^2)) % 64 == 32
E_11c2_d1_min, phi_11c2_d1 = certify_rank0_ec(assert_even_quartic_weierstrass_map(QQ(1), QQ(14), QQ(1), "G11_C2_d1"), "G11_OrbA_C2_d1")
assert ({"0", "oo"} | {"oo_or_0" if phi_11c2_d1(Q)[0]^2 == 4 else str(2*phi_11c2_d1(Q)[1]/(phi_11c2_d1(Q)[0]^2 - 4)) for Q in E_11c2_d1_min.torsion_points() if not Q.is_zero()}) <= {"0", "1", "-1", "oo", "oo_or_0"}
assert not QQ(2).is_square()

F3_11 = [normalize_poly(f) for f, _ in R_Zs(C3_11(Zv*(sv_z+1)/sv_z, sv_z).numerator()).factor() if normalize_poly(f) not in {normalize_poly(Zv), normalize_poly(sv_z), normalize_poly(sv_z+1)}][0]
assert R_Zs(F3_11(1/Zv, 1/sv_z).numerator()) % F3_11 == 0
R_pxy = PolynomialRing(QQ, 3, names="p,X,Y"); pp_q, XX_q, YY_q = R_pxy.gens()
Ze_q = (XX_q*(pp_q + 1) + YY_q*(pp_q - 1))/2; se_q = (XX_q*(pp_q + 1) - YY_q*(pp_q - 1))/2
relp_q = XX_q^2*(pp_q + 1)^2 - YY_q^2*(pp_q - 1)^2 - 4*pp_q
R_xy = PolynomialRing(QQ, 2, names="X,Y"); Xv_q, Yv_q = R_xy.gens()
TRIV_XY = {normalize_poly(Xv_q - Yv_q), normalize_poly(Xv_q + Yv_q), normalize_poly(Xv_q), normalize_poly(Yv_q)}
q11_nt = []
for fac, _ in R_xy(R_pxy(F3_11(Ze_q, se_q).numerator()).resultant(relp_q, pp_q)(0, Xv_q, Yv_q)).factor():
    fn = normalize_poly(fac)
    if fn in TRIV_XY: continue
    if fn.degree(Xv_q) == 0 or fn.degree(Yv_q) == 0:
        assert fn in {normalize_poly(Xv_q-1), normalize_poly(Xv_q+1), normalize_poly(Yv_q-1), normalize_poly(Yv_q+1)}
    else: q11_nt.append(fn)
assert len(q11_nt) == 1; Q_XY_11 = q11_nt[0]
R_xyz = PolynomialRing(QQ, 3, names="X,Y,Z"); X3_q, Y3_q, Z3_q = R_xyz.gens()
Q_hom_11 = sum(QQ(c)*(X3_q^ex)*(Y3_q^ey)*(Z3_q^(8 - ex - ey)) for (ex, ey), c in Q_XY_11.dict().items())
Xp11, Yp11, Zp11 = ProjectiveSpace(R_xyz).curve(Q_hom_11).rational_parameterization().defining_polynomials()
Rr11 = PolynomialRing(QQ, "r"); r1_11 = Rr11.gen()
P_br11 = (Rr11(Xp11(r1_11, 1)) - Rr11(Zp11(r1_11, 1)))*(Rr11(Xp11(r1_11, 1)) + Rr11(Zp11(r1_11, 1)))*(Rr11(Yp11(r1_11, 1)) - Rr11(Zp11(r1_11, 1)))*(Rr11(Yp11(r1_11, 1)) + Rr11(Zp11(r1_11, 1)))
sqd11 = P_br11.squarefree_decomposition(); f_odd11 = Rr11(1); even_r11 = []
for qf, mult in sqd11:
    if mult % 2 == 1: f_odd11 *= qf
    else: even_r11.extend(QQ(rv) for rv, _ in qf.roots())
u_b = QQ(sqd11.unit()); c_sf = QQ(1)
for pr, ex in ZZ(u_b.numerator()).factor(limit=10^7):
    if ex % 2 == 1: c_sf *= pr
for pr, ex in ZZ(u_b.denominator()).factor(limit=10^7):
    if ex % 2 == 1: c_sf *= pr
f_ker11 = c_sf*f_odd11; dl11 = lcm([QQ(c).denominator() for c in f_ker11.list()]); f_ker11 *= dl11^2
g11 = gcd([ZZ(c) for c in f_ker11.list()]); f_ker11 = (f_ker11/(prod(pr^(ex//2) for pr, ex in g11.factor(limit=10^7))^2)).change_ring(QQ)
r0_11 = QQ(f_ker11.roots()[0][0])
E_11c3, a3_11 = assert_quartic_root_weierstrass_map(f_ker11, r0_11, "G11_C3")
E_11c3_min, phi_11c3 = certify_rank0_ec(E_11c3, "G11_OrbA_C3")
st11 = [(QQ(1), QQ(0))] + [(rv, QQ(1)) for rv in even_r11] + [(r0_11, QQ(1)) if P.is_zero() else ((QQ(1), QQ(0)) if phi_11c3(P)[0] == 0 else (r0_11 + a3_11/phi_11c3(P)[0], QQ(1))) for P in E_11c3_min.torsion_points()]
Rp1 = PolynomialRing(QQ, "p"); p1 = Rp1.gen()
for sp_v, tp_v in dict.fromkeys(st11):
    zv_p = QQ(Zp11(sp_v, tp_v))
    if zv_p == 0: continue
    xq, yq = QQ(Xp11(sp_v, tp_v))/zv_p, QQ(Yp11(sp_v, tp_v))/zv_p
    rel_pq = xq^2*(p1 + 1)^2 - yq^2*(p1 - 1)^2 - 4*p1
    if rel_pq != 0 and rel_pq.degree() > 0:
        for pv, _ in rel_pq.roots():
            assert (xq*(pv+1) - yq*(pv-1))/2 in (0, 1, -1) or (xq*(pv+1) + yq*(pv-1))/2 == 0
I_s11 = R_xy.ideal([Q_XY_11, Q_XY_11.derivative(Xv_q), Q_XY_11.derivative(Yv_q)]).radical()
RX1_gb = PolynomialRing(QQ, "X"); RY1_gb = PolynomialRing(QQ, "Y")
xs_s11 = [rx for rx, _ in RX1_gb(I_s11.elimination_ideal(Yv_q).gens()[0](RX1_gb.gen(), 0)).roots()]
ys_s11 = [ry for ry, _ in RY1_gb(I_s11.elimination_ideal(Xv_q).gens()[0](0, RY1_gb.gen())).roots()]
rat_sings_11 = [(rx, ry) for rx in xs_s11 for ry in ys_s11 if Q_XY_11(rx, ry) == 0 and Q_XY_11.derivative(Xv_q)(rx, ry) == 0 and Q_XY_11.derivative(Yv_q)(rx, ry) == 0]
assert set(rat_sings_11) <= {(0, 0), (1, 1), (-1, -1)}
for enl, ep, to_p in [
    ("Z=s", Rs1(F3_11(s1, s1)), lambda r: (r, r)), ("Z=-s", Rs1(F3_11(-s1, s1)), lambda r: (-r, r)),
    ("Z=1", Rs1(F3_11(1, s1)), lambda r: (QQ(1), r)), ("Z=-1", Rs1(F3_11(-1, s1)), lambda r: (QQ(-1), r)),
    ("s=1", RZ11(F3_11(Z1_11, 1)), lambda r: (r, QQ(1))), ("s=-1", RZ11(F3_11(Z1_11, -1)), lambda r: (r, QQ(-1))),
    ("Zs=1", Rs1(F3_11(1/s1, s1).numerator()), lambda r: (QQ(1)/r if r != 0 else QQ(0), r)),
    ("Zs=-1", Rs1(F3_11(-1/s1, s1).numerator()), lambda r: (QQ(-1)/r if r != 0 else QQ(0), r)),
    ("Z=0", Rs1(F3_11(0, s1)), lambda r: (QQ(0), r)), ("s=0", RZ11(F3_11(Z1_11, 0)), lambda r: (r, QQ(0))),
]:
    assert ep != 0
    for rv, _ in ep.roots():
        Zv_e, sv_e = to_p(rv)
        assert (Zv_e == 0) if enl == "Z=0" else (sv_e in (0, 1, -1) or Zv_e == 0)
print("  [PASS] G11_OrbA EXCLUDED (Real + 80a3 + 24a1 + 48a3).")

print("\n[Orbit 10/15 — EXCLUDED] G15_OrbA ((1,3),(2,5)):")
biv, uni = collect_resultant_strict(ef_13, ef_25, t3)
assert len(uni) == 0 and len(biv) == 2
univar_audit.append({"source": "G15_OrbA Res_t", "non_forbidden_univar": [], "status": "PASS_ZERO"})
G3_15, G4_15 = sorted(biv.keys(), key=lambda p: p.total_degree())
assert normalize_poly(R_hu(((hu + 2)^2 + (uu - 1/uu)^2).numerator())) == normalize_poly(R_hu(G3_15(hu, uu^2)))
g_15_st = gcd(R_st(R_hst(G4_15(h3, s3)).resultant(ef_13[0], h3)(0, s2_st, t2_st)), R_st(R_hst(G4_15(h3, s3)).resultant(ef_25[0], h3)(0, s2_st, t2_st)))
hb_f = [normalize_poly(f) for f, _ in g_15_st.factor() if normalize_poly(f) not in FORBIDDEN_ST]
assert len(hb_f) == 1 and hb_f[0].degree(s2_st) > 0 and hb_f[0].degree(t2_st) > 0
HB_15 = hb_f[0]
q15_nt = []
for fac, _ in R_xy(R_pxy(HB_15(Ze_q, se_q).numerator()).resultant(relp_q, pp_q)(0, Xv_q, Yv_q)).factor():
    fn = normalize_poly(fac)
    if fn in TRIV_XY: continue
    if fn.degree(Xv_q) == 0 or fn.degree(Yv_q) == 0:
        assert fn in {normalize_poly(Xv_q-1), normalize_poly(Xv_q+1), normalize_poly(Yv_q-1), normalize_poly(Yv_q+1)}
    else: q15_nt.append(fn)
assert len(q15_nt) == 1; Q1_15 = q15_nt[0]
Q1_hom = sum(QQ(c)*(X3_q^ex)*(Y3_q^ey)*(Z3_q^(7 - ex - ey)) for (ex, ey), c in Q1_15.dict().items())
R_xy_inf = PolynomialRing(QQ, 2, names="X,Y")
assert normalize_poly(R_xy_inf(Q1_hom(R_xy_inf.gen(0), R_xy_inf.gen(1), 0))) == normalize_poly((R_xy_inf.gen(0)-R_xy_inf.gen(1))^3*R_xy_inf.gen(0)^4)
def apply_cremona(F_hom, triple):
    M_mat = matrix(QQ, [list(pt) for pt in triple]).transpose(); assert M_mat.det() != 0
    inv_f = [M_mat[i, 0]*Y3_q*Z3_q + M_mat[i, 1]*Z3_q*X3_q + M_mat[i, 2]*X3_q*Y3_q for i in range(3)]
    sub_F = F_hom(inv_f[0], inv_f[1], inv_f[2])
    for gv in (X3_q, Y3_q, Z3_q):
        while sub_F % gv == 0: sub_F //= gv
    return normalize_poly(sub_F), inv_f
def norm_proj(pt):
    v = [QQ(c) for c in pt]
    for c in v:
        if c != 0: return tuple(x/c for x in v)
    return None
def eval_inv_tracked(pt3, inv_list):
    cur = [QQ(c) for c in pt3]
    for k in range(len(inv_list) - 1, -1, -1):
        nxt = [QQ(f(cur[0], cur[1], cur[2])) for f in inv_list[k]]
        if nxt == [0, 0, 0]:
            assert norm_proj(cur) in {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
            return None
        cur = nxt
    return tuple(cur)
def assert_Q1_degen(pt3):
    assert pt3 is not None
    if pt3[2] == 0:
        assert pt3[0] == pt3[1] or pt3[0] == 0; return
    xq, yq = QQ(pt3[0])/QQ(pt3[2]), QQ(pt3[1])/QQ(pt3[2])
    rel_pq = xq^2*(p1 + 1)^2 - yq^2*(p1 - 1)^2 - 4*p1
    if rel_pq != 0 and rel_pq.degree() > 0:
        for pv, _ in rel_pq.roots():
            sv_s, tv_s = (xq*(pv+1)+yq*(pv-1))/2, (xq*(pv+1)-yq*(pv-1))/2
            assert sv_s in (0, 1, -1) or tv_s in (0, 1, -1) or sv_s+tv_s == 0 or sv_s*tv_s+1 == 0
triples_15 = [[(0, 1, 0), (1, 1, 0), (1, -1, 1)], [(1, 0, 0), (QQ(1)/4, QQ(-1)/4, 1), (QQ(1)/4, QQ(-1)/2, 1)], [(12, -1, 1), (0, QQ(-3)/2, 1), (1, 0, 0)]]
cur_F = Q1_hom; inv_ch = []; Rt_l = PolynomialRing(QQ, "u"); ul15 = Rt_l.gen()
for trp in triples_15:
    for bpt in trp:
        qp = eval_inv_tracked(bpt, inv_ch)
        if qp is not None: assert_Q1_degen(qp)
    for ip, jp in ((0, 1), (1, 2), (2, 0)):
        Pa, Pb = trp[ip], trp[jp]
        lp = Rt_l(cur_F(Pa[0]+ul15*Pb[0], Pa[1]+ul15*Pb[1], Pa[2]+ul15*Pb[2]))
        assert lp != 0
        for ruv, _ in lp.roots():
            if ruv == 0: continue
            qp = eval_inv_tracked((Pa[0]+ruv*Pb[0], Pa[1]+ruv*Pb[1], Pa[2]+ruv*Pb[2]), inv_ch)
            if qp is not None: assert_Q1_degen(qp)
    cur_F, inf = apply_cremona(cur_F, trp); inv_ch.append(inf)
assert cur_F.total_degree() == 3 and ProjectiveSpace(R_xyz).curve(cur_F).is_smooth()
E15_r = EllipticCurve_from_cubic(cur_F, (1, 0, 0), morphism=True)
E15_min, phi15 = certify_rank0_ec(E15_r.codomain(), "G15_OrbA_F_red")
for P in E15_min.torsion_points():
    cp = E15_r.inverse()(phi15(P)); qp = eval_inv_tracked((cp[0], cp[1], cp[2]), inv_ch)
    if qp is not None: assert_Q1_degen(qp)
I_s15 = R_xy.ideal([Q1_15, Q1_15.derivative(Xv_q), Q1_15.derivative(Yv_q)]).radical()
xs15 = [rx for rx, _ in RX1_gb(I_s15.elimination_ideal(Yv_q).gens()[0](RX1_gb.gen(), 0)).roots()]
ys15 = [ry for ry, _ in RY1_gb(I_s15.elimination_ideal(Xv_q).gens()[0](0, RY1_gb.gen())).roots()]
aff_sings_15 = [(rx, ry) for rx in xs15 for ry in ys15 if Q1_15(rx, ry) == 0 and Q1_15.derivative(Xv_q)(rx, ry) == 0 and Q1_15.derivative(Yv_q)(rx, ry) == 0]
for sx_i, sy_i in aff_sings_15: assert_Q1_degen((sx_i, sy_i, 1))
for enl, ep, to_st in [
    ("s=t", Rs1(HB_15(s1, s1)), lambda r: (r, r)), ("s=-t", Rs1(HB_15(s1, -s1)), lambda r: (r, -r)),
    ("s=1", Rt1(HB_15(1, t1)), lambda r: (QQ(1), r)), ("s=-1", Rt1(HB_15(-1, t1)), lambda r: (QQ(-1), r)),
    ("t=1", Rs1(HB_15(s1, 1)), lambda r: (r, QQ(1))), ("t=-1", Rs1(HB_15(s1, -1)), lambda r: (r, QQ(-1))),
    ("st=1", Rs1(HB_15(s1, 1/s1).numerator()), lambda r: (r, QQ(1)/r if r != 0 else QQ(0))),
    ("st=-1", Rs1(HB_15(s1, -1/s1).numerator()), lambda r: (r, QQ(-1)/r if r != 0 else QQ(0))),
    ("s=0", Rt1(HB_15(0, t1)), lambda r: (QQ(0), r)), ("t=0", Rs1(HB_15(s1, 0)), lambda r: (r, QQ(0))),
]:
    assert ep != 0
    for rv, _ in ep.roots():
        sv_e, tv_e = to_st(rv)
        assert sv_e in (0, 1, -1) or tv_e in (0, 1, -1) or sv_e+tv_e == 0 or sv_e*tv_e+1 == 0
print("  [PASS] G15_OrbA EXCLUDED (Real + 3-step Cremona 48a3).")


# ============================================================================
# [Orbits 11..15 — EXCLUDED] Phase 26..28 Closures + D2/D3/D4 Sealed
# ============================================================================
p11_15_res = certify_orbits_11_to_15({
    "ef_03": ef_03, "ef_13": ef_13, "ef_14": ef_14,
    "ef_02": ef_02, "ef_01": ef_01, "ef_15": ef_15,
    "h3": h3, "R_st": R_st, "s2_st": s2_st, "t2_st": t2_st,
    "FORBIDDEN_ST": FORBIDDEN_ST,
    "normalize_poly": normalize_poly,
    "certify_rank0_ec": certify_rank0_ec,
    "univar_audit": univar_audit,
})


# ============================================================================
# DETERMINISTIC SUMMARY JSON (ZERO ENVIRONMENT-DEPENDENT FIELDS)
# ============================================================================
NS = "RationalDiophantine.C4FiveEdge"

def pref(names):
    return [f"{NS}.{n}" for n in names]

foundations_lean = pref([
    "cert0_c3_free_quartic_double_root",
    "cert0_R5_quadratic_in_Y",
    "lemma1_zero_sq_disc_zero",
    "lemma1_L_ne_zero",
    "lemma1_R5_bilinear_M",
    "lemma1_det_M_factorization",
    "lemma1_pivot_s_equiv",
    "lemma1_pivot_kernel_vec",
    "lemma1_c4_iff_F",
    "lemma1_c4_forbidden_s_plus_t",
    "lemma1_c4_forbidden_st_plus_1",
    "lemma1_star_K3_identity",
    "star_K3_zero_sq_b_inv_a",
    "star_K3_a_eq_zero",
])

orbits_summary = [
    {
        "id": "G05_OrbA", "graph": "G05", "edges": ["(1,3)", "(2,3)"], "status": "EXCLUDED",
        "components": 1, "elliptic_curves": [], "qc_results": None,
        "method": "sqrt(6) obstruction on both branches (unconditional, 0 EC rank)",
        "lean_theorems": pref([
            "six_not_rat_sq", "g05_pos_num6_ne_zero", "g05_neg_num6_ne_zero",
            "g05_pos_branch_prod_eq_six_sq", "g05_neg_branch_prod_eq_six_sq",
            "g05_pos_branch_no_nondegenerate", "g05_neg_branch_no_nondegenerate",
        ]),
    },
    {
        "id": "G05_OrbB", "graph": "G05", "edges": ["(0,3)", "(1,3)"], "status": "EXCLUDED",
        "components": 1, "elliptic_curves": [], "qc_results": None,
        "method": "Hilbert-90 + symbolic 2-adic valuation obstruction across all r in Q_2 (unconditional, 0 EC rank)",
        "lean_theorems": pref([
            "g05_orbB_split_identity", "g05_orbB_disc_identity", "g05_orbB_hilbert90_identity",
            "g05_orbB_w_param_identity", "g05_orbB_v2_ge1_not_sq", "g05_orbB_v2_neg1_not_sq",
        ]),
    },
    {
        "id": "G17_OrbA", "graph": "G17", "edges": ["(1,3)", "(1,4)"], "status": "EXCLUDED",
        "components": 1, "elliptic_curves": ["20a1"], "qc_results": None,
        "method": "Elliptic curve 20a1 (rk=0, #E(Q)=6)",
        "lean_theorems": pref(["g17_orbA_birational_20a1", "g17_orbA_torsion_degeneracy"]),
    },
    {
        "id": "G17_OrbB", "graph": "G17", "edges": ["(0,3)", "(0,4)"], "status": "EXCLUDED",
        "components": 2, "elliptic_curves": [], "qc_results": None,
        "method": "HS#0: X=-1 (Real); HS#1: sqrt(2) obstruction (unconditional, 0 EC rank)",
        "lean_theorems": pref(["g17_orbB_HS0_real_obstruction", "g17_orbB_HS1_identity", "g17_orbB_HS1_no_rational_solution"]),
    },
    {
        "id": "G18_OrbA", "graph": "G18", "edges": ["(0,1)", "(0,2)"], "status": "EXCLUDED",
        "components": 3, "elliptic_curves": ["24a4", "24a1"], "qc_results": None,
        "method": "Collision + 24a4 (rk=0, #tors=4) + 24a1 (rk=0, #tors=8)",
        "lean_theorems": pref([
            "g18_comp0_collision_identity", "g18_orbA_C1_birational_24a4",
            "g18_H2_g11_C2_birational_24a1", "g18_H2_g11_C2_torsion_degeneracy",
        ]),
    },
    {
        "id": "G18_OrbB", "graph": "G18", "edges": ["(0,1)", "(1,2)"], "status": "EXCLUDED",
        "components": 3, "elliptic_curves": ["44a1"], "qc_results": None,
        "method": "Collision + twin Pythagorean lifts -> 44a1 (rk=0, #tors=3)",
        "lean_theorems": pref([
            "g18_comp0_collision_identity", "g18_orbB_twin_symmetry", "g18_orbB_pyth_split_identity",
            "g18_orbB_lift0_birational_44a1", "g18_orbB_lift1_birational_44a1", "g18_orbB_44a1_torsion_degeneracy",
        ]),
    },
    {
        "id": "G16_OrbA", "graph": "G16", "edges": ["(1,3)", "(2,4)"], "status": "EXCLUDED",
        "components": 2, "elliptic_curves": ["64a1"], "qc_results": None,
        "method": "sqrt(2) + Fermat w^4+1=Y^2 (64a1 rk=0; unconditional descent in Lean 4)",
        "lean_theorems": pref([
            "g16_G2_factorization", "g16_G2_Fm_symm", "g16_G2_y_quad_ne_zero",
            "g16_G2_r_quad_minus_ne_zero", "g16_G2_r_quad_plus_ne_zero", "g16_G2_one_add_sq_identity",
            "g16_G2_Fp_no_rational_solution", "g16_G2_full_no_rational_solution",
            "g16_G1_Pm_symm", "g16_G1_Q_Xt_eq_t_P_plus", "g16_G1_disc_X",
            "g16_G1_A_ne_zero", "g16_G1_denom2_ne_zero", "g16_G1_denom1_ne_zero",
            "g16_G1_one_add_u_sq_identity", "fermat_fourth_sum_nat",
            "fermat_fourth_add_one_eq_sq", "g16_G1_no_nondegenerate",
        ]),
    },
    {
        "id": "G07_OrbA", "graph": "G07", "edges": ["(0,3)", "(1,2)"], "status": "EXCLUDED",
        "components": 4, "elliptic_curves": ["80a1", "17a4", "24a4"], "qc_results": None,
        "method": "Univar 3h+4=0 + Real + 80a1 + 17a4 + 24a4 (+/-)",
        "lean_theorems": pref([
            "three_not_rat_sq", "g07_g11_comp0_real_obstruction", "g07_univar_3h_plus_4_degeneracy",
            "g07_comp1_birational_80a1", "g07_comp1_torsion_degeneracy",
            "g07_comp2_birational_17a4", "g07_comp2_torsion_degeneracy",
            "g07_comp3_actual_denoms_ne_zero", "g07_comp3_pos_birational_24a4",
            "g07_comp3_neg_birational_24a4", "g07_comp3_torsion_degeneracy",
        ]),
    },
    {
        "id": "G11_OrbA", "graph": "G11", "edges": ["(1,3)", "(1,2)"], "status": "EXCLUDED",
        "components": 4, "elliptic_curves": ["80a3", "24a1", "48a3"], "qc_results": None,
        "method": "Real + 80a3 + 2-descent 24a1/mod64 + quotient 48a3 + Groebner sings + 10 exc lines",
        "lean_theorems": pref([
            "g07_g11_comp0_real_obstruction", "g11_comp1_birational_80a3", "g11_comp1_torsion_degeneracy",
            "g11_comp2_mod64_obstruction", "g11_comp2_d2_not_square",
            "g18_H2_g11_C2_birational_24a1", "g18_H2_g11_C2_torsion_degeneracy",
        ]),
    },
    {
        "id": "G15_OrbA", "graph": "G15", "edges": ["(1,3)", "(2,5)"], "status": "EXCLUDED",
        "components": 2, "elliptic_curves": ["48a3"], "qc_results": None,
        "method": "Real + 3-step Cremona + 48a3 (rk=0, #tors=8)",
        "lean_theorems": pref(["g15_G3_real_obstruction", "g15_F_red_morphism_identity"]),
    },
    {
        "id": "G07_OrbB", "graph": "G07", "edges": ["(1,3)", "(0,2)"], "status": "EXCLUDED",
        "components": 3, "elliptic_curves": ["58a1", "232a1", "106b1", "53a1", "30a1"],
        "qc_results": {"C_s": p11_15_res["qc_results"]["C_s"]["primes"], "C2": p11_15_res["qc_results"]["C2"]["primes"]},
        "method": "ST#0: C_s Bianchi QC+MWS (p=5,7,11); ST#1: C2 Bianchi QC+MWS (p=13,17,19); ST#2: 30a1 rk=0 + Q_3/Q_5 ball-tree",
        "lean_theorems": pref([
            "cs_morphism_to_58a1", "cs_morphism_to_232a1", "cs_known_12_pts_on_curve", "cs_s_G11B_inv_s_G07_on_58a1",
            "c2_morphism_to_106b1", "c2_morphism_to_53a1", "c2_known_12_pts_on_curve",
            "e30a1_six_torsion_pts", "e30a1_norm_sE_identity",
        ]),
    },
    {
        "id": "G11_OrbB", "graph": "G11", "edges": ["(0,3)", "(0,1)"], "status": "EXCLUDED",
        "components": 3, "elliptic_curves": ["58a1", "232a1", "30a1", "106b1", "53a1"],
        "qc_results": {"C_s": p11_15_res["qc_results"]["C_s"]["primes"], "C2": p11_15_res["qc_results"]["C2"]["primes"]},
        "method": "ST#0: C_s (s_G11B=1/s_G07) QC+MWS; ST#1: 30a1 rk=0 + Q_3/Q_5 ball-tree; ST#2: C2 QC+MWS",
        "lean_theorems": pref([
            "cs_morphism_to_58a1", "cs_morphism_to_232a1", "cs_known_12_pts_on_curve", "cs_s_G11B_inv_s_G07_on_58a1",
            "e30a1_six_torsion_pts", "e30a1_norm_sE_identity",
            "c2_morphism_to_106b1", "c2_morphism_to_53a1", "c2_known_12_pts_on_curve",
        ]),
    },
    {
        "id": "G11_OrbC", "graph": "G11", "edges": ["(1,3)", "(0,1)"], "status": "EXCLUDED",
        "components": 3, "elliptic_curves": ["58a1", "232a1", "30a1", "106b1", "53a1"],
        "qc_results": {"C_s": p11_15_res["qc_results"]["C_s"]["primes"], "C2": p11_15_res["qc_results"]["C2"]["primes"]},
        "method": "ST#0: C_s (s->1/s) QC+MWS; ST#1: 30a1 rk=0 + Q_3/Q_5 ball-tree; ST#2: C2 (s->1/s) QC+MWS",
        "lean_theorems": pref([
            "cs_morphism_to_58a1", "cs_morphism_to_232a1", "cs_known_12_pts_on_curve", "cs_s_G11B_inv_s_G07_on_58a1",
            "e30a1_six_torsion_pts", "e30a1_norm_sE_identity",
            "c2_morphism_to_106b1", "c2_morphism_to_53a1", "c2_known_12_pts_on_curve",
        ]),
    },
    {
        "id": "G16_OrbB", "graph": "G16", "edges": ["(0,3)", "(1,4)"], "status": "EXCLUDED",
        "components": 1, "elliptic_curves": ["26a3"], "qc_results": None,
        "method": "C3: s=1/(w^2-1) twin -> Q2 -> 26a3 (rk=0, #tors=3, D2 sealed M_{f,z}=32*M_f), exact 9-pt Groebner preimage",
        "lean_theorems": pref([
            "c3_Q2_morphism_to_26a3", "c3_Q2_26a3_poles_3_pts",
            "c3_Q2_26a3_torsion_zero_6_pts", "c3_Q2_26a3_torsion_preimage_9_pts",
        ]),
    },
    {
        "id": "G15_OrbB", "graph": "G15", "edges": ["(0,3)", "(1,5)"], "status": "EXCLUDED",
        "components": 2, "elliptic_curves": ["30a1", "11a3", "14a4"], "qc_results": None,
        "method": "ST#0: 30a1 rk=0 + Q_3/Q_5 ball-tree; ST#1: C4 F_{3,3} -> 11a3 (#5) & 14a4 (#6) 0-bp quotients -> identical 10 pts",
        "lean_theorems": pref([
            "e30a1_six_torsion_pts", "e30a1_norm_sE_identity",
            "c4_sigma2_invol_and_preserves_F33", "c4_sigma3_invol_and_preserves_F33",
            "c4_quotient_morphism_to_11a3", "c4_quotient_morphism_to_14a4",
            "c4_ten_known_pts_on_F33_and_torsion",
        ]),
    },
]

assert all(o["status"] == "EXCLUDED" for o in orbits_summary)
assert len(orbits_summary) == 15

deterministic_summary = {
    "theorem": "C_4 <= G(A) => |E(G(A))| <= 5",
    "status": "PROVEN_ZERO_HOLE",
    "graphs_total": 7,
    "graphs_excluded": ["G05", "G07", "G11", "G15", "G16", "G17", "G18"],
    "orbits_total": 15,
    "orbits_excluded": 15,
    "cert0_fixed21_pairs": 21,
    "cert0_multi27_pairs": 27,
    "defects_sealed": ["D1", "D2", "D3", "D4"],
    "foundations_lean_theorems": foundations_lean,
    "orbits": orbits_summary,
    "elliptic_curves_rank0_certified": ec_rank0_records,
    "distinct_rank0_labels": sorted({r["cremona_label"] for r in ec_rank0_records}),
    "bianchi_qc_mws": p11_15_res["qc_results"],
    "e30a1_local_obstructions": p11_15_res["e30a1_local_obstructions"],
    "c3_26a3_summary": p11_15_res["c3_26a3"],
    "c4_11a3_14a4_summary": p11_15_res["c4_11a3_14a4"],
    "univar_factor_audit": univar_audit,
}

if args.out:
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(deterministic_summary, indent=2, ensure_ascii=False, default=int) + "\n", encoding="utf-8")
    print(f"\n[OUTPUT] Wrote deterministic summary JSON to {out_p}")

elapsed = time.time() - t0
print("\n============================================================================")
print(f"  >>> ALL 15/15 ORBITS & 7/7 GRAPHS CERTIFIED (ZERO HOLES) in {elapsed:.2f}s! <<<")
print("============================================================================")
