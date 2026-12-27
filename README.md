# An AI-Assisted, Machine-Verified Five-Edge Bound for Four-Cycles in Rational Diophantine Septuples

**AI-Assisted Mathematical Discovery, Adversarial Zero-Hole Auditing, and Machine-Verified Complete Proof Package** covering **all 7/7 graphs and all 15/15 $(C_4, \text{pivot})$ orbits**, built via a two-tier AI workflow (**Gemini** LLM strategist/auditor × **Antigravity** WSL executor) and backed by **SageMath 10.7** (~4 min), **Lean 4.14.0** (94 public theorems, standard axioms only), and automated 3-way correspondence verification (`cert/check_correspondence.py`).

> **Important Note on Document Positioning:**  
> The bundled LaTeX/PDF document (`paper/c4_five_edge_bound.tex`, `paper/c4_five_edge_bound.pdf`) is **not** a traditional human-hand-derived pure mathematics paper. It is a **Technical Verification Note and Companion Guide** documenting the mathematical definitions, proof architecture, adversarial audit history, and trust boundary of the executable **SageMath 10.7** and **Lean 4.14.0** artifacts in this repository, where the guarantee of correctness resides.

---

## Main Result

> **Theorem 1 (Five-Edge Bound for Four-Cycles).**  
> Let $A \subset \mathbb{Q}^\times$ be any rational Diophantine septuple (arbitrary signs and zero squares $a_i a_j + 1 = 0$ permitted), and let $G(A)$ be its regular quintuple complement graph ($pq \in E(G(A)) \iff A \setminus \{p, q\}$ is a regular Diophantine quintuple). Then
> $$C_4 \subseteq G(A) \implies |E(G(A))| \le 5.$$

> **Corollary 2 (Exact Classification of Surviving $C_4$-Containing Graphs).**  
> Up to isomorphism, at most three $C_4$-containing graphs can occur as $G(A)$:
> $$C_4 \cup 3K_1 \quad (4\text{ edges}), \qquad (C_4 + \text{leaf}) \cup 2K_1 \quad (5\text{ edges}), \qquad C_4 \cup K_2 \cup K_1 \quad (5\text{ edges}).$$

This sharpens the previous bound $|E(G(A))| \le 6$ (Aharodni, Dec 13, 2026) by one edge and is completely self-contained (independently reproving $C_3$-freeness, a non-circular $(h,s,t,z)$ existence proof, unconditional star $K_3$ equations, and all 15 pivot orbits across all 7 graphs without external case citations).

---

## AI-Assisted Workflow & Adversarial Zero-Hole Audit

- **Human Role (Project Director / Verification Orchestrator):** Selected the target open problem and bound, mandated iterative adversarial audits without trusting first-draft AI outputs, and operated the WSL verification environment. Individual algebraic-geometric, $p$-adic, and elliptic-curve proof steps were **not** hand-derived by the human director.
- **Two-Tier AI Roles:** **Gemini** (LLM strategist & adversarial auditor: reduction design, hostile audit specifications, literature grounding) × **Antigravity** (agentic WSL executor: SageMath/Singular/PARI scripts, Lean 4 formalization, `#print axioms` verification, deterministic JSON & correspondence checks).
- **Anti-Drift Literature Grounding:** Primary literature (Aharodni's Dec 13, 2026 preprints, Dujella's `open2.pdf` updated Dec 25, 2026, rStation Papers 40, 59, 61) was pinned locally with strict three-tier novelty classification (*known* / *project-internal* / *world-novel candidate with explicit cutoff caveat*).
- **Real Defects Caught & Sealed by Adversarial Auditing:**
  1. **Pivot-orbit completeness & non-circular Lemma 1:** Early drafts covered only 7 single-pivot orbits and used a circular existence check for Lemma 1. Auditing exposed both, leading to a non-circular $\det M = 0$ + kernel vector + Rabinowitsch $\operatorname{rank}(M) \ge 2$ proof and full coverage of **all 15/15 pivot orbits** (21 fixed-$C_4$ configurations and 27 multi-$C_4$ pairs).
  2. **Four concrete defects (`D1`–`D4`) detected and sealed:**
     - `D1`: Replaced `subgraph_search_iterator` vertex-order assumptions with exhaustive $\binom{6}{4}=15$ four-edge subset enumeration and explicit frame-preserving graph isomorphisms.
     - `D2`: Corrected the missing integer normalization factor $32 = 2\cdot 4^2$ ($M_{f,z} = 32 M_f$) on `C3` (`G16_OrbB` $\to$ `26a3`), backed by an explicit coordinate morphism $(X_{26}, Y_{26})$ with Gröbner indeterminacy $= 0$.
     - `D3` (*highest severity*): Fixed double-root precision exhaustion on the even power series $\rho_p(t) = g(t^2)$ on the $v=0, \infty$ disks in Bianchi quadratic Chabauty via odd-coefficient assertions, $u = t^2$ deflation, exact $u=0$ factor removal, and tail/precision assertions — recovering **12/12** known points with **0** surviving fakes across all 6 primes (`prec=26` in the release certificate; cross-checked at `prec=25, 28, 38` in pre-release audits).
     - `D4`: Enforced `precision_absolute() >= e_i + 3` before every Mordell–Weil sieve modular reduction (main release runs at `prec=26`, embedded self-tests at `prec=25`; pre-release audit observed minimum precision `21–24` at `prec=25` and `35–37` at `prec=38`, vs $\max e_i = 3$).
  3. **False-negative validation benchmarks:** Deliberately hiding true rational points on `C2` ($v=\pm 2/3$, $p=13, 17$), `C_s` ($v=\pm 4/7$, $p=5, 7$), and an independent external rank-$(1,1)$ bielliptic curve $Y^2 = v^6 - 3v^4 + 2v^2 + 1$ (`92b1 × 184b1`, $v=\pm 2$, $p=7$) confirmed **4/4 (100%)** survival of hidden points and **0** surviving fakes across all 5 pre-release benchmarks; 3 of these self-tests (`C2` $p=13$, `C_s` $p=7$, external `92b1 × 184b1` $p=7$, each at `prec=25`) execute automatically inside every run of `cert/c4_five_edge_cert.sage`.

---

## Complete 15-Orbit Summary (All 7/7 Graphs Excluded)

In the canonical frame $C_4 = 3\text{-}5\text{-}4\text{-}6\text{-}3$ with pivot vertex $0$ and outside triple $\{0,1,2\}$:

| # | Graph | Orbit ID | Extra 2 Edges | Comps | Exclusion Method |
| :-: | :---: | :--- | :--- | :-: | :--- |
| 1 | `G05` | `G05_OrbA` | `(1,3), (2,3)` | 1 | $\sqrt{6}$ obstruction on both branches (0 EC rank; Lean 4 closed) |
| 2 | `G05` | `G05_OrbB` | `(0,3), (1,3)` | 1 | $s = 1/(w^2-1)$ split + Hilbert-90 + symbolic $\mathbb{Q}_2$ valuation (0 EC rank) |
| 3 | `G17` | `G17_OrbA` | `(1,3), (1,4)` | 1 | Rank-0 elliptic curve `20a1` ($N=20$, $\#E(\mathbb{Q})=6$) |
| 4 | `G17` | `G17_OrbB` | `(0,3), (0,4)` | 2 | $X=-1$ (real) + $\sqrt{2}$ obstruction (0 EC rank; Lean 4 closed) |
| 5 | `G18` | `G18_OrbA` | `(0,1), (0,2)` | 3 | Vertex collision + `24a4` ($\#4$) + `24a1` ($\#8$) |
| 6 | `G18` | `G18_OrbB` | `(0,1), (1,2)` | 3 | Vertex collision + twin Pythagorean lifts $\to$ `44a1` ($N=44$, $\#3$) |
| 7 | `G16` | `G16_OrbA` | `(1,3), (2,4)` | 2 | $\sqrt{2}$ + Fermat $a^4+b^4=c^2$ infinite descent (Lean 4 closed; `64a1`) |
| 8 | `G16` | `G16_OrbB` | `(0,3), (1,4)` | 1 | `C3`: smooth quartic $Q_2 \to \mathbf{26a3}$ (deg 3, $\mathrm{rk}=0$, $\#3$, exact 9-pt preimage) |
| 9 | `G07` | `G07_OrbA` | `(0,3), (1,2)` | 4 | Univariate $3h+4=0$ + real + `80a1` + `17a4` + `24a4` ($\times 2$) |
| 10 | `G07` | `G07_OrbB` | `(1,3), (0,2)` | 3 | $C_s$ QC ($p=5,7,11$) + $C_2$ QC ($p=13,17,19$) + `30a1` ($\mathbb{Q}_3/\mathbb{Q}_5$ local) |
| 11 | `G11` | `G11_OrbA` | `(1,3), (1,2)` | 4 | Real + `80a3` + 2-descent (`24a1` / $\bmod 64$) + involution quotient `48a3` |
| 12 | `G11` | `G11_OrbB` | `(0,3), (0,1)` | 3 | $C_s$ QC ($s_{\mathrm{G11B}} s_{\mathrm{G07}}=1$) + `30a1` ($\mathbb{Q}_3/\mathbb{Q}_5$) + $C_2$ QC |
| 13 | `G11` | `G11_OrbC` | `(1,3), (0,1)` | 3 | $C_s$ QC ($(s,t)\mapsto(1/s,1/t)$) + `30a1` ($\mathbb{Q}_3/\mathbb{Q}_5$) + $C_2$ QC |
| 14 | `G15` | `G15_OrbA` | `(1,3), (2,5)` | 2 | Real + 3-step Cremona contraction $\to$ `48a3` ($N=48$, $\#8$) |
| 15 | `G15` | `G15_OrbB` | `(0,3), (1,5)` | 2 | `30a1` ($\mathbb{Q}_3/\mathbb{Q}_5$) + `C4`: $(3,3)$ model on $\mathbb{P}^1\times\mathbb{P}^1 \to \mathbf{11a3}$ & $\mathbf{14a4}$ (identical 10 pts) |

---

## Repository Contents (17 Verified Files)

```text
.
├── README.md                                 # This file
├── LICENSE                                   # MIT (code) + CC-BY-4.0 (companion note)
├── CITATION.cff                              # GitHub/Zenodo citation metadata
├── SHA256SUMS                                # SHA-256 checksums for all 17 release files
├── .github/workflows/verify.yml              # 3-job CI (SageMath 10.7 + Lean 4.14.0 + 3-way check)
├── paper/
│   ├── c4_five_edge_bound.tex                # Companion verification note (LaTeX source)
│   └── c4_five_edge_bound.pdf                # Compiled PDF (18 pages, 0 overfulls)
├── cert/
│   ├── c4_five_edge_cert.sage                # Master SageMath 10.7 entry point (Cert 0..1 + Orbits 1..15)
│   ├── orbits_11_to_15.sage                  # Orbits 11..15 (30a1 + Q_3/Q_5, C3->26a3, C4->11a3/14a4, C2/C_s)
│   ├── bianchi_qc_mws.sage                   # Sealed Bianchi (2020) QC + MWS engine + 3 false-negative self-tests
│   ├── expected_cert_summary.json            # Deterministic reference summary JSON (15/15 EXCLUDED)
│   └── check_correspondence.py               # 3-way mechanical correspondence & forbidden-token verifier
└── lean/
    ├── lean-toolchain                        # leanprover/lean4:v4.14.0
    ├── lakefile.toml                         # Minimal 2-module Lean 4 project
    ├── lake-manifest.json                    # Pinned Mathlib v4.14.0 manifest
    ├── StrongK3_Theorems.lean                # Helper arithmetic lemmas (729 lines)
    ├── C4_FiveEdge_Theorems.lean             # 94 public theorems (2,815 lines, 0 sorry, 0 custom axioms)
    └── VerifyAxioms.lean                     # #print axioms audit for all 94/94 public theorems
```

---

## 3-Step End-to-End Reproduction

### Step 1: SageMath 10.7 Full Certificate (`~251s` on WSL ext4)

Requires SageMath 10.x with Singular and PARI/GP (tested on SageMath 10.7):

```bash
sage cert/c4_five_edge_cert.sage --out /tmp/cert_out.json
```

This runs the entire 15/15-orbit proof from scratch, double-certifies all 13 distinct rank-zero Cremona labels (`11a3, 14a4, 17a4, 20a1, 24a1, 24a4, 26a3, 30a1, 44a1, 48a3, 64a1, 80a1, 80a3`; 17 certified instances across 11 conductors) and 4 rank-one saturated curves (`53a1, 58a1, 106b1, 232a1`), verifies the $\mathbb{Q}_3/\mathbb{Q}_5$ local obstructions on `30a1`, cross-checks Silverman local heights against Sage built-in for $k=1,\dots,15$, runs the `D3`/`D4`-sealed Bianchi QC + MWS engine at `prec=26` across all 6 primes (`C2`: $p=13,17,19$; `C_s`: $p=5,7,11$; all `12/12` recovered, `0` fakes), executes all 3 embedded false-negative self-tests at `prec=25` (`4/4` survival, `0` fakes), and writes a deterministic JSON summary to `/tmp/cert_out.json`.

### Step 2: Lean 4.14.0 Plain Build & Complete Axiom Audit

Requires `elan` / Lean 4 (`leanprover/lean4:v4.14.0`):

```bash
cd lean
lake exe cache get                        # download precompiled Mathlib v4.14.0 oleans
lake build                                # plain build, no linter suppression (~349s; 0 errors, 0 warnings)
lake env lean VerifyAxioms.lean > /tmp/axioms.txt   # (~31s; all 94/94 theorems standard axioms only)
cd ..
```

### Step 3: 3-Way Mechanical Correspondence & Checksum Verification

```bash
python3 cert/check_correspondence.py \
  --actual /tmp/cert_out.json \
  --expected cert/expected_cert_summary.json \
  --axioms /tmp/axioms.txt \
  --lean lean/C4_FiveEdge_Theorems.lean \
  --cert-dir cert

sha256sum -c SHA256SUMS
```

---

## Trust Boundary & Invitation for Independent Audit

- **Kernel-checked by Lean 4.14.0 (standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - $C_3$-free quartic double-root proof, non-circular bilinear matrix factorization $\det M = -2\prod_{\mathrm{cyc}}\mathrm{piv}$, kernel vector, bidirectional $R_5 = 0 \iff F = 0$, forbidden factors, and star $K_3$ identities ($b = -1/a$, $a = 0$).
  - **Complete unconditional exclusions** of `G05_OrbA`, `G17_OrbB`, and `G16_OrbA` (including Fermat's infinite descent on $a^4 + b^4 = c^2$), plus the algebraic split, Hilbert-90 identity, $w$-parameterization, and $\bmod 8 / \bmod 32$ obstructions of `G05_OrbB`.
  - Real, collision, univariate `3h+4`, and $\bmod 64$ obstructions; explicit birational maps and torsion degeneracy lemmas for `20a1`, `24a4`, `24a1`, `44a1`, `80a1`, `17a4`, `80a3`, and `G15_OrbA` $F_{\mathrm{red}}$.
  - Explicit degree-3 morphism $Q_2 \to \mathbf{26a3}$ and its 3 poles / 6 torsion zeros / 9 preimage points (`C3`); $V_4$ involutions $\sigma_2, \sigma_3$, quotient morphisms $F_{3,3} \to \mathbf{11a3}, \mathbf{14a4}$, and all 10 preimage points (`C4`); `30a1` 6-torsion group law and $\mathrm{Norm}(s_E)$ identity; bielliptic morphisms, 12 known points, and $s_{\mathrm{G11B}}\cdot s_{\mathrm{G07}} = 1$ identity on $C_2$ and $C_s$.
- **Computationally certified by SageMath 10.7 / Singular / `nauty` / `mwrank`:**
  - Exhaustive `nauty_geng("7 6:6 -t")` enumeration and 21/27-pair orbit isomorphisms; Rabinowitsch ideal checks; resultant factorizations, `gcd` jump audits, Cremona contractions, `adjointIdeal` canonical maps, birational degree-1 inversions, and Gröbner singularity/basepoint/infinity enumerations.
  - `G05_OrbB` Regimes A/B symbolic 2-adic valuation checks and `30a1` $\mathbb{Q}_3/\mathbb{Q}_5$ ball-trees (`unresolved_balls = 0`).
  - `mwrank` rank bounds and saturation indices across all 13 rank-zero and 4 rank-one Cremona labels, and the self-contained Bianchi (2020) quadratic Chabauty + MWS engine on $C_2$ and $C_s$.
- **Invitation for Independent Audit:**
  1. **Specification audit:** Experts are warmly invited to audit the entry-point definitions ($R_5$, $G(A)$, Lemma 3.2, star $K_3$ unconditionality, and degeneracy conditions).
  2. **External cross-check of quadratic Chabauty:** Independent verification of $|C_2(\mathbb{Q})| = 12$ ($Y^2 = v^6 + 17v^4 - 24v^2 + 16$) and $|C_s(\mathbb{Q})| = 12$ ($Y^2 = 4v^6 + 9v^4 + 2v^2 + 1$) using an independent third-party implementation (e.g., Magma or Bianchi's published code) is especially welcome.

---

## Author & License

- **Author:** Yoshihiro Hirose (Independent) — <https://github.com/gyoukuan4476-art>
- **Code & Formalization (`cert/`, `lean/`, `.github/`):** MIT License (see `LICENSE`).
- **Companion Verification Note (`paper/c4_five_edge_bound.tex`, `paper/c4_five_edge_bound.pdf`):** CC-BY-4.0.
