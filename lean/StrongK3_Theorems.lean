/-
# Strong K3 Theorems: Strong Diophantine Triples, 3-Torsion No-Go, and Problem 1.15 Foundations

Self-contained Lean 4 formalization of the pure mathematical theorems established in Phase 11
of the `rational_diophantine_7tuple` project (Dujella Problems 3.11 & 1.15):

1. **Section 1 — Fermat's Right Triangle Lemma** (`fermat_right_triangle_nat`,
   `fermat_one_sub_pow4_not_sq`, `fermat_one_add_and_sub_and_sq_add_one_false`):
   - Complete self-contained proof via Fermat's infinite descent on `PythagoreanTriple`
     that `x^4 = y^4 + z^2` has no positive natural solutions, hence `1 - α^4 = w^2`
     has no rational solutions with `α ≠ 0` and `w ≠ 0`.
2. **Section 2 — Phase 11 Theorem 1 (Tangent Strong Triple Family 3-Torsion No-Go)**:
   - `K3_tangent_square_completion`: exact square-completion certificate
     `4 α^4 (1 - α)^4 K3(a, b, (a+b)/(1-ab)) = (2 α^4 s + (2 α^4 + 6 α^2 - 4))^2 - 16 (α-1)^4 (α+1)^4 (α^2+1)`.
   - `phase11_thm1_tangent_strong_K3_ne_zero`: for any `a, b : ℚ` with `a*b ≠ 0`, `a*b ≠ 1`,
     `1 + a*b = r₁^2`, `1 - a*b = r₂^2`, we have `K3 a b ((a + b) / (1 - a * b)) ≠ 0`
     (handling both `a*b ≠ -1` via Fermat's Right Triangle Lemma and `a*b = -1` via direct positivity).
3. **Section 3 — Phase 11 Theorem 2 (Reciprocal Strong Triple Family 3-Torsion No-Go)**:
   - `K3_reciprocal_identity`, `phase11_thm2_reciprocal_strong_K3_pos`,
     `phase11_thm2_reciprocal_strong_K3_ne_zero`:
     for `b ≠ 0`, `a ≠ b`, `a*b + 1 ≠ 0`, `K3 a b (-1/b) = (a - b)^2 (a*b + 1)^2 / b^2 > 0`.
4. **Section 4 — Phase 11 Problem 1.15 Foundation Theorems**:
   - Complete No-Go for symmetric 4th elements `d = -1/c`, `d = -a`, `d = 1/a`
     (`phase11_F1_inv_nogo`, `phase11_F1_neg_nogo`, `phase11_F1_rec_nogo`).
   - 2-torsion involution `τ_p(x) = (p - x) / (p * x + 1)` product square-kernel invariance
     (`tau_p_prod_sq_kernel`, `tau_p_involution`).
   - Genus-0 strong-pair family `t_b = t_a + 1` with `t_a = (k^2 - 2) / (1 - 2*k)`
     (`tb_eq_ta_plus_1_strong_pair_identity`).

Design constraints:
- Complete kernel-checked proofs using standard Lean/Mathlib foundations only.
- Standard Mathlib 4 imports (`Mathlib.Tactic`, `Mathlib.NumberTheory.PythagoreanTriples`).
- All polynomial identities pre-verified to exact 0 via SymPy (`data/phase15_lean_certificates.json`).
-/

import Mathlib.Tactic
import Mathlib.NumberTheory.PythagoreanTriples

namespace RationalDiophantine.StrongK3

/-! ## Section 0: Core Definitions -/

/-- A rational number `x` is a rational square. -/
def IsRatSquare (x : ℚ) : Prop :=
  ∃ r : ℚ, r ^ 2 = x

/-- The 3-torsion / `R5`-P1 degeneration polynomial `K3(a, b, c)` (matching `RegularSubstructures_v2.lean`). -/
def K3 (a b c : ℚ) : ℚ :=
  let s1 := a + b + c
  let s2 := a * b + a * c + b * c
  let s3 := a * b * c
  s1 ^ 2 * s3 ^ 2 - 6 * s1 * s3 - 4 * s2 * s3 ^ 2 - 4 * s2 - 12 * s3 ^ 2 - 3

/-- The 2-torsion involution `τ_p(x) = (p - x) / (p * x + 1)` from Dujella–Petričević (2008). -/
def tau (p x : ℚ) : ℚ :=
  (p - x) / (p * x + 1)

/-! ## Section 1: Elementary Number-Theoretic Helpers & Fermat's Right Triangle Lemma -/

/-- `2` is not a rational square. -/
lemma two_not_rat_sq (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum_rat : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by
    rwa [Rat.num_div_den]
  have hq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    field_simp [hden] at hnum_rat
    linarith
  have hz : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact hz
    exact_mod_cast this
  have h2_dvd_sq : 2 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hnat⟩
  have h2_dvd_num : 2 ∣ r.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_sq
  rcases h2_dvd_num with ⟨m, hm⟩
  rw [hm] at hnat
  have h2_dvd_den_sq : 2 ∣ r.den ^ 2 := ⟨m ^ 2, by linarith⟩
  have h2_dvd_den : 2 ∣ r.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_den_sq
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h2_dvd_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den :=
    Nat.dvd_gcd ⟨m, hm⟩ h2_dvd_den
  rw [hcop.gcd_eq_one] at h2_dvd_gcd
  omega

/-- If two coprime natural numbers multiply to a square, the left factor is a square. -/
lemma coprime_mul_eq_sq_left {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ u : ℕ, a = u ^ 2 := by
  induction a using Nat.strong_induction_on generalizing b c with
  | _ a ih =>
    by_cases ha0 : a = 0
    · exact ⟨0, by simp [ha0]⟩
    by_cases ha1 : a = 1
    · exact ⟨1, by simp [ha1]⟩
    obtain ⟨p, hp_prime, hp_dvd_a⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hp_dvd_c2 : p ∣ c ^ 2 := by
      rw [← h]
      exact dvd_mul_of_dvd_left hp_dvd_a b
    have hp_dvd_c : p ∣ c := hp_prime.dvd_of_dvd_pow hp_dvd_c2
    rcases hp_dvd_c with ⟨c', rfl⟩
    have hp2_dvd_ab : p ^ 2 ∣ a * b := by
      rw [h]
      exact ⟨c' ^ 2, by ring⟩
    have hcop_p2_b : Nat.Coprime (p ^ 2) b :=
      Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hp_dvd_a hcop)
    have hp2_dvd_a : p ^ 2 ∣ a := hcop_p2_b.dvd_of_dvd_mul_right hp2_dvd_ab
    rcases hp2_dvd_a with ⟨a', ha'⟩
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp_prime.two_le]
    have ha'_pos : 0 < a' := by
      by_contra h0; push_neg at h0
      have : a' = 0 := by omega
      rw [this, mul_zero] at ha'
      exact ha0 ha'
    have ha'_lt : a' < a := by nlinarith
    have hcop' : Nat.Coprime a' b :=
      Nat.Coprime.coprime_dvd_left ⟨p ^ 2, by rw [ha', mul_comm]⟩ hcop
    have hmul' : a' * b = c' ^ 2 := by
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
      have : p ^ 2 * (a' * b) = p ^ 2 * c' ^ 2 := by
        calc p ^ 2 * (a' * b) = (p ^ 2 * a') * b := by ring
          _ = a * b := by rw [← ha']
          _ = (p * c') ^ 2 := h
          _ = p ^ 2 * c' ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hp2_pos this
    obtain ⟨u', hu'⟩ := ih a' ha'_lt hcop' hmul'
    exact ⟨p * u', by rw [ha', hu']; ring⟩

lemma coprime_mul_eq_sq_right {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ v : ℕ, b = v ^ 2 :=
  coprime_mul_eq_sq_left hcop.symm (by rw [mul_comm]; exact h)

/-- Helper: from `v^4 + 4 * u^4 = x^2` with `u, v, x > 0`, `Coprime v (2*u)`, and `Odd v`,
    produce a strictly smaller solution `r^4 = s^4 + v^2` with `0 < r < x`, `0 < s`. -/
lemma descent_from_fourth_plus_four_fourth {u v x : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (hv_odd : Odd v) (hcop : Nat.Coprime v (2 * u))
    (heq : v ^ 4 + 4 * u ^ 4 = x ^ 2) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r < x ∧ r ^ 4 = s ^ 4 + v ^ 2 := by
  have hpt : PythagoreanTriple (v ^ 2 : ℤ) (2 * u ^ 2 : ℤ) (x : ℤ) := by
    unfold PythagoreanTriple
    have : ((v ^ 4 + 4 * u ^ 4 : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at this
    linarith
  have hcop_int : Int.gcd (v ^ 2 : ℤ) (2 * u ^ 2 : ℤ) = 1 := by
    have h2 : Nat.Coprime v 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 u) hcop
    have hu_c : Nat.Coprime v u := Nat.Coprime.coprime_dvd_right (dvd_mul_left u 2) hcop
    have hcop_nat : Nat.Coprime (v ^ 2) (2 * u ^ 2) :=
      (h2.pow_left 2).mul_right ((hu_c.pow_left 2).pow_right 2)
    have h1_eq : (v : ℤ) ^ 2 = ((v ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    have h2_eq : 2 * (u : ℤ) ^ 2 = ((2 * u ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1_eq, h2_eq]
    exact hcop_nat.gcd_eq_one
  have hclass := hpt.isPrimitiveClassified_of_coprime hcop_int
  rcases hclass with ⟨m, n, hmn_eq, hcop_mn, _hpar⟩
  rcases hmn_eq with ⟨h1, h2⟩ | ⟨h1, _h2⟩
  · -- Case 1: v^2 = m^2 - n^2, 2*u^2 = 2*m*n, x = m^2 + n^2
    have h3 : (x : ℤ) = m ^ 2 + n ^ 2 := by
      have hpt_eq : ((v : ℤ) ^ 2) ^ 2 + (2 * (u : ℤ) ^ 2) ^ 2 = (x : ℤ) ^ 2 := by
        unfold PythagoreanTriple at hpt; linarith
      have h1_dir : (v : ℤ) ^ 2 = m ^ 2 - n ^ 2 := by linarith
      have h2_dir : 2 * (u : ℤ) ^ 2 = 2 * m * n := by linarith
      rw [h1_dir, h2_dir] at hpt_eq
      have hsq_x : (x : ℤ) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
        linarith [show (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 by ring]
      have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg x
      have hmn0 : (0 : ℤ) ≤ m ^ 2 + n ^ 2 := by positivity
      nlinarith
    have hmn_prod : m * n = (u : ℤ) ^ 2 := by linarith
    have hm_ne : m ≠ 0 := by
      intro hm0; rw [hm0, zero_mul] at hmn_prod
      have : u = 0 := by nlinarith
      omega
    have hn_ne : n ≠ 0 := by
      intro hn0; rw [hn0, mul_zero] at hmn_prod
      have : u = 0 := by nlinarith
      omega
    have hmn_nat : m.natAbs * n.natAbs = u ^ 2 := by
      have : ((m.natAbs * n.natAbs : ℕ) : ℤ) = ((u ^ 2 : ℕ) : ℤ) := by
        push_cast
        have hpos : 0 ≤ m * n := by rw [hmn_prod]; positivity
        rw [← abs_mul, abs_of_nonneg hpos]
        exact hmn_prod
      exact_mod_cast this
    have hcop_nat : Nat.Coprime m.natAbs n.natAbs := by
      simpa [Int.gcd] using hcop_mn
    obtain ⟨r, hr⟩ := coprime_mul_eq_sq_left hcop_nat hmn_nat
    obtain ⟨s, hs⟩ := coprime_mul_eq_sq_right hcop_nat hmn_nat
    have hr_pos : 0 < r := by
      by_contra h0; push_neg at h0
      have : r = 0 := by omega
      rw [this] at hr
      exact hm_ne (Int.natAbs_eq_zero.mp (by simpa using hr))
    have hs_pos : 0 < s := by
      by_contra h0; push_neg at h0
      have : s = 0 := by omega
      rw [this] at hs
      exact hn_ne (Int.natAbs_eq_zero.mp (by simpa using hs))
    have hsq_m : m ^ 2 = (r ^ 4 : ℤ) := by
      have : (m.natAbs : ℤ) ^ 2 = (r ^ 2 : ℤ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hr
      rw [Int.natAbs_sq] at this; linarith
    have hsq_n : n ^ 2 = (s ^ 4 : ℤ) := by
      have : (n.natAbs : ℤ) ^ 2 = (s ^ 2 : ℤ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hs
      rw [Int.natAbs_sq] at this; linarith
    have hr4 : r ^ 4 = s ^ 4 + v ^ 2 := by
      have : (r ^ 4 : ℤ) = (s ^ 4 : ℤ) + (v ^ 2 : ℤ) := by linarith
      exact_mod_cast this
    have hr_lt : r < x := by
      have hx_eq : (x : ℤ) = (r ^ 4 : ℤ) + (s ^ 4 : ℤ) := by linarith
      have hx_nat : x = r ^ 4 + s ^ 4 := by exact_mod_cast hx_eq
      have : r ≤ r ^ 4 := Nat.le_self_pow (by decide) r
      have : 0 < s ^ 4 := pow_pos hs_pos 4
      omega
    exact ⟨r, s, hr_pos, hs_pos, hr_lt, hr4⟩
  · -- Case 2: v^2 = 2*m*n, impossible since v is odd
    rcases hv_odd with ⟨k, hk⟩
    have h2dvd : (2 : ℤ) ∣ (v : ℤ) ^ 2 := ⟨m * n, by linarith⟩
    rw [hk] at h2dvd
    rcases h2dvd with ⟨t, ht⟩
    push_cast at ht
    have h_odd_sq : (2 * (k : ℤ) + 1) ^ 2 = 2 * (2 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) + 1 := by ring
    rw [h_odd_sq] at ht
    omega

/-- **Fermat's Right Triangle Lemma (`ℕ` form)**:
    There are no positive natural numbers `x, y, z` with `x^4 = y^4 + z^2`. -/
theorem fermat_right_triangle_nat :
    ∀ x : ℕ, ∀ y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y z hx hy hz heq
    let g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    by_cases hg1 : g = 1
    · -- Primitive case: Nat.Coprime x y
      have hcop_xy : Nat.Coprime x y := hg1
      have hcop_y2z : Int.gcd (y ^ 2 : ℤ) (z : ℤ) = 1 := by
        have hcop_nat : Nat.Coprime (y ^ 2) z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
          have hp_y2 : p ∣ y ^ 2 := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
          have hp_z : p ∣ z := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
          have hp_y : p ∣ y := hp_prime.dvd_of_dvd_pow hp_y2
          have hp_x4 : p ∣ x ^ 4 := by
            rw [heq]
            exact dvd_add (dvd_pow hp_y (by decide)) (dvd_pow hp_z (by decide))
          have hp_x : p ∣ x := hp_prime.dvd_of_dvd_pow hp_x4
          have hp_g : p ∣ Nat.gcd x y := Nat.dvd_gcd hp_x hp_y
          rw [hcop_xy.gcd_eq_one] at hp_g
          exact hp_prime.not_dvd_one hp_g
        have h1_eq : (y : ℤ) ^ 2 = ((y ^ 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [h1_eq]
        exact hcop_nat.gcd_eq_one
      have hpt : PythagoreanTriple (y ^ 2 : ℤ) (z : ℤ) (x ^ 2 : ℤ) := by
        unfold PythagoreanTriple
        have : ((x ^ 4 : ℕ) : ℤ) = ((y ^ 4 + z ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq
        push_cast at this
        linarith
      rcases hpt.isPrimitiveClassified_of_coprime hcop_y2z with ⟨m, n, hmn_eq, hcop_mn, hpar⟩
      rcases hmn_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- Case A: y^2 = m^2 - n^2, z = 2*m*n, x^2 = m^2 + n^2
        have h3 : (x : ℤ) ^ 2 = m ^ 2 + n ^ 2 := by
          have hpt_eq : ((y : ℤ) ^ 2) ^ 2 + (z : ℤ) ^ 2 = ((x : ℤ) ^ 2) ^ 2 := by
            unfold PythagoreanTriple at hpt; linarith
          have h1_dir : (y : ℤ) ^ 2 = m ^ 2 - n ^ 2 := by linarith
          have h2_dir : (z : ℤ) = 2 * m * n := by linarith
          rw [h1_dir, h2_dir] at hpt_eq
          have hsq_x : ((x : ℤ) ^ 2) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
            linarith [show (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 by ring]
          have hx0 : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg _
          have hmn0 : (0 : ℤ) ≤ m ^ 2 + n ^ 2 := by positivity
          have hdiff : ((x : ℤ) ^ 2 - (m ^ 2 + n ^ 2)) * ((x : ℤ) ^ 2 + (m ^ 2 + n ^ 2)) = 0 := by
            linarith [show ((x : ℤ) ^ 2 - (m ^ 2 + n ^ 2)) * ((x : ℤ) ^ 2 + (m ^ 2 + n ^ 2))
                = ((x : ℤ) ^ 2) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 by ring]
          rcases mul_eq_zero.mp hdiff with hsub | hadd <;> linarith
        have hm_pos : 0 < m.natAbs := by
          by_contra h0; push_neg at h0
          have hm0 : m = 0 := Int.natAbs_eq_zero.mp (by omega)
          rw [hm0] at h2; omega
        have hn_pos : 0 < n.natAbs := by
          by_contra h0; push_neg at h0
          have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by omega)
          rw [hn0] at h2; omega
        have hm_lt : m.natAbs < x := by
          have hm2_lt : m.natAbs ^ 2 < x ^ 2 := by
            have : (m.natAbs : ℤ) ^ 2 + (n.natAbs : ℤ) ^ 2 = (x : ℤ) ^ 2 := by
              rw [Int.natAbs_sq, Int.natAbs_sq]; linarith
            have hnat : m.natAbs ^ 2 + n.natAbs ^ 2 = x ^ 2 := by exact_mod_cast this
            have : 0 < n.natAbs ^ 2 := pow_pos hn_pos 2
            omega
          nlinarith
        have hdesc : m.natAbs ^ 4 = n.natAbs ^ 4 + (x * y) ^ 2 := by
          have : (m.natAbs : ℤ) ^ 4 = (n.natAbs : ℤ) ^ 4 + ((x * y : ℕ) : ℤ) ^ 2 := by
            have hm2 : |m| ^ 2 = m ^ 2 := sq_abs m
            have hn2 : |n| ^ 2 = n ^ 2 := sq_abs n
            have hprod : (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) = (x : ℤ) ^ 2 * (y : ℤ) ^ 2 := by
              have h1_dir : m ^ 2 - n ^ 2 = (y : ℤ) ^ 2 := by linarith
              rw [← h3, h1_dir]
            push_cast
            calc |m| ^ 4 = (|m| ^ 2) ^ 2 := by ring
              _ = (m ^ 2) ^ 2 := by rw [hm2]
              _ = (n ^ 2) ^ 2 + (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) := by ring
              _ = (|n| ^ 2) ^ 2 + (x : ℤ) ^ 2 * (y : ℤ) ^ 2 := by rw [hn2, hprod]
              _ = |n| ^ 4 + ((x : ℤ) * (y : ℤ)) ^ 2 := by ring
          exact_mod_cast this
        exact ih m.natAbs hm_lt n.natAbs (x * y) hm_pos hn_pos (Nat.mul_pos hx hy) hdesc
      · -- Case B: y^2 = 2*m*n, z = m^2 - n^2, x^2 = m^2 + n^2
        have h3 : (x : ℤ) ^ 2 = m ^ 2 + n ^ 2 := by
          have hpt_eq : ((y : ℤ) ^ 2) ^ 2 + (z : ℤ) ^ 2 = ((x : ℤ) ^ 2) ^ 2 := by
            unfold PythagoreanTriple at hpt; linarith
          have h1_dir : (y : ℤ) ^ 2 = 2 * m * n := by linarith
          have h2_dir : (z : ℤ) = m ^ 2 - n ^ 2 := by linarith
          rw [h1_dir, h2_dir] at hpt_eq
          have hsq_x : ((x : ℤ) ^ 2) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
            linarith [show (2 * m * n) ^ 2 + (m ^ 2 - n ^ 2) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 by ring]
          have hx0 : (0 : ℤ) ≤ (x : ℤ) ^ 2 := sq_nonneg _
          have hmn0 : (0 : ℤ) ≤ m ^ 2 + n ^ 2 := by positivity
          have hdiff : ((x : ℤ) ^ 2 - (m ^ 2 + n ^ 2)) * ((x : ℤ) ^ 2 + (m ^ 2 + n ^ 2)) = 0 := by
            linarith [show ((x : ℤ) ^ 2 - (m ^ 2 + n ^ 2)) * ((x : ℤ) ^ 2 + (m ^ 2 + n ^ 2))
                = ((x : ℤ) ^ 2) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 by ring]
          rcases mul_eq_zero.mp hdiff with hsub | hadd <;> linarith
        have hmn_pos : 0 < m.natAbs ∧ 0 < n.natAbs := by
          constructor
          · by_contra h0; push_neg at h0
            have hm0 : m = 0 := Int.natAbs_eq_zero.mp (by omega)
            rw [hm0] at h1
            have hy_z : (0 : ℤ) < y := by exact_mod_cast hy
            nlinarith only [h1, hy_z]
          · by_contra h0; push_neg at h0
            have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by omega)
            rw [hn0] at h1
            have hy_z : (0 : ℤ) < y := by exact_mod_cast hy
            nlinarith only [h1, hy_z]
        have hcop_nat : Nat.Coprime m.natAbs n.natAbs := by simpa [Int.gcd] using hcop_mn
        have h2mn : 2 * m.natAbs * n.natAbs = y ^ 2 := by
          have : ((2 * m.natAbs * n.natAbs : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by
            push_cast
            have hnonneg : 0 ≤ m * n := by nlinarith only [h1, sq_nonneg (y : ℤ)]
            have habs : |m| * |n| = m * n := by
              rw [← abs_mul, abs_of_nonneg hnonneg]
            linarith
          exact_mod_cast this
        have hx2_nat : m.natAbs ^ 2 + n.natAbs ^ 2 = x ^ 2 := by
          have : ((m.natAbs ^ 2 + n.natAbs ^ 2 : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) := by
            push_cast; rw [sq_abs, sq_abs]; linarith
          exact_mod_cast this
        have hpar_nat : (Even m.natAbs ∧ Odd n.natAbs) ∨ (Odd m.natAbs ∧ Even n.natAbs) := by
          rcases hpar with ⟨hm_ev, hn_odd⟩ | ⟨hm_odd, hn_ev⟩
          · exact Or.inl ⟨⟨m.natAbs / 2, by rcases Int.natAbs_eq m with h | h <;> omega⟩,
              ⟨n.natAbs / 2, by rcases Int.natAbs_eq n with h | h <;> omega⟩⟩
          · exact Or.inr ⟨⟨m.natAbs / 2, by rcases Int.natAbs_eq m with h | h <;> omega⟩,
              ⟨n.natAbs / 2, by rcases Int.natAbs_eq n with h | h <;> omega⟩⟩
        rcases hpar_nat with ⟨⟨m1, hm1⟩, hn_odd⟩ | ⟨hm_odd, ⟨n1, hn1⟩⟩
        · have hm1_eq : m.natAbs = 2 * m1 := by omega
          have hm1_pos : 0 < m1 := by omega
          have h2y : 2 ∣ y := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (show 2 ∣ y ^ 2 from ⟨m.natAbs * n.natAbs, by rw [← h2mn]; ring⟩)
          rcases h2y with ⟨y1, hy1⟩
          have hm1n : m1 * n.natAbs = y1 ^ 2 := by rw [hm1_eq, hy1] at h2mn; linarith
          have hcop_m1n : Nat.Coprime m1 n.natAbs :=
            Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hcop_nat
          obtain ⟨u, hu⟩ := coprime_mul_eq_sq_left hcop_m1n hm1n
          obtain ⟨v, hv⟩ := coprime_mul_eq_sq_right hcop_m1n hm1n
          have hu_pos : 0 < u := by
            by_contra h0; push_neg at h0
            have : u = 0 := by omega
            rw [this] at hu; omega
          have hv_pos : 0 < v := by
            by_contra h0; push_neg at h0
            have : v = 0 := by omega
            rw [this] at hv; omega
          have hv_odd : Odd v := by
            rw [hv] at hn_odd
            exact (fun {a : ℕ} (h : Odd (a ^ 2)) => show Odd a by
                rcases h with ⟨k, hk⟩
                by_cases hmod : a % 2 = 0
                · exfalso
                  have ha : a = 2 * (a / 2) := by omega
                  rw [ha] at hk
                  have hsq : (2 * (a / 2)) ^ 2 = 2 * (2 * (a / 2) ^ 2) := by ring
                  rw [hsq] at hk
                  omega
                · exact ⟨a / 2, by omega⟩) hn_odd
          have hcop_v2u : Nat.Coprime v (2 * u) := by
            have hcop_v2 : Nat.Coprime v 2 := hv_odd.coprime_two_right
            have hcop_vu : Nat.Coprime v u := by
              have h1 : Nat.Coprime (v ^ 2) (u ^ 2) := by rw [← hv, ← hu]; exact hcop_m1n.symm
              exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
                ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp h1)
            exact hcop_v2.mul_right hcop_vu
          have h4eq : v ^ 4 + 4 * u ^ 4 = x ^ 2 := by rw [hm1_eq, hu, hv] at hx2_nat; linarith
          obtain ⟨r, s, hr_pos, hs_pos, hr_lt, hr4⟩ :=
            descent_from_fourth_plus_four_fourth hu_pos hv_pos hx hv_odd hcop_v2u h4eq
          exact ih r hr_lt s v hr_pos hs_pos hv_pos hr4
        · have hn1_eq : n.natAbs = 2 * n1 := by omega
          have hn1_pos : 0 < n1 := by omega
          have h2y : 2 ∣ y := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (show 2 ∣ y ^ 2 from ⟨m.natAbs * n.natAbs, by rw [← h2mn]; ring⟩)
          rcases h2y with ⟨y1, hy1⟩
          have hmn1 : m.natAbs * n1 = y1 ^ 2 := by rw [hn1_eq, hy1] at h2mn; linarith
          have hcop_mn1 : Nat.Coprime m.natAbs n1 :=
            Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop_nat
          obtain ⟨v, hv⟩ := coprime_mul_eq_sq_left hcop_mn1 hmn1
          obtain ⟨u, hu⟩ := coprime_mul_eq_sq_right hcop_mn1 hmn1
          have hu_pos : 0 < u := by
            by_contra h0; push_neg at h0
            have : u = 0 := by omega
            rw [this] at hu; omega
          have hv_pos : 0 < v := by
            by_contra h0; push_neg at h0
            have : v = 0 := by omega
            rw [this] at hv; omega
          have hv_odd : Odd v := by
            rw [hv] at hm_odd
            exact (fun {a : ℕ} (h : Odd (a ^ 2)) => show Odd a by
                rcases h with ⟨k, hk⟩
                by_cases hmod : a % 2 = 0
                · exfalso
                  have ha : a = 2 * (a / 2) := by omega
                  rw [ha] at hk
                  have hsq : (2 * (a / 2)) ^ 2 = 2 * (2 * (a / 2) ^ 2) := by ring
                  rw [hsq] at hk
                  omega
                · exact ⟨a / 2, by omega⟩) hm_odd
          have hcop_v2u : Nat.Coprime v (2 * u) := by
            have hcop_v2 : Nat.Coprime v 2 := hv_odd.coprime_two_right
            have hcop_vu : Nat.Coprime v u := by
              have h1 : Nat.Coprime (v ^ 2) (u ^ 2) := by rw [← hv, ← hu]; exact hcop_mn1
              exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
                ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp h1)
            exact hcop_v2.mul_right hcop_vu
          have h4eq : v ^ 4 + 4 * u ^ 4 = x ^ 2 := by rw [hn1_eq, hu, hv] at hx2_nat; linarith
          obtain ⟨r, s, hr_pos, hs_pos, hr_lt, hr4⟩ :=
            descent_from_fourth_plus_four_fourth hu_pos hv_pos hx hv_odd hcop_v2u h4eq
          exact ih r hr_lt s v hr_pos hs_pos hv_pos hr4
    · -- Non-primitive case: g = gcd(x, y) > 1
      have hg_gt1 : 1 < g := by omega
      obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x y
      obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right x y
      have hx'_pos : 0 < x' := by
        by_contra h0; push_neg at h0
        have : x' = 0 := by omega
        rw [this, mul_zero] at hx'; omega
      have hy'_pos : 0 < y' := by
        by_contra h0; push_neg at h0
        have : y' = 0 := by omega
        rw [this, mul_zero] at hy'; omega
      have hx'_lt : x' < x := by nlinarith
      have hg4_dvd_z2 : (g ^ 2) ^ 2 ∣ z ^ 2 := by
        have hz2 : z ^ 2 = g ^ 4 * (x' ^ 4 - y' ^ 4) := by
          have : g ^ 4 * x' ^ 4 = g ^ 4 * y' ^ 4 + z ^ 2 := by
            calc g ^ 4 * x' ^ 4 = (g * x') ^ 4 := by ring
              _ = x ^ 4 := by rw [← hx']
              _ = y ^ 4 + z ^ 2 := heq
              _ = (g * y') ^ 4 + z ^ 2 := by rw [hy']
              _ = g ^ 4 * y' ^ 4 + z ^ 2 := by ring
          rw [Nat.mul_sub_left_distrib]
          omega
        exact ⟨x' ^ 4 - y' ^ 4, by rw [hz2]; ring⟩
      have hg2_dvd_z : g ^ 2 ∣ z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg4_dvd_z2
      rcases hg2_dvd_z with ⟨z', hz'⟩
      have hz'_pos : 0 < z' := by
        by_contra h0; push_neg at h0
        have : z' = 0 := by omega
        rw [this, mul_zero] at hz'; omega
      have heq' : x' ^ 4 = y' ^ 4 + z' ^ 2 := by
        have hg4_pos : 0 < g ^ 4 := pow_pos hg_pos 4
        have : g ^ 4 * x' ^ 4 = g ^ 4 * (y' ^ 4 + z' ^ 2) := by
          calc g ^ 4 * x' ^ 4 = (g * x') ^ 4 := by ring
            _ = x ^ 4 := by rw [← hx']
            _ = y ^ 4 + z ^ 2 := heq
            _ = (g * y') ^ 4 + (g ^ 2 * z') ^ 2 := by rw [hy', hz']
            _ = g ^ 4 * (y' ^ 4 + z' ^ 2) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg4_pos this
      exact ih x' hx'_lt y' z' hx'_pos hy'_pos hz'_pos heq'

/-- **Fermat's Right Triangle Lemma (`ℚ` form)**:
    There are no rational numbers `α ≠ 0`, `w ≠ 0` satisfying `1 - α^4 = w^2`. -/
theorem fermat_one_sub_pow4_not_sq {α w : ℚ} (hα : α ≠ 0) (hw : w ≠ 0) :
    1 - α ^ 4 ≠ w ^ 2 := by
  intro h
  have hq_pos : 0 < α.den := α.pos
  have hs_pos : 0 < w.den := w.pos
  have hp_pos : 0 < α.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hα)
  have hr_pos : 0 < w.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hw)
  have hα_eq : α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
  have hw_eq : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
  have hqd : (α.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
  have hsd : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
  rw [hα_eq, hw_eq] at h
  have hrat : ((α.den : ℚ) * (w.den : ℚ)) ^ 4 =
      ((α.num : ℚ) * (w.den : ℚ)) ^ 4 + ((w.num : ℚ) * (α.den : ℚ) ^ 2 * (w.den : ℚ)) ^ 2 := by
    field_simp [hqd, hsd] at h
    linear_combination (w.den : ℚ) ^ 2 * h
  have hint : ((α.den : ℤ) * (w.den : ℤ)) ^ 4 =
      (α.num * (w.den : ℤ)) ^ 4 + (w.num * (α.den : ℤ) ^ 2 * (w.den : ℤ)) ^ 2 := by
    exact_mod_cast hrat
  have hnat : (α.den * w.den) ^ 4 =
      (α.num.natAbs * w.den) ^ 4 + (w.num.natAbs * α.den ^ 2 * w.den) ^ 2 := by
    have : (((α.den * w.den) ^ 4 : ℕ) : ℤ) =
        (((α.num.natAbs * w.den) ^ 4 + (w.num.natAbs * α.den ^ 2 * w.den) ^ 2 : ℕ) : ℤ) := by
      push_cast
      have h1 : |α.num| ^ 4 = α.num ^ 4 := by
        calc |α.num| ^ 4 = (|α.num| ^ 2) ^ 2 := by ring
          _ = (α.num ^ 2) ^ 2 := by rw [sq_abs]
          _ = α.num ^ 4 := by ring
      have h2 : |w.num| ^ 2 = w.num ^ 2 := sq_abs w.num
      calc ((α.den : ℤ) * (w.den : ℤ)) ^ 4
          = (α.num * (w.den : ℤ)) ^ 4 + (w.num * (α.den : ℤ) ^ 2 * (w.den : ℤ)) ^ 2 := hint
        _ = α.num ^ 4 * (w.den : ℤ) ^ 4 + w.num ^ 2 * (α.den : ℤ) ^ 4 * (w.den : ℤ) ^ 2 := by ring
        _ = |α.num| ^ 4 * (w.den : ℤ) ^ 4
            + |w.num| ^ 2 * (α.den : ℤ) ^ 4 * (w.den : ℤ) ^ 2 := by rw [← h1, ← h2]
        _ = (|α.num| * (w.den : ℤ)) ^ 4
            + (|w.num| * (α.den : ℤ) ^ 2 * (w.den : ℤ)) ^ 2 := by ring
    exact_mod_cast this
  exact fermat_right_triangle_nat
    (α.den * w.den) (α.num.natAbs * w.den) (w.num.natAbs * α.den ^ 2 * w.den)
    (Nat.mul_pos hq_pos hs_pos)
    (Nat.mul_pos hp_pos hs_pos)
    (Nat.mul_pos (Nat.mul_pos hr_pos (pow_pos hq_pos 2)) hs_pos)
    hnat

/-- Direct corollary: if `α ≠ 0, ±1`, then `1 + α`, `1 - α`, and `α^2 + 1` cannot all be rational squares. -/
theorem fermat_one_add_and_sub_and_sq_add_one_false {α r₁ r₂ r₃ : ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (h1 : 1 + α = r₁ ^ 2) (h2 : 1 - α = r₂ ^ 2) (h3 : α ^ 2 + 1 = r₃ ^ 2) : False := by
  have hr1_ne : r₁ ≠ 0 := by
    intro h0; rw [h0] at h1; exact hαm1 (by linarith)
  have hr2_ne : r₂ ≠ 0 := by
    intro h0; rw [h0] at h2; exact hα1 (by linarith)
  have hr3_ne : r₃ ≠ 0 := by
    intro h0; rw [h0] at h3; nlinarith
  have hw_ne : r₁ * r₂ * r₃ ≠ 0 := mul_ne_zero (mul_ne_zero hr1_ne hr2_ne) hr3_ne
  have h4 : 1 - α ^ 4 = (r₁ * r₂ * r₃) ^ 2 := by
    calc 1 - α ^ 4 = (1 + α) * (1 - α) * (α ^ 2 + 1) := by ring
      _ = r₁ ^ 2 * r₂ ^ 2 * r₃ ^ 2 := by rw [h1, h2, h3]
      _ = (r₁ * r₂ * r₃) ^ 2 := by ring
  exact fermat_one_sub_pow4_not_sq hα0 hw_ne h4

/-! ## Section 2: Phase 11 Theorem 1 — Tangent Strong Triple Family 3-Torsion No-Go -/

/-- **Certificate (C)**: Exact square-completion identity for `K3(a, b, (a + b) / (1 - a * b))`.
    Pre-verified to exact 0 via SymPy (`data/phase15_lean_certificates.json`). -/
lemma K3_tangent_square_completion {a b : ℚ} (hab1 : 1 - a * b ≠ 0) :
    let α := a * b
    let s := a ^ 2 + b ^ 2
    4 * α ^ 4 * (1 - α) ^ 4 * K3 a b ((a + b) / (1 - a * b)) =
      (2 * α ^ 4 * s + (2 * α ^ 4 + 6 * α ^ 2 - 4)) ^ 2
        - 16 * (α - 1) ^ 4 * (α + 1) ^ 4 * (α ^ 2 + 1) := by
  dsimp only
  unfold K3
  field_simp [hab1]
  ring

/-- **Phase 11 Theorem 1 (Tangent Strong Triple Family 3-Torsion Complete No-Go)**:
    For any `a, b : ℚ` with `a * b ≠ 0`, `a * b ≠ 1`, `1 + a * b = r₁^2`, `1 - a * b = r₂^2`,
    we have `K3 a b ((a + b) / (1 - a * b)) ≠ 0`. -/
theorem phase11_thm1_tangent_strong_K3_ne_zero {a b r₁ r₂ : ℚ}
    (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1)
    (h1 : 1 + a * b = r₁ ^ 2) (h2 : 1 - a * b = r₂ ^ 2) :
    K3 a b ((a + b) / (1 - a * b)) ≠ 0 := by
  intro hK3
  set α := a * b
  set s := a ^ 2 + b ^ 2
  have h1mα : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hab1)
  have hsq := K3_tangent_square_completion (a := a) (b := b) h1mα
  dsimp only at hsq
  rw [hK3, mul_zero] at hsq
  by_cases hαm1 : α = -1
  · -- Edge case α = -1: (α + 1)^4 = 0, so 2*s + 4 = 0, contradicting s = a^2 + b^2 ≥ 0
    have hab_m1 : a * b = -1 := hαm1
    rw [hab_m1] at hsq
    have hs0 : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
    nlinarith
  · -- Main case α ≠ -1: solve for α^2 + 1 = □, then apply Fermat's Right Triangle Lemma
    have hαm1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hab1
    have hαp1_ne : α + 1 ≠ 0 := by intro h; exact hαm1 (by linarith)
    have hden_ne : 4 * (α - 1) ^ 2 * (α + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hαm1_ne)) (pow_ne_zero 2 hαp1_ne)
    set r₃ := (2 * α ^ 4 * s + (2 * α ^ 4 + 6 * α ^ 2 - 4)) / (4 * (α - 1) ^ 2 * (α + 1) ^ 2)
    have h3 : α ^ 2 + 1 = r₃ ^ 2 := by
      dsimp only [r₃]
      field_simp [hden_ne]
      dsimp only [α, s]
      linear_combination hsq
    exact fermat_one_add_and_sub_and_sq_add_one_false hab0 hab1 hαm1 h1 h2 h3

/-! ## Section 3: Phase 11 Theorem 2 — Reciprocal Strong Triple Family 3-Torsion No-Go -/

/-- Exact closed form of `K3(a, b, -1/b)`. -/
lemma K3_reciprocal_identity {a b : ℚ} (hb : b ≠ 0) :
    K3 a b (-1 / b) = (a - b) ^ 2 * (a * b + 1) ^ 2 / b ^ 2 := by
  unfold K3
  field_simp [hb]
  ring

/-- **Phase 11 Theorem 2 (Reciprocal Strong Triple Family 3-Torsion Positivity / No-Go)**:
    For any `a, b : ℚ` with `b ≠ 0`, `a ≠ b`, `a * b + 1 ≠ 0`, `K3(a, b, -1/b) > 0`. -/
theorem phase11_thm2_reciprocal_strong_K3_pos {a b : ℚ}
    (hb : b ≠ 0) (hab : a ≠ b) (hab1 : a * b + 1 ≠ 0) :
    0 < K3 a b (-1 / b) := by
  rw [K3_reciprocal_identity hb]
  have h1 : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have h2 : 0 < (a * b + 1) ^ 2 := sq_pos_of_ne_zero hab1
  have h3 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  exact div_pos (mul_pos h1 h2) h3

theorem phase11_thm2_reciprocal_strong_K3_ne_zero {a b : ℚ}
    (hb : b ≠ 0) (hab : a ≠ b) (hab1 : a * b + 1 ≠ 0) :
    K3 a b (-1 / b) ≠ 0 :=
  ne_of_gt (phase11_thm2_reciprocal_strong_K3_pos hb hab hab1)

/-! ## Section 4: Phase 11 Problem 1.15 Foundation Theorems -/

/-- **Problem 1.15 Route F1-inv No-Go**:
    For the tangent strong triple family (`1 + a*b = r₁^2`, `1 - a*b = r₂^2`, `a^2+1 = ra^2`, `b^2+1 = rb^2`),
    the symmetric 4th element `d = -1 / c = (a*b - 1) / (a + b)` can never satisfy both
    `a*d + 1 = s₁^2` and `b*d + 1 = s₂^2` over `ℚ` when `a*b ≠ 0, ±1` and `a + b ≠ 0`. -/
theorem phase11_F1_inv_nogo {a b ra rb r₁ r₂ s₁ s₂ : ℚ}
    (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1) (habm1 : a * b ≠ -1) (hapb : a + b ≠ 0)
    (hra : a ^ 2 + 1 = ra ^ 2) (hrb : b ^ 2 + 1 = rb ^ 2)
    (h1 : 1 + a * b = r₁ ^ 2) (h2 : 1 - a * b = r₂ ^ 2)
    (hs1 : a * ((a * b - 1) / (a + b)) + 1 = s₁ ^ 2)
    (hs2 : b * ((a * b - 1) / (a + b)) + 1 = s₂ ^ 2) : False := by
  have hra_ne : ra ≠ 0 := by intro h; rw [h] at hra; nlinarith
  have hrb_ne : rb ≠ 0 := by intro h; rw [h] at hrb; nlinarith
  have hprod : (a * ((a * b - 1) / (a + b)) + 1) * (b * ((a * b - 1) / (a + b)) + 1) =
      (a * b) * (a ^ 2 + 1) * (b ^ 2 + 1) / (a + b) ^ 2 := by
    field_simp [hapb]
    ring
  rw [hs1, hs2, hra, hrb] at hprod
  set u := s₁ * s₂ * (a + b) / (ra * rb)
  have hab_sq : a * b = u ^ 2 := by
    dsimp only [u]
    have hrr : ra * rb ≠ 0 := mul_ne_zero hra_ne hrb_ne
    field_simp [hrr, hapb] at hprod ⊢
    linarith
  have hu0 : u ≠ 0 := by
    intro hu; rw [hu, zero_pow (by decide : 2 ≠ 0)] at hab_sq; exact hab0 hab_sq
  have hr1_ne : r₁ ≠ 0 := by intro h; rw [h] at h1; exact habm1 (by linarith)
  have hr2_ne : r₂ ≠ 0 := by intro h; rw [h] at h2; exact hab1 (by linarith)
  have hw0 : r₁ * r₂ ≠ 0 := mul_ne_zero hr1_ne hr2_ne
  have h4 : 1 - u ^ 4 = (r₁ * r₂) ^ 2 := by
    calc 1 - u ^ 4 = 1 - (u ^ 2) ^ 2 := by ring
      _ = 1 - (a * b) ^ 2 := by rw [← hab_sq]
      _ = (1 + a * b) * (1 - a * b) := by ring
      _ = r₁ ^ 2 * r₂ ^ 2 := by rw [h1, h2]
      _ = (r₁ * r₂) ^ 2 := by ring
  exact fermat_one_sub_pow4_not_sq hu0 hw0 h4

/-- **Problem 1.15 Route F1-neg No-Go**:
    No nonzero rational `a` satisfies both `a^2 + 1 = □` and `a * (-a) + 1 = 1 - a^2 = □`. -/
theorem phase11_F1_neg_nogo {a ra s : ℚ}
    (ha : a ≠ 0) (hra : a ^ 2 + 1 = ra ^ 2) (hs : a * (-a) + 1 = s ^ 2) : False := by
  have hra_ne : ra ≠ 0 := by intro h; rw [h] at hra; nlinarith
  by_cases hs0 : s = 0
  · rw [hs0] at hs
    have ha2 : a ^ 2 = 1 := by linarith
    rw [ha2] at hra
    exact two_not_rat_sq ra (by linarith)
  · have hw_ne : ra * s ≠ 0 := mul_ne_zero hra_ne hs0
    have h4 : 1 - a ^ 4 = (ra * s) ^ 2 := by
      calc 1 - a ^ 4 = (a ^ 2 + 1) * (a * (-a) + 1) := by ring
        _ = ra ^ 2 * s ^ 2 := by rw [hra, hs]
        _ = (ra * s) ^ 2 := by ring
    exact fermat_one_sub_pow4_not_sq ha hw_ne h4

/-- **Problem 1.15 Route F1-rec No-Go**:
    The reciprocal 4th element `d = 1 / a` gives `a * d + 1 = 2`, which is never a rational square. -/
theorem phase11_F1_rec_nogo {a s : ℚ} (ha : a ≠ 0) (hs : a * (1 / a) + 1 = s ^ 2) : False := by
  have h2 : s ^ 2 = 2 := by
    have : a * (1 / a) = 1 := mul_one_div_cancel ha
    linarith
  exact two_not_rat_sq s h2

/-- **2-Torsion Involution Product Square-Kernel Invariance**:
    `τ_p(c) * τ_p(d) + 1 = (p^2 + 1) * (c * d + 1) / ((p * c + 1) * (p * d + 1))`. -/
theorem tau_p_prod_sq_kernel {p c d : ℚ} (hc : p * c + 1 ≠ 0) (hd : p * d + 1 ≠ 0) :
    tau p c * tau p d + 1 = (p ^ 2 + 1) * (c * d + 1) / ((p * c + 1) * (p * d + 1)) := by
  unfold tau
  field_simp [hc, hd]
  ring

/-- `τ_p` is an involution whenever `p * x + 1 ≠ 0` and `p * τ_p(x) + 1 ≠ 0`. -/
theorem tau_p_involution {p x : ℚ} (hx : p * x + 1 ≠ 0) :
    tau p (tau p x) = x := by
  unfold tau
  have hp2 : p ^ 2 + 1 ≠ 0 := by nlinarith
  have hden_eq : p * ((p - x) / (p * x + 1)) + 1 = (p ^ 2 + 1) / (p * x + 1) := by
    field_simp [hx]; ring
  rw [hden_eq]
  field_simp [hx, hp2]
  ring

/-- **Genus-0 Strong-Pair Family (`t_b = t_a + 1`) Identity**:
    For `t_a = (k^2 - 2) / (1 - 2*k)`, `t_b = t_a + 1`, `a = (t_a^2 - 1) / (2 * t_a)`,
    `b = (t_b^2 - 1) / (2 * t_b)`, we have `a^2 + 1 = □`, `b^2 + 1 = □`, and
    `a * b + 1 = ((k^2 - k + 2) / (2 * (2*k - 1)))^2`. -/
theorem tb_eq_ta_plus_1_strong_pair_identity (k : ℚ)
    (hk1 : 1 - 2 * k ≠ 0) (hk2 : k ^ 2 - 2 ≠ 0) (hk3 : k ^ 2 - 2 * k - 1 ≠ 0) :
    let ta := (k ^ 2 - 2) / (1 - 2 * k)
    let tb := ta + 1
    let a := (ta ^ 2 - 1) / (2 * ta)
    let b := (tb ^ 2 - 1) / (2 * tb)
    IsRatSquare (a ^ 2 + 1) ∧ IsRatSquare (b ^ 2 + 1) ∧
      a * b + 1 = ((k ^ 2 - k + 2) / (2 * (2 * k - 1))) ^ 2 := by
  dsimp only
  set ta := (k ^ 2 - 2) / (1 - 2 * k)
  set tb := ta + 1
  have hta : ta ≠ 0 := div_ne_zero hk2 hk1
  have htb : tb ≠ 0 := by
    have : tb = (k ^ 2 - 2 * k - 1) / (1 - 2 * k) := by
      dsimp only [tb, ta]; field_simp [hk1]; ring
    rw [this]
    exact div_ne_zero hk3 hk1
  have h2k1 : 2 * k - 1 ≠ 0 := by intro h; exact hk1 (by linarith)
  refine ⟨⟨(ta ^ 2 + 1) / (2 * ta), ?_⟩, ⟨(tb ^ 2 + 1) / (2 * tb), ?_⟩, ?_⟩
  · field_simp [hta]; ring
  · field_simp [htb]; ring
  · have hta_eq : ta = (k ^ 2 - 2) / (1 - 2 * k) := rfl
    have htb_eq : tb = (k ^ 2 - 2 * k - 1) / (1 - 2 * k) := by
      dsimp only [tb, ta]; field_simp [hk1]; ring
    field_simp [hta, htb, h2k1]
    rw [hta_eq, htb_eq]
    field_simp [hk1]
    ring

end RationalDiophantine.StrongK3
