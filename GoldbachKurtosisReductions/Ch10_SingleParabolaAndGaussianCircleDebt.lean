module

public import Mathlib
public import GoldbachKurtosisReductions.Ch8_TwoSidedLiouvillePolarization
public import GoldbachKurtosisReductions.Ch9_CentralWindowDebtAndRepayment

@[expose] public section

/-!
# Chapter 10: Single-Parabola Semiprime Compression (`a = J² - x²`) and Gaussian-Circle Local Debt (`x² + y² = 2(J² - m)`)

Formalizes the pre-`⌊√m⌋` intermediate-threshold geometric collapse of central-window semiprime debt
onto a single Fermat parabola and a single Gaussian circle (`0 sorry`, `0` warnings, standard axioms
`[propext, Classical.choice, Quot.sound]`):

Let `s = ⌊√m⌋`, `J = s + 1`, `P = t + 1` with `3 ≤ P ≤ J`, and choose the central window `[m - r, m + r]`
so that:
`s² < m - r` and `m + r < P * (2 * J + 2 - P)`.

1. **Theorem 10.1 (`rough_composite_single_parabola`):**
   Every `t`-rough composite integer `a ∈ [m - r, m + r]` (`¬ a.Prime`, `t < a.minFac`) lies on the
   **single Fermat parabola** `a = J² - x²`:
   `∃ x ≤ J - P, a + x² = J² ∧ (a : ℤ) = (J : ℤ)² - (x : ℤ)²`.

2. **Theorem 10.2 (`double_composite_debt_sum_two_squares`):**
   Every composite–composite pair `(a, 2m - a)` contributing to `N22_loc m t r` maps injectively onto
   a nonnegative integer point `(x, y) ∈ [0, J - P]²` on the **single Gaussian circle**:
   `x² + y² = 2 * (J² - m)`,
   yielding the explicit lattice-circle upper bound
   `N22_loc m t r ≤ #{(x, y) ∈ [0, J - P]² : x² + y² = 2 * (J² - m)}`.

3. **Theorem 10.3 (`even_midpoint_single_parabola_debt_zero`):**
   Whenever `Even m` (`2 ∣ m`, covering `31` of the `65` balloon survivors including `2m = 54,244`),
   both odd complements `a = J² - x²` and `2m - a = J² - y²` share the same residue modulo `4`, forcing
   `a + (2m - a) ≡ 2 (mod 4)` against `2m ≡ 0 (mod 4)`; hence **`N22_loc m t r = 0` unconditionally**
   already at the intermediate parabola threshold `t < ⌊√m⌋`!

4. **Theorem 10.4 (`debt_zero_of_three_mod_four_odd_valuation`):**
   Whenever `J² - m` has a prime divisor `p ≡ 3 (mod 4)` with odd multiplicity
   (`(J² - m).factorization p % 2 = 1`, covering another `26` of the `65` balloon survivors including
   `2m = 23,426` and `2m = 63,274`, so `57 / 65 = 87.7%` in total!), the Gaussian circle
   `x² + y² = 2 * (J² - m)` has **zero integer points** and **`N22_loc m t r = 0` unconditionally**!
-/

namespace GoldbachAcademic.Ch10SingleParabolaAndGaussianCircleDebt

open GoldbachAcademic.Ch8TwoSidedLiouvillePolarization
open GoldbachAcademic.Ch9CentralWindowDebtAndRepayment

/-! ## Section 10.1: Compression of All `t`-Rough Composites in `[m - r, m + r]` onto One Parabola -/

/-- For every `m : ℕ`, `m < (Nat.sqrt m + 1) ^ 2`. -/
theorem lt_succ_sqrt_sq (m : ℕ) : m < (Nat.sqrt m + 1) ^ 2 := by
  by_contra h_ge
  have hle : Nat.sqrt m + 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by nlinarith)
  omega

/-- **Theorem 10.1 (`rough_composite_single_parabola`):**
Let `s = Nat.sqrt m`, `J = s + 1`, and `P = t + 1`. If `3 ≤ P ≤ J`, `s ^ 2 < m - r`, and
`m + r < P * (2 * J + 2 - P)`, then every composite `a ∈ [m - r, m + r]` with `t < a.minFac`
satisfies `a + x ^ 2 = J ^ 2` (`(a : ℤ) = (J : ℤ) ^ 2 - (x : ℤ) ^ 2`) for some `x ≤ J - P`. -/
theorem rough_composite_single_parabola
    (m t r a : ℕ)
    (hP3 : 3 ≤ t + 1)
    (hPJ : t + 1 ≤ Nat.sqrt m + 1)
    (h_lo : (Nat.sqrt m) ^ 2 < m - r)
    (h_hi : m + r < (t + 1) * (2 * (Nat.sqrt m + 1) + 2 - (t + 1)))
    (ha_icc : a ∈ Finset.Icc (m - r) (m + r))
    (hna : ¬ a.Prime)
    (hma : t < a.minFac) :
    let J : ℕ := Nat.sqrt m + 1
    let P : ℕ := t + 1
    ∃ x : ℕ, x ≤ J - P ∧ a + x ^ 2 = J ^ 2 ∧ (a : ℤ) = (J : ℤ) ^ 2 - (x : ℤ) ^ 2 := by
  dsimp only
  set s := Nat.sqrt m
  set J := s + 1
  set P := t + 1
  rcases Finset.mem_Icc.mp ha_icc with ⟨ha_min, ha_max⟩
  have ha1 : 1 ≤ a := by omega
  have ha_ne1 : a ≠ 1 := by
    rintro rfl
    have hm1 : (1 : ℕ).minFac = 1 := Nat.dvd_one.mp (Nat.minFac_dvd 1)
    rw [hm1] at hma
    omega
  set u := a.minFac
  have hu : u.Prime := Nat.minFac_prime ha_ne1
  have hu_dvd : u ∣ a := Nat.minFac_dvd a
  have hu_ge_P : P ≤ u := by omega
  rcases hu_dvd with ⟨v, hv⟩
  have hv2 : 2 ≤ v := by
    by_cases hv0 : v = 0
    · subst hv0; omega
    · by_cases hv1 : v = 1
      · subst hv1; rw [mul_one] at hv; rw [hv] at hna; exact absurd hu hna
      · omega
  have hu_le_v : u ≤ v := by
    set w := v.minFac
    have hw : w.Prime := Nat.minFac_prime (by omega)
    have hw_dvd_v : w ∣ v := Nat.minFac_dvd v
    have hw_dvd_a : w ∣ a := by rw [hv]; exact dvd_mul_of_dvd_right hw_dvd_v u
    exact le_trans (Nat.minFac_le_of_dvd hw.two_le hw_dvd_a) (Nat.minFac_le (by omega))
  -- Both u and v are odd because 3 ≤ P ≤ a.minFac excludes 2 ∣ a
  have hnot_even_a : ¬ (2 ∣ a) := by
    intro h2a
    have hu_le2 : u ≤ 2 := Nat.minFac_le_of_dvd (by norm_num) h2a
    omega
  have hu_odd : u % 2 = 1 := by
    by_contra h_ev
    have h2u : 2 ∣ u := ⟨u / 2, by omega⟩
    exact hnot_even_a (by rw [hv]; exact dvd_mul_of_dvd_left h2u v)
  have hv_odd : v % 2 = 1 := by
    by_contra h_ev
    have h2v : 2 ∣ v := ⟨v / 2, by omega⟩
    exact hnot_even_a (by rw [hv]; exact dvd_mul_of_dvd_right h2v u)
  -- Set j = (u + v) / 2 and x = (v - u) / 2
  set j := (u + v) / 2
  set x := (v - u) / 2
  have hv_eq : v = u + 2 * x := by omega
  have hj_eq : j = u + x := by omega
  have h_parab_j : a + x ^ 2 = j ^ 2 := by
    rw [hv, hv_eq, hj_eq]
    ring
  -- Lower bound J ≤ j from s^2 < a ≤ j^2
  have hJ_le_j : J ≤ j := by
    have hs2_lt_j2 : s ^ 2 < j ^ 2 := by omega
    by_contra h_not
    have hj_le_s : j ≤ s := by omega
    have hj2_le_s2 : j ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hj_le_s 2
    omega
  -- Upper bound j ≤ J from a ≤ m + r < P * (2 * J + 2 - P)
  have hj_le_J : j ≤ J := by
    by_contra h_gt
    have hj_ge : J + 1 ≤ j := by omega
    have huv_ge : 2 * J + 2 ≤ u + v := by omega
    by_cases hu_le : u ≤ J + 1
    · have hv_ge : 2 * J + 2 - u ≤ v := by omega
      have huv_prod : u * (2 * J + 2 - u) ≤ u * v := Nat.mul_le_mul_left u hv_ge
      have hP_le_u_prod : P * (2 * J + 2 - P) ≤ u * (2 * J + 2 - u) := by
        have h_z :
            ((P * (2 * J + 2 - P) : ℕ) : ℤ) ≤ ((u * (2 * J + 2 - u) : ℕ) : ℤ) := by
          have hP_sub : ((2 * J + 2 - P : ℕ) : ℤ) = 2 * (J : ℤ) + 2 - (P : ℤ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hu_sub : ((2 * J + 2 - u : ℕ) : ℤ) = 2 * (J : ℤ) + 2 - (u : ℤ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast
          rw [hP_sub, hu_sub]
          have h1 : (0 : ℤ) ≤ (u : ℤ) - (P : ℤ) := by
            have : (P : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_ge_P
            linarith
          have h2 : (0 : ℤ) ≤ 2 * (J : ℤ) + 2 - (u : ℤ) - (P : ℤ) := by
            have hu_z : (u : ℤ) ≤ (J : ℤ) + 1 := by exact_mod_cast hu_le
            have hP_z : (P : ℤ) ≤ (J : ℤ) := by exact_mod_cast hPJ
            linarith
          have h_alg :
              (u : ℤ) * (2 * (J : ℤ) + 2 - (u : ℤ)) - (P : ℤ) * (2 * (J : ℤ) + 2 - (P : ℤ)) =
                ((u : ℤ) - (P : ℤ)) * (2 * (J : ℤ) + 2 - (u : ℤ) - (P : ℤ)) := by
            ring
          have h_nn : (0 : ℤ) ≤ ((u : ℤ) - (P : ℤ)) * (2 * (J : ℤ) + 2 - (u : ℤ) - (P : ℤ)) :=
            mul_nonneg h1 h2
          linarith
        exact_mod_cast h_z
      omega
    · have hu_ge_J2 : J + 2 ≤ u := by omega
      have huv_ge_sq : (J + 2) * (J + 2) ≤ u * v :=
        Nat.mul_le_mul hu_ge_J2 (le_trans hu_ge_J2 hu_le_v)
      have hP_lt_sq : P * (2 * J + 2 - P) < (J + 2) * (J + 2) := by
        have h_z :
            ((P * (2 * J + 2 - P) : ℕ) : ℤ) < (((J + 2) * (J + 2) : ℕ) : ℤ) := by
          have hP_sub : ((2 * J + 2 - P : ℕ) : ℤ) = 2 * (J : ℤ) + 2 - (P : ℤ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast
          rw [hP_sub]
          have h_alg2 :
              ((J : ℤ) + 2) * ((J : ℤ) + 2) - (P : ℤ) * (2 * (J : ℤ) + 2 - (P : ℤ)) =
                ((J : ℤ) + 1 - (P : ℤ)) ^ 2 + 2 * (J : ℤ) + 3 := by
            ring
          have h_sq_nn : (0 : ℤ) ≤ ((J : ℤ) + 1 - (P : ℤ)) ^ 2 := sq_nonneg _
          have hJ_nn : (0 : ℤ) ≤ (J : ℤ) := Nat.cast_nonneg J
          linarith
        exact_mod_cast h_z
      omega
  have hj_eq_J : j = J := le_antisymm hj_le_J hJ_le_j
  have ha_J2 : a + x ^ 2 = J ^ 2 := by rwa [hj_eq_J] at h_parab_j
  have hx_le : x ≤ J - P := by omega
  have ha_int : (a : ℤ) = (J : ℤ) ^ 2 - (x : ℤ) ^ 2 := by
    have hz : (a : ℤ) + (x : ℤ) ^ 2 = (J : ℤ) ^ 2 := by exact_mod_cast ha_J2
    linarith
  exact ⟨x, hx_le, ha_J2, ha_int⟩

/-! ## Section 10.2: Double-Composite Debt Turns into Lattice Points on One Gaussian Circle -/

/-- Nonnegative integer lattice points `(x, y) ∈ [0, J - P]²` on the Gaussian circle
`x² + y² = 2 * (J² - m)`. -/
def gaussianDebtCircle (m t : ℕ) : Finset (ℕ × ℕ) :=
  let J := Nat.sqrt m + 1
  let P := t + 1
  let box := Finset.Icc 0 (J - P)
  (box ×ˢ box).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = 2 * (J ^ 2 - m))

/-- **Theorem 10.2 (`double_composite_debt_sum_two_squares`):**
Under the single-parabola window conditions (`3 ≤ t + 1 ≤ ⌊√m⌋ + 1`, `⌊√m⌋² < m - r`,
`m + r < (t + 1)(2(⌊√m⌋ + 1) + 2 - (t + 1))`):
1. Every composite–composite shift `a` in `centralRough m t r` satisfies
   `a + x² = J²`, `(2m - a) + y² = J²`, and **`x² + y² = 2 * (J² - m)`** with `x, y ≤ J - P`;
2. `N22_loc m t r ≤ (gaussianDebtCircle m t).card`. -/
theorem double_composite_debt_sum_two_squares
    (m t r : ℕ)
    (hP3 : 3 ≤ t + 1)
    (hPJ : t + 1 ≤ Nat.sqrt m + 1)
    (h_lo : (Nat.sqrt m) ^ 2 < m - r)
    (h_hi : m + r < (t + 1) * (2 * (Nat.sqrt m + 1) + 2 - (t + 1))) :
    let J : ℕ := Nat.sqrt m + 1
    let P : ℕ := t + 1
    (∀ a ∈ (centralRough m t r).filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime),
      ∃ x y : ℕ,
        x ≤ J - P ∧ y ≤ J - P ∧
        a + x ^ 2 = J ^ 2 ∧ (2 * m - a) + y ^ 2 = J ^ 2 ∧
        x ^ 2 + y ^ 2 = 2 * (J ^ 2 - m)) ∧
    N22_loc m t r ≤ (gaussianDebtCircle m t).card := by
  dsimp only
  set J := Nat.sqrt m + 1
  set P := t + 1
  have hm_lt_J2 : m < J ^ 2 := lt_succ_sqrt_sq m
  have hr_lt_m : r < m := by omega
  have h_pointwise :
      ∀ a ∈ (centralRough m t r).filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime),
        ∃ x y : ℕ,
          x ≤ J - P ∧ y ≤ J - P ∧
          a + x ^ 2 = J ^ 2 ∧ (2 * m - a) + y ^ 2 = J ^ 2 ∧
          x ^ 2 + y ^ 2 = 2 * (J ^ 2 - m) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_c, hna, hnb⟩
    unfold centralRough at ha_c
    rcases Finset.mem_filter.mp ha_c with ⟨ha_icc, hma, hmb⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨ha_min, ha_max⟩
    have hb_icc : 2 * m - a ∈ Finset.Icc (m - r) (m + r) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases rough_composite_single_parabola m t r a hP3 hPJ h_lo h_hi ha_icc hna hma with
      ⟨x, hx_le, hax, _⟩
    rcases rough_composite_single_parabola m t r (2 * m - a) hP3 hPJ h_lo h_hi hb_icc hnb hmb with
      ⟨y, hy_le, hby, _⟩
    have h_circle : x ^ 2 + y ^ 2 = 2 * (J ^ 2 - m) := by
      have hsum : (a + (2 * m - a)) + (x ^ 2 + y ^ 2) = 2 * (J ^ 2) := by linarith
      have hab : a + (2 * m - a) = 2 * m := by omega
      have hJ2_split : J ^ 2 = m + (J ^ 2 - m) := by omega
      linarith
    exact ⟨x, y, hx_le, hy_le, hax, hby, h_circle⟩
  refine ⟨h_pointwise, ?_⟩
  unfold N22_loc gaussianDebtCircle
  set S22 := (centralRough m t r).filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime)
  apply Finset.card_le_card_of_injOn
    (fun a => (Nat.sqrt (J ^ 2 - a), Nat.sqrt (J ^ 2 - (2 * m - a))))
  · intro a ha
    dsimp only
    rcases h_pointwise a ha with ⟨x, y, hx_le, hy_le, hax, hby, hcirc⟩
    have hx_eq : Nat.sqrt (J ^ 2 - a) = x := by
      have hsq : x ^ 2 = x * x := sq x
      have h1 : J ^ 2 - a = x * x := by omega
      rw [h1, Nat.sqrt_eq]
    have hy_eq : Nat.sqrt (J ^ 2 - (2 * m - a)) = y := by
      have hsq : y ^ 2 = y * y := sq y
      have h1 : J ^ 2 - (2 * m - a) = y * y := by omega
      rw [h1, Nat.sqrt_eq]
    rw [hx_eq, hy_eq]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx_le⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy_le⟩⟩, hcirc⟩
  · intro a1 ha1 a2 ha2 heq
    dsimp only at heq
    have hfst := congr_arg Prod.fst heq
    rcases h_pointwise a1 ha1 with ⟨x1, _, _, _, hax1, _, _⟩
    rcases h_pointwise a2 ha2 with ⟨x2, _, _, _, hax2, _, _⟩
    have hx1_eq : Nat.sqrt (J ^ 2 - a1) = x1 := by
      have hsq : x1 ^ 2 = x1 * x1 := sq x1
      have h1 : J ^ 2 - a1 = x1 * x1 := by omega
      rw [h1, Nat.sqrt_eq]
    have hx2_eq : Nat.sqrt (J ^ 2 - a2) = x2 := by
      have hsq : x2 ^ 2 = x2 * x2 := sq x2
      have h1 : J ^ 2 - a2 = x2 * x2 := by omega
      rw [h1, Nat.sqrt_eq]
    rw [hx1_eq, hx2_eq] at hfst
    dsimp only at hfst
    rw [hfst] at hax1
    omega

/-! ## Section 10.3: Even-Midpoint Mod-4 Annihilation (`Even m ⟹ N22_loc = 0`) -/

/-- **Theorem 10.3 (`even_midpoint_single_parabola_debt_zero`):**
Whenever `Even m` (`2 ∣ m`), under the single-parabola window conditions, `N22_loc m t r = 0`
and `0 ≤ D_central m t r` unconditionally (because any two odd integers on the single parabola
`J² - x²` and `J² - y²` share the same residue modulo `4`, summing to `2 (mod 4)` whereas
`2m ≡ 0 (mod 4)`). -/
theorem even_midpoint_single_parabola_debt_zero
    (m t r : ℕ)
    (hP3 : 3 ≤ t + 1)
    (hPJ : t + 1 ≤ Nat.sqrt m + 1)
    (h_lo : (Nat.sqrt m) ^ 2 < m - r)
    (h_hi : m + r < (t + 1) * (2 * (Nat.sqrt m + 1) + 2 - (t + 1)))
    (heven : Even m) :
    N22_loc m t r = 0 ∧ 0 ≤ D_central m t r := by
  have h_zero : N22_loc m t r = 0 := by
    unfold N22_loc
    apply Finset.card_eq_zero.mpr
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    rcases (double_composite_debt_sum_two_squares m t r hP3 hPJ h_lo h_hi).1 a ha with
      ⟨x, y, _, _, hax, hby, _⟩
    rcases Finset.mem_filter.mp ha with ⟨ha_c, _, _⟩
    rcases Finset.mem_filter.mp ha_c with ⟨ha_icc, hma, hmb⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨_, ha_max⟩
    have hr_lt_m : r < m := by omega
    have ha_odd : a % 2 = 1 := by
      by_contra h_ev
      have h2a : 2 ∣ a := ⟨a / 2, by omega⟩
      have hmin2 : a.minFac ≤ 2 := Nat.minFac_le_of_dvd (by norm_num) h2a
      omega
    have hb_odd : (2 * m - a) % 2 = 1 := by
      by_contra h_ev
      have h2b : 2 ∣ (2 * m - a) := ⟨(2 * m - a) / 2, by omega⟩
      have hmin2 : (2 * m - a).minFac ≤ 2 := Nat.minFac_le_of_dvd (by norm_num) h2b
      omega
    set J := Nat.sqrt m + 1
    rcases heven with ⟨km, hkm⟩
    -- Modulo 4 parity of squares: s^2 % 4 = 0 if s even, 1 if s odd
    have sq_mod4 : ∀ z : ℕ, (z % 2 = 0 → (z ^ 2) % 4 = 0) ∧ (z % 2 = 1 → (z ^ 2) % 4 = 1) := by
      intro z
      set qz := z / 2
      constructor <;> intro hz
      · have h2 : z = 2 * qz := by omega
        have h4 : z ^ 2 = 4 * (qz ^ 2) := by rw [h2]; ring
        omega
      · have h2 : z = 2 * qz + 1 := by omega
        have h4 : z ^ 2 = 4 * (qz ^ 2 + qz) + 1 := by rw [h2]; ring
        omega
    by_cases hJ_ev : J % 2 = 0
    · have hJ4 : (J ^ 2) % 4 = 0 := (sq_mod4 J).1 hJ_ev
      have hx_odd : x % 2 = 1 := by
        by_contra hx_ev
        have hx4 : (x ^ 2) % 4 = 0 := (sq_mod4 x).1 (by omega)
        omega
      have hy_odd : y % 2 = 1 := by
        by_contra hy_ev
        have hy4 : (y ^ 2) % 4 = 0 := (sq_mod4 y).1 (by omega)
        omega
      have hx4 : (x ^ 2) % 4 = 1 := (sq_mod4 x).2 hx_odd
      have hy4 : (y ^ 2) % 4 = 1 := (sq_mod4 y).2 hy_odd
      omega
    · have hJ4 : (J ^ 2) % 4 = 1 := (sq_mod4 J).2 (by omega)
      have hx_ev : x % 2 = 0 := by
        by_contra hx_odd
        have hx4 : (x ^ 2) % 4 = 1 := (sq_mod4 x).2 (by omega)
        omega
      have hy_ev : y % 2 = 0 := by
        by_contra hy_odd
        have hy4 : (y ^ 2) % 4 = 1 := (sq_mod4 y).2 (by omega)
        omega
      have hx4 : (x ^ 2) % 4 = 0 := (sq_mod4 x).1 hx_ev
      have hy4 : (y ^ 2) % 4 = 0 := (sq_mod4 y).1 hy_ev
      omega
  refine ⟨h_zero, ?_⟩
  unfold D_central
  rw [h_zero]
  omega

/-! ## Section 10.4: Fermat `p ≡ 3 (mod 4)` Odd-Valuation Annihilation (`N22_loc = 0`) -/

/-- If a prime `p ≡ 3 (mod 4)` divides `x² + y²`, then `p ∣ x` and `p ∣ y`. -/
theorem prime_three_mod_four_dvd_add_sq
    {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hdvd : p ∣ x ^ 2 + y ^ 2) :
    p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hy_dvd : p ∣ y := by
    by_contra hnot_y
    have hnot_x : ¬ (p ∣ x) := by
      intro hx_d
      rcases hx_d with ⟨kx, rfl⟩
      rcases hdvd with ⟨kd, hkd⟩
      have hle2 : p * kx ^ 2 ≤ kd := by
        by_contra hlt
        have hmul_lt : p * kd < p * (p * kx ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        nlinarith
      have hkd_split : kd = p * kx ^ 2 + (kd - p * kx ^ 2) := by omega
      have h_eq : p * (p * kx ^ 2) + y ^ 2 = p * (p * kx ^ 2) + p * (kd - p * kx ^ 2) := by
        calc p * (p * kx ^ 2) + y ^ 2
            = (p * kx) ^ 2 + y ^ 2 := by ring
          _ = p * kd := hkd
          _ = p * (p * kx ^ 2 + (kd - p * kx ^ 2)) := by rw [← hkd_split]
          _ = p * (p * kx ^ 2) + p * (kd - p * kx ^ 2) := by ring
      have hy2_dvd : p ∣ y ^ 2 := ⟨kd - p * kx ^ 2, Nat.add_left_cancel h_eq⟩
      exact hnot_y (hp.dvd_of_dvd_pow hy2_dvd)
    have hx0 : (x : ZMod p) ≠ 0 := fun h0 => hnot_x ((ZMod.natCast_eq_zero_iff x p).mp h0)
    have hy0 : (y : ZMod p) ≠ 0 := fun h0 => hnot_y ((ZMod.natCast_eq_zero_iff y p).mp h0)
    let ux : (ZMod p)ˣ := Units.mk0 (x : ZMod p) hx0
    let uy : (ZMod p)ˣ := Units.mk0 (y : ZMod p) hy0
    have hord_x : orderOf ux ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hord_x
    have hux_pow : ux ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_x
    have hx_pow : (x : ZMod p) ^ (p - 1) = 1 := by
      have := congr_arg Units.val hux_pow; simpa [ux] using this
    have hord_y : orderOf uy ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hord_y
    have huy_pow : uy ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_y
    have hy_pow : (y : ZMod p) ^ (p - 1) = 1 := by
      have := congr_arg Units.val huy_pow; simpa [uy] using this
    have hxy_z : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hxy_z
    have hx2_eq : (x : ZMod p) ^ 2 = (-1 : ZMod p) * ((y : ZMod p) ^ 2) := by
      linear_combination hxy_z
    set k := 2 * (p / 4) + 1
    have hp1_eq : p - 1 = 2 * k := by omega
    have hlhs : ((x : ZMod p) ^ 2) ^ k = 1 := by
      rw [← pow_mul, ← hp1_eq, hx_pow]
    have hrhs : ((-1 : ZMod p) * ((y : ZMod p) ^ 2)) ^ k = -1 := by
      rw [mul_pow, ← pow_mul, ← hp1_eq, hy_pow, mul_one]
      dsimp only [k]
      have hneg1_sq : (-1 : ZMod p) ^ 2 = 1 := by ring
      rw [pow_add, pow_mul, hneg1_sq, one_pow, pow_one, one_mul]
    have h1_neg1 : (1 : ZMod p) = -1 :=
      hlhs.symm.trans ((congrArg (· ^ k) hx2_eq).trans hrhs)
    have h2_zero : ((2 : ℕ) : ZMod p) = 0 := by
      have h_add : (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := congrArg (· + 1) h1_neg1
      calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = (-1 : ZMod p) + 1 := h_add
        _ = 0 := by ring
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2_zero
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd2
    omega
  refine ⟨?_, hy_dvd⟩
  rcases hy_dvd with ⟨ky, rfl⟩
  rcases hdvd with ⟨kd, hkd⟩
  have hle2 : p * ky ^ 2 ≤ kd := by
    by_contra hlt
    have hmul_lt : p * kd < p * (p * ky ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    nlinarith
  have hkd_split : kd = p * ky ^ 2 + (kd - p * ky ^ 2) := by omega
  have h_eq : x ^ 2 + p * (p * ky ^ 2) = p * (kd - p * ky ^ 2) + p * (p * ky ^ 2) := by
    calc x ^ 2 + p * (p * ky ^ 2)
        = x ^ 2 + (p * ky) ^ 2 := by ring
      _ = p * kd := hkd
      _ = p * (p * ky ^ 2 + (kd - p * ky ^ 2)) := by rw [← hkd_split]
      _ = p * (kd - p * ky ^ 2) + p * (p * ky ^ 2) := by ring
  have hx2_dvd : p ∣ x ^ 2 := ⟨kd - p * ky ^ 2, Nat.add_right_cancel h_eq⟩
  exact hp.dvd_of_dvd_pow hx2_dvd

/-- No positive integer `K` with odd valuation at a prime `p ≡ 3 (mod 4)` is a sum of two squares. -/
theorem no_sum_two_squares_of_three_mod_four_odd_valuation
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ K : ℕ, 1 ≤ K → K.factorization p % 2 = 1 → ∀ x y : ℕ, x ^ 2 + y ^ 2 ≠ K := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro hK1 hodd x y hxy
    have hp_mem : p ∈ K.primeFactors := by
      by_contra hnot
      have h0 := factorization_zero_of_not_mem_primeFactors hnot
      omega
    have hp_dvd_K : p ∣ K := Nat.dvd_of_mem_primeFactors hp_mem
    rw [← hxy] at hp_dvd_K
    rcases prime_three_mod_four_dvd_add_sq hp hp4 hp_dvd_K with ⟨⟨x1, rfl⟩, ⟨y1, rfl⟩⟩
    set M := x1 ^ 2 + y1 ^ 2
    have hK_eq : K = p ^ 2 * M := by
      rw [← hxy]; ring
    have hM1 : 1 ≤ M := by
      by_cases hM0 : M = 0
      · exfalso; rw [hM0, mul_zero] at hK_eq; omega
      · exact Nat.pos_of_ne_zero hM0
    have hp2_ge4 : 4 ≤ p ^ 2 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hM_lt : M < K := by
      rw [hK_eq]; nlinarith
    have hfp_p2 : (p ^ 2).factorization p = 2 := by
      have h1 := factorization_mul_of_prime
        (le_trans (by norm_num) hp.two_le) (le_trans (by norm_num) hp.two_le) hp
      have hp_f1 : p.factorization p = 1 :=
        factorization_eq_of_extract hp (le_trans (by norm_num) hp.two_le)
          (fun hd => hp.ne_one (Nat.dvd_one.mp hd)) (by ring)
      have hsq : p ^ 2 = p * p := sq p
      rw [hsq, h1, hp_f1]
    have hfp_K : K.factorization p = 2 + M.factorization p := by
      rw [hK_eq, factorization_mul_of_prime (by omega) hM1 hp, hfp_p2]
    have hM_odd : M.factorization p % 2 = 1 := by omega
    exact ih M hM_lt hM1 hM_odd x1 y1 rfl

/-- **Theorem 10.4 (`debt_zero_of_three_mod_four_odd_valuation`):**
Under the single-parabola window conditions, if `(J² - m)` (`J = Nat.sqrt m + 1`) has any prime
factor `p ≡ 3 (mod 4)` with odd valuation `(J² - m).factorization p % 2 = 1`, then the Gaussian
circle `gaussianDebtCircle m t` is empty, **`N22_loc m t r = 0`**, and **`0 ≤ D_central m t r`**. -/
theorem debt_zero_of_three_mod_four_odd_valuation
    (m t r p : ℕ)
    (hP3 : 3 ≤ t + 1)
    (hPJ : t + 1 ≤ Nat.sqrt m + 1)
    (h_lo : (Nat.sqrt m) ^ 2 < m - r)
    (h_hi : m + r < (t + 1) * (2 * (Nat.sqrt m + 1) + 2 - (t + 1)))
    (hp : p.Prime)
    (hp4 : p % 4 = 3)
    (hodd : ((Nat.sqrt m + 1) ^ 2 - m).factorization p % 2 = 1) :
    (gaussianDebtCircle m t).card = 0 ∧ N22_loc m t r = 0 ∧ 0 ≤ D_central m t r := by
  set J := Nat.sqrt m + 1
  have hm_lt_J2 : m < J ^ 2 := lt_succ_sqrt_sq m
  have hdiff1 : 1 ≤ J ^ 2 - m := by omega
  have hK1 : 1 ≤ 2 * (J ^ 2 - m) := by omega
  have hnot_p2 : p ∉ (2 : ℕ).primeFactors := by
    intro hmem
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hf2 : (2 : ℕ).factorization p = 0 := factorization_zero_of_not_mem_primeFactors hnot_p2
  have hK_odd : (2 * (J ^ 2 - m)).factorization p % 2 = 1 := by
    rw [factorization_mul_of_prime (by norm_num) hdiff1 hp, hf2, zero_add]
    exact hodd
  have h_circ_zero : (gaussianDebtCircle m t).card = 0 := by
    unfold gaussianDebtCircle
    apply Finset.card_eq_zero.mpr
    ext xy
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, h_eq⟩
    exact no_sum_two_squares_of_three_mod_four_odd_valuation hp hp4
      (2 * (J ^ 2 - m)) hK1 hK_odd xy.1 xy.2 h_eq
  have h_le := (double_composite_debt_sum_two_squares m t r hP3 hPJ h_lo h_hi).2
  have h_n22_zero : N22_loc m t r = 0 := by omega
  refine ⟨h_circ_zero, h_n22_zero, ?_⟩
  unfold D_central
  rw [h_n22_zero]
  omega

end GoldbachAcademic.Ch10SingleParabolaAndGaussianCircleDebt

namespace GoldbachKurtosisReductions

open GoldbachAcademic.Ch9CentralWindowDebtAndRepayment
open GoldbachAcademic.Ch10SingleParabolaAndGaussianCircleDebt

/-- **Theorem 1.14:** Proof matching `Challenge.lean` (Chapter 10 single-parabola compression
`a + x² = J²` of all `t`-rough composites in `[m - r, m + r]`, injection of double-composite debt
onto the Gaussian circle `x² + y² = 2(J² - m)` in `[0, J - P]²`, unconditional debt annihilation
`N22_loc = 0` for all `Even m`, and unconditional debt annihilation `N22_loc = 0` whenever `J² - m`
has a prime `p ≡ 3 (mod 4)` with odd multiplicity). -/
theorem single_parabola_semiprime_compression_and_gaussian_circle_debt
    (m t r a p : ℕ)
    (hP3 : 3 ≤ t + 1)
    (hPJ : t + 1 ≤ Nat.sqrt m + 1)
    (h_lo : (Nat.sqrt m) ^ 2 < m - r)
    (h_hi : m + r < (t + 1) * (2 * (Nat.sqrt m + 1) + 2 - (t + 1))) :
    let J : ℕ := Nat.sqrt m + 1
    let P : ℕ := t + 1
    let centralRough : Finset ℕ :=
      (Finset.Icc (m - r) (m + r)).filter (fun k => t < k.minFac ∧ t < (2 * m - k).minFac)
    let N22_loc : ℕ :=
      (centralRough.filter (fun k => ¬ k.Prime ∧ ¬ (2 * m - k).Prime)).card
    let box : Finset ℕ := Finset.Icc 0 (J - P)
    let gaussianCircle : Finset (ℕ × ℕ) :=
      (box ×ˢ box).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 = 2 * (J ^ 2 - m))
    (a ∈ Finset.Icc (m - r) (m + r) → ¬ a.Prime → t < a.minFac →
      ∃ x : ℕ, x ≤ J - P ∧ a + x ^ 2 = J ^ 2 ∧ (a : ℤ) = (J : ℤ) ^ 2 - (x : ℤ) ^ 2) ∧
    (∀ k ∈ centralRough.filter (fun k => ¬ k.Prime ∧ ¬ (2 * m - k).Prime),
      ∃ x y : ℕ, x ≤ J - P ∧ y ≤ J - P ∧
        k + x ^ 2 = J ^ 2 ∧ (2 * m - k) + y ^ 2 = J ^ 2 ∧
        x ^ 2 + y ^ 2 = 2 * (J ^ 2 - m)) ∧
    N22_loc ≤ gaussianCircle.card ∧
    (Even m → N22_loc = 0) ∧
    (p.Prime → p % 4 = 3 → (J ^ 2 - m).factorization p % 2 = 1 →
      gaussianCircle.card = 0 ∧ N22_loc = 0) := by
  dsimp only
  rcases double_composite_debt_sum_two_squares m t r hP3 hPJ h_lo h_hi with ⟨h_pts, h_card⟩
  refine ⟨?_, h_pts, h_card, ?_, ?_⟩
  · intro ha_icc hna hma
    exact rough_composite_single_parabola m t r a hP3 hPJ h_lo h_hi ha_icc hna hma
  · intro hev
    exact (even_midpoint_single_parabola_debt_zero m t r hP3 hPJ h_lo h_hi hev).1
  · intro hp hp4 hodd
    rcases debt_zero_of_three_mod_four_odd_valuation m t r p hP3 hPJ h_lo h_hi hp hp4 hodd with
      ⟨hc0, hn0, _⟩
    exact ⟨hc0, hn0⟩

end GoldbachKurtosisReductions

end
