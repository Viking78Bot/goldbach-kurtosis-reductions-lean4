module

public import Mathlib
public import GoldbachKurtosisReductions.Ch7_EdgeSemiprimeNegligibility
public import GoldbachKurtosisReductions.Ch7B_TwoFormCRT

@[expose] public section

/-!
# Chapter 7C: Explicit Two-Form Selberg Weights, Exact Diagonalization, and `z⁴` Remainder Bound

Constructs the explicit Selberg weights for `1 ≤ z < u` (`u` prime):
`λ_d = (μ(d) / (g(d) J(z))) ∑_{k ≤ z, d ∣ k, k sqfree} h(k)` on squarefree `d ≤ z` (`0` otherwise),
and proves unconditionally:
1. `selbergLambda m z 1 = 1` and `|selbergLambda m z d| ≤ d / ρ(d)`.
2. Exact diagonal projection `∑_{d ≤ z, r ∣ d} λ_d g(d) = μ(r) h(r) / J(z)` and quadratic-form
   identity `∑_{d, e ≤ z} λ_d λ_e g(lcm(d, e)) = 1 / J(z)`.
3. Remainder bound `|∑_{d, e ≤ z} λ_d λ_e R_{d, e}| ≤ z⁴` whenever `|R_{d, e}| ≤ ρ(lcm(d, e))`.
4. Combining `selberg_two_form_fiber_upper_bound` (`Ch7`) with `interval_two_form_count_approx` (`Ch7B`):
   `(F_u m u : ℝ) ≤ 1 + ((2 * m : ℝ) / (u : ℝ)) / J_selberg m z + (z : ℝ) ^ 4`.
-/

namespace GoldbachAcademic.Ch7CSelbergDiagonalization

open GoldbachAcademic.Ch7EdgeSemiprimeNegligibility
open GoldbachAcademic.Ch7BTwoFormCRT

/-! ## Section 7C.1: Explicit Selberg Weights, Unit Normalization, and Pointwise Bound -/

/-- Explicit Selberg upper-sieve weights supported on `sqfreeUpTo z`. -/
noncomputable def selbergLambda (m z d : ℕ) : ℝ :=
  if d ∈ sqfreeUpTo z then
    (muSqfree d / (gSieve m d * J_selberg m z)) *
      ∑ k ∈ (sqfreeUpTo z).filter (fun k => d ∣ k), hSieve m k
  else 0

theorem muSqfree_one : muSqfree 1 = 1 := by
  unfold muSqfree
  simp

theorem muSqfree_sq {d : ℕ} (hsq : Squarefree d) : (muSqfree d) ^ 2 = 1 := by
  unfold muSqfree
  simp only [hsq, ↓reduceIte]
  rw [← pow_mul, mul_comm]
  simp

theorem abs_muSqfree_eq_one {d : ℕ} (hsq : Squarefree d) : |muSqfree d| = 1 := by
  unfold muSqfree
  simp [hsq]

theorem muSqfree_mul_of_coprime {d1 d2 : ℕ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hsq1 : Squarefree d1) (hsq2 : Squarefree d2) (hcop : Nat.Coprime d1 d2) :
    Squarefree (d1 * d2) ∧ muSqfree (d1 * d2) = muSqfree d1 * muSqfree d2 := by
  have hsq12 : Squarefree (d1 * d2) := by
    intro x hx
    by_cases hu : IsUnit x
    · exact hu
    · have hx_ne1 : x ≠ 1 := mt Nat.isUnit_iff.mpr hu
      by_cases hx0 : x = 0
      · subst hx0; simp at hx; omega
      · set p := x.minFac
        have hp : p.Prime := Nat.minFac_prime hx_ne1
        have hp_x : p ∣ x := Nat.minFac_dvd x
        have hpp_xx : p * p ∣ x * x := Nat.mul_dvd_mul hp_x hp_x
        have hpp_12 : p * p ∣ d1 * d2 := dvd_trans hpp_xx hx
        have hp_12 : p ∣ d1 * d2 := dvd_trans (dvd_mul_right p p) hpp_12
        rcases hp.dvd_mul.mp hp_12 with hp1 | hp2
        · have hnot2 : ¬ (p ∣ d2) := fun hp2' =>
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2')
          have hcop_p2 : Nat.Coprime p d2 := hp.coprime_iff_not_dvd.mpr hnot2
          have hcop_pp2 : Nat.Coprime (p * p) d2 := hcop_p2.mul_left hcop_p2
          have hpp1 : p * p ∣ d1 := hcop_pp2.dvd_of_dvd_mul_right hpp_12
          exact absurd (hsq1 p hpp1) (mt Nat.isUnit_iff.mp hp.ne_one)
        · have hnot1 : ¬ (p ∣ d1) := fun hp1' =>
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp1' hp2)
          have hcop_p1 : Nat.Coprime p d1 := hp.coprime_iff_not_dvd.mpr hnot1
          have hcop_pp1 : Nat.Coprime (p * p) d1 := hcop_p1.mul_left hcop_p1
          have hpp2 : p * p ∣ d2 := hcop_pp1.dvd_of_dvd_mul_left hpp_12
          exact absurd (hsq2 p hpp2) (mt Nat.isUnit_iff.mp hp.ne_one)
  refine ⟨hsq12, ?_⟩
  unfold muSqfree
  simp only [hsq12, hsq1, hsq2, ↓reduceIte]
  rw [primeFactors_mul_eq_union hd1 hd2,
    Finset.card_union_of_disjoint (disjoint_primeFactors_of_coprime hcop), pow_add]

/-- **Theorem 7C.1:** `λ₁ = 1` for `1 ≤ z`. -/
theorem selbergLambda_one (m : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    selbergLambda m z 1 = 1 := by
  unfold selbergLambda
  have h1 : 1 ∈ sqfreeUpTo z := one_mem_sqfreeUpTo hz
  simp only [h1, ↓reduceIte, muSqfree_one, gSieve_one, one_mul]
  have h_filt : (sqfreeUpTo z).filter (fun k => 1 ∣ k) = sqfreeUpTo z := by
    ext k; simp
  rw [h_filt]
  have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz)
  unfold J_selberg at hJ_pos ⊢
  field_simp

/-- **Theorem 7C.2:** `|λ_d| ≤ d / ρ(d)` for every `d` (`1 ≤ z`). -/
theorem abs_selbergLambda_le (m z d : ℕ) (hz : 1 ≤ z) :
    |selbergLambda m z d| ≤ (d : ℝ) / (rho m d : ℝ) := by
  unfold selbergLambda
  by_cases hd_mem : d ∈ sqfreeUpTo z
  · simp only [hd_mem, ↓reduceIte]
    unfold sqfreeUpTo at hd_mem
    rcases Finset.mem_filter.mp hd_mem with ⟨hd_icc, hsq⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_icc).1
    have hg_pos : 0 < gSieve m d := gSieve_pos hd1
    have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz)
    set S_sub := ∑ k ∈ (sqfreeUpTo z).filter (fun k => d ∣ k), hSieve m k
    have hS_nn : 0 ≤ S_sub :=
      Finset.sum_nonneg (fun k _ => le_of_lt (hSieve_pos m k))
    have hS_le_J : S_sub ≤ J_selberg m z := by
      unfold J_selberg
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ => le_of_lt (hSieve_pos m k))
    rw [abs_mul, abs_div, abs_muSqfree_eq_one hsq, abs_of_pos (mul_pos hg_pos hJ_pos),
      abs_of_nonneg hS_nn]
    have h_le_inv : (1 / (gSieve m d * J_selberg m z)) * S_sub ≤ 1 / gSieve m d := by
      have h_eq : (1 / (gSieve m d * J_selberg m z)) * J_selberg m z = 1 / gSieve m d := by
        field_simp
      calc (1 / (gSieve m d * J_selberg m z)) * S_sub
          ≤ (1 / (gSieve m d * J_selberg m z)) * J_selberg m z :=
            mul_le_mul_of_nonneg_left hS_le_J (by positivity)
        _ = 1 / gSieve m d := h_eq
    have h_inv_eq : (1 : ℝ) / gSieve m d = (d : ℝ) / (rho m d : ℝ) := by
      unfold gSieve; field_simp
    rwa [← h_inv_eq]
  · simp only [hd_mem, ↓reduceIte, abs_zero]
    positivity

/-- **Theorem 7C.3:** Remainder sum bound `≤ z⁴` for any `|R d e| ≤ ρ(lcm(d, e))` (`1 ≤ z`). -/
theorem selberg_remainder_sum_le_z_pow_four
    (m z : ℕ) (hz : 1 ≤ z) (R : ℕ → ℕ → ℝ)
    (hR : ∀ d ∈ Finset.Icc 1 z, ∀ e ∈ Finset.Icc 1 z, |R d e| ≤ (rho m (Nat.lcm d e) : ℝ)) :
    |∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
      selbergLambda m z d * selbergLambda m z e * R d e| ≤ (z : ℝ) ^ 4 := by
  have h_abs1 :
      |∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergLambda m z d * selbergLambda m z e * R d e| ≤
        ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
          |selbergLambda m z d * selbergLambda m z e * R d e| := by
    calc |∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
            selbergLambda m z d * selbergLambda m z e * R d e|
        ≤ ∑ d ∈ Finset.Icc 1 z,
            |∑ e ∈ Finset.Icc 1 z, selbergLambda m z d * selbergLambda m z e * R d e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
            |selbergLambda m z d * selbergLambda m z e * R d e| := by
          apply Finset.sum_le_sum
          intro d _
          exact Finset.abs_sum_le_sum_abs _ _
  have h_term_de :
      ∀ d ∈ Finset.Icc 1 z, ∀ e ∈ Finset.Icc 1 z,
        |selbergLambda m z d * selbergLambda m z e * R d e| ≤ (d : ℝ) * (e : ℝ) := by
    intro d hd e he
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    rw [abs_mul, abs_mul]
    have hld := abs_selbergLambda_le m z d hz
    have hle := abs_selbergLambda_le m z e hz
    have hre := hR d hd e he
    have hlcm_le : (rho m (Nat.lcm d e) : ℝ) ≤ (rho m d : ℝ) * (rho m e : ℝ) := by
      exact_mod_cast (rho_and_gSieve_lcm_gcd m (by omega) (by omega)).2.1
    have hrd_pos : (0 : ℝ) < (rho m d : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (rho_pos m d))
    have hre_pos : (0 : ℝ) < (rho m e : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (rho_pos m e))
    have h_prod1 :
        |selbergLambda m z d| * |selbergLambda m z e| ≤
          ((d : ℝ) / (rho m d : ℝ)) * ((e : ℝ) / (rho m e : ℝ)) :=
      mul_le_mul hld hle (abs_nonneg _) (by positivity)
    have h_prod2 :
        (|selbergLambda m z d| * |selbergLambda m z e|) * |R d e| ≤
          (((d : ℝ) / (rho m d : ℝ)) * ((e : ℝ) / (rho m e : ℝ))) *
            ((rho m d : ℝ) * (rho m e : ℝ)) :=
      mul_le_mul h_prod1 (le_trans hre hlcm_le) (abs_nonneg _) (by positivity)
    have h_simpl :
        (((d : ℝ) / (rho m d : ℝ)) * ((e : ℝ) / (rho m e : ℝ))) *
          ((rho m d : ℝ) * (rho m e : ℝ)) = (d : ℝ) * (e : ℝ) := by
      field_simp
    linarith
  have h_sum_de :
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        |selbergLambda m z d * selbergLambda m z e * R d e| ≤
        ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, (d : ℝ) * (e : ℝ) :=
    Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => h_term_de d hd e he))
  have h_sum_d_le_z2 : ∑ d ∈ Finset.Icc 1 z, (d : ℝ) ≤ (z : ℝ) ^ 2 := by
    calc ∑ d ∈ Finset.Icc 1 z, (d : ℝ)
        ≤ ∑ _d ∈ Finset.Icc 1 z, (z : ℝ) :=
          Finset.sum_le_sum (fun d hd => by exact_mod_cast (Finset.mem_Icc.mp hd).2)
      _ = ((Finset.Icc 1 z).card : ℝ) * (z : ℝ) := by simp
      _ = (z : ℝ) ^ 2 := by
          have hc : (Finset.Icc 1 z).card = z := by simp
          rw [hc]; ring
  have h_fact :
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z, (d : ℝ) * (e : ℝ) =
        (∑ d ∈ Finset.Icc 1 z, (d : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
  have h_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 z, (d : ℝ) :=
    Finset.sum_nonneg (fun d _ => Nat.cast_nonneg d)
  have h_sq_z4 : (∑ d ∈ Finset.Icc 1 z, (d : ℝ)) ^ 2 ≤ (z : ℝ) ^ 4 := by
    calc (∑ d ∈ Finset.Icc 1 z, (d : ℝ)) ^ 2
        ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h_nn h_sum_d_le_z2 2
      _ = (z : ℝ) ^ 4 := by ring
  linarith

/-! ## Section 7C.2: Exact Selberg Diagonalization `∑_{d, e} λ_d λ_e g([d, e]) = 1 / J(z)` -/

/-- **Theorem 7C.4 (Diagonal Projection):**
For every `r ∈ sqfreeUpTo z` (`1 ≤ z`),
`∑_{d ∈ sqfreeUpTo z, r ∣ d} λ_d g(d) = μ(r) h(r) / J(z)`. -/
theorem selberg_diagonal_projection
    (m z r : ℕ) (hz : 1 ≤ z) (hr : r ∈ sqfreeUpTo z) :
    ∑ d ∈ (sqfreeUpTo z).filter (fun d => r ∣ d),
      selbergLambda m z d * gSieve m d =
      muSqfree r * hSieve m r / J_selberg m z := by
  set S_r := (sqfreeUpTo z).filter (fun d => r ∣ d)
  have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz)
  have h_unfold :
      ∑ d ∈ S_r, selbergLambda m z d * gSieve m d =
        (1 / J_selberg m z) *
          ∑ d ∈ S_r, ∑ k ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_sq : d ∈ sqfreeUpTo z := (Finset.mem_filter.mp hd).1
    have hd_r : r ∣ d := (Finset.mem_filter.mp hd).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sq).1).1
    have hg_ne0 : gSieve m d ≠ 0 := ne_of_gt (gSieve_pos hd1)
    unfold selbergLambda
    simp only [hd_sq, ↓reduceIte]
    have h_inner_eq :
        ∑ k ∈ (sqfreeUpTo z).filter (fun k => d ∣ k), hSieve m k =
          ∑ k ∈ S_r.filter (fun k => d ∣ k), hSieve m k := by
      congr 1
      ext k
      simp only [S_r, Finset.mem_filter]
      exact ⟨fun ⟨hk, hdk⟩ => ⟨⟨hk, dvd_trans hd_r hdk⟩, hdk⟩,
        fun ⟨⟨hk, _⟩, hdk⟩ => ⟨hk, hdk⟩⟩
    rw [h_inner_eq]
    have h_ite_sum :
        muSqfree d * ∑ k ∈ S_r.filter (fun k => d ∣ k), hSieve m k =
          ∑ k ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0) := by
      rw [Finset.mul_sum, Finset.sum_filter (s := S_r)]
    rw [← h_ite_sum]
    field_simp
  rw [h_unfold, Finset.sum_comm]
  -- Evaluate inner sum over d ∈ S_r with d ∣ k for each k ∈ S_r
  have h_inner_moebius :
      ∀ k ∈ S_r,
        ∑ d ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0) =
          if k = r then muSqfree r * hSieve m r else 0 := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_sqz, hr_dvd_k⟩
    rcases Finset.mem_filter.mp hk_sqz with ⟨hk_icc, hsq_k⟩
    rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkz⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_icc, hsq_r⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_icc).1
    have h_factor_hk :
        ∑ d ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0) =
          hSieve m k * ∑ d ∈ S_r.filter (fun d => d ∣ k), muSqfree d := by
      rw [Finset.mul_sum, Finset.sum_filter (s := S_r)]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdk : d ∣ k <;> simp [hdk, mul_comm]
    rw [h_factor_hk]
    set q := k / r
    have hrq : r * q = k := Nat.mul_div_cancel' hr_dvd_k
    have hq1 : 1 ≤ q := by
      by_cases hq0 : q = 0
      · exfalso; rw [hq0, mul_zero] at hrq; omega
      · exact Nat.pos_of_ne_zero hq0
    have hsq_q : Squarefree q := hsq_k.squarefree_of_dvd ⟨r, by rw [mul_comm, hrq]⟩
    have hcop_rq : Nat.Coprime r q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      set p := (Nat.gcd r q).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hp_g : p ∣ Nat.gcd r q := Nat.minFac_dvd _
      have hp_r : p ∣ r := dvd_trans hp_g (Nat.gcd_dvd_left r q)
      have hp_q : p ∣ q := dvd_trans hp_g (Nat.gcd_dvd_right r q)
      have hpp_k : p * p ∣ k := hrq ▸ Nat.mul_dvd_mul hp_r hp_q
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq_k p hpp_k))
    have h_img_eq : S_r.filter (fun d => d ∣ k) = q.divisors.image (r * ·) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨hd_Sr, hdk⟩
        have hrd : r ∣ d := (Finset.mem_filter.mp hd_Sr).2
        rcases hrd with ⟨t, hd_eq⟩
        rw [hd_eq, ← hrq] at hdk
        have ht_q : t ∣ q := (Nat.mul_dvd_mul_iff_left (by omega : 0 < r)).mp hdk
        exact ⟨t, ⟨ht_q, by omega⟩, hd_eq.symm⟩
      · rintro ⟨t, ⟨ht_q, _⟩, hd_eq⟩
        rw [← hd_eq]
        have hrt_k : r * t ∣ k := hrq ▸ Nat.mul_dvd_mul_left r ht_q
        have hrt_le_k : r * t ≤ k := Nat.le_of_dvd (by omega) hrt_k
        have ht1 : 1 ≤ t := by
          by_cases ht0 : t = 0
          · exfalso; rw [ht0] at ht_q; exact (by omega : q ≠ 0) (zero_dvd_iff.mp ht_q)
          · exact Nat.pos_of_ne_zero ht0
        have hrt_sqz : r * t ∈ sqfreeUpTo z :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 ht1, le_trans hrt_le_k hkz⟩,
              hsq_k.squarefree_of_dvd hrt_k⟩
        exact ⟨Finset.mem_filter.mpr ⟨hrt_sqz, dvd_mul_right r t⟩, hrt_k⟩
    rw [h_img_eq, Finset.sum_image (fun x _ y _ h => Nat.mul_left_cancel hr1 h)]
    have h_mult_sum :
        ∑ t ∈ q.divisors, muSqfree (r * t) = muSqfree r * ∑ t ∈ q.divisors, muSqfree t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have ht_q : t ∣ q := (Nat.mem_divisors.mp ht).1
      have ht_ne0 : t ≠ 0 := fun h0 => by
        rw [h0] at ht_q; exact (by omega : q ≠ 0) (zero_dvd_iff.mp ht_q)
      exact (muSqfree_mul_of_coprime (by omega) ht_ne0 hsq_r
        (hsq_q.squarefree_of_dvd ht_q) (hcop_rq.coprime_dvd_right ht_q)).2
    rw [h_mult_sum, (squarefree_selberg_inversion_and_moebius m q hq1 hsq_q).2]
    have hq1_iff : q = 1 ↔ k = r := by
      constructor
      · intro hq_eq1; rw [← hrq, hq_eq1, mul_one]
      · intro hk_eq_r
        have heq : r * q = r * 1 := by rw [hrq, hk_eq_r, mul_one]
        exact Nat.mul_left_cancel hr1 heq
    by_cases hkr : k = r
    · have hq_is1 : q = 1 := hq1_iff.mpr hkr
      simp [hkr, hq_is1, mul_comm]
    · have hq_ne1 : q ≠ 1 := mt hq1_iff.mp hkr
      simp [hkr, hq_ne1]
  have h_sum_collapse :
      ∑ k ∈ S_r, ∑ d ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0) =
        muSqfree r * hSieve m r := by
    have hr_in_Sr : r ∈ S_r := Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩
    calc ∑ k ∈ S_r, ∑ d ∈ S_r, (if d ∣ k then muSqfree d * hSieve m k else 0)
        = ∑ k ∈ S_r, (if k = r then muSqfree r * hSieve m r else 0) :=
          Finset.sum_congr rfl h_inner_moebius
      _ = muSqfree r * hSieve m r := by simp [hr_in_Sr]
  rw [h_sum_collapse]
  ring

/-- **Theorem 7C.5 (Exact Selberg Quadratic Form Identity):**
For `1 ≤ z`, `∑_{d, e ∈ Icc 1 z} λ_d λ_e g(lcm(d, e)) = 1 / J(z)`. -/
theorem selberg_quadratic_form_eq_inv_J (m z : ℕ) (hz : 1 ≤ z) :
    ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
      selbergLambda m z d * selbergLambda m z e * gSieve m (Nat.lcm d e) =
      1 / J_selberg m z := by
  have h_restrict1 :
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergLambda m z d * selbergLambda m z e * gSieve m (Nat.lcm d e) =
      ∑ d ∈ sqfreeUpTo z, ∑ e ∈ sqfreeUpTo z,
        selbergLambda m z d * selbergLambda m z e * gSieve m (Nat.lcm d e) := by
    unfold sqfreeUpTo
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hsq_d : Squarefree d
    · simp only [hsq_d, ↓reduceIte]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hsq_e : Squarefree e
      · simp [hsq_e]
      · have hle0 : selbergLambda m z e = 0 := by
          unfold selbergLambda sqfreeUpTo
          simp [he, hsq_e]
        simp [hsq_e, hle0]
    · have hld0 : selbergLambda m z d = 0 := by
        unfold selbergLambda sqfreeUpTo
        simp [hd, hsq_d]
      simp [hsq_d, hld0]
  rw [h_restrict1]
  -- Replace gSieve m (lcm d e) by g(d) g(e) ∑_{r ∈ sqfreeUpTo z, r ∣ d ∧ r ∣ e} 1 / h(r)
  have h_expand :
      ∑ d ∈ sqfreeUpTo z, ∑ e ∈ sqfreeUpTo z,
        selbergLambda m z d * selbergLambda m z e * gSieve m (Nat.lcm d e) =
      ∑ d ∈ sqfreeUpTo z, ∑ e ∈ sqfreeUpTo z, ∑ r ∈ sqfreeUpTo z,
        (if r ∣ d ∧ r ∣ e then
          ((1 : ℝ) / hSieve m r) *
            (selbergLambda m z d * gSieve m d) * (selbergLambda m z e * gSieve m e)
        else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hsq_d⟩
    rcases Finset.mem_filter.mp he with ⟨he_icc, hsq_e⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdz⟩
    rcases Finset.mem_Icc.mp he_icc with ⟨he1, _⟩
    set g := Nat.gcd d e
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
    have hsq_g : Squarefree g := hsq_d.squarefree_of_dvd (Nat.gcd_dvd_left d e)
    have hg_eq : gSieve m (Nat.lcm d e) = gSieve m d * gSieve m e * ((1 : ℝ) / gSieve m g) := by
      have h_id := (rho_and_gSieve_lcm_gcd m (by omega : d ≠ 0) (by omega : e ≠ 0)).2.2
      have hgp : gSieve m g ≠ 0 := ne_of_gt (gSieve_pos hg1)
      rw [← h_id]
      field_simp
      rfl
    have h_div_g : g.divisors = (sqfreeUpTo z).filter (fun r => r ∣ d ∧ r ∣ e) := by
      ext r
      simp only [Nat.mem_divisors, sqfreeUpTo, Finset.mem_filter, Finset.mem_Icc,
        ← Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨hrg, _⟩
        have hr_le_g : r ≤ g := Nat.le_of_dvd (by omega) hrg
        have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
        have hr1 : 1 ≤ r := by
          by_cases hr0 : r = 0
          · exfalso; rw [hr0] at hrg; exact (by omega : g ≠ 0) (zero_dvd_iff.mp hrg)
          · exact Nat.pos_of_ne_zero hr0
        exact ⟨⟨⟨hr1, le_trans hr_le_g (le_trans hg_le_d hdz)⟩,
          hsq_g.squarefree_of_dvd hrg⟩, hrg⟩
      · rintro ⟨_, hrg⟩
        exact ⟨hrg, by omega⟩
    have h_inv_g := (squarefree_selberg_inversion_and_moebius m g hg1 hsq_g).1
    rw [h_div_g, Finset.sum_filter] at h_inv_g
    rw [hg_eq, h_inv_g]
    have h_pull :
        selbergLambda m z d * selbergLambda m z e *
          (gSieve m d * gSieve m e *
            ∑ r ∈ sqfreeUpTo z, (if r ∣ d ∧ r ∣ e then (1 : ℝ) / hSieve m r else 0)) =
          (selbergLambda m z d * gSieve m d * (selbergLambda m z e * gSieve m e)) *
            ∑ r ∈ sqfreeUpTo z, (if r ∣ d ∧ r ∣ e then (1 : ℝ) / hSieve m r else 0) := by
      ring
    rw [h_pull, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [h_expand]
  -- Swap r outside d and e
  have h_swap1 :
      ∑ d ∈ sqfreeUpTo z, ∑ e ∈ sqfreeUpTo z, ∑ r ∈ sqfreeUpTo z,
        (if r ∣ d ∧ r ∣ e then
          ((1 : ℝ) / hSieve m r) *
            (selbergLambda m z d * gSieve m d) * (selbergLambda m z e * gSieve m e)
        else 0) =
      ∑ r ∈ sqfreeUpTo z, ((1 : ℝ) / hSieve m r) *
        (∑ d ∈ (sqfreeUpTo z).filter (fun d => r ∣ d), selbergLambda m z d * gSieve m d) *
        (∑ e ∈ (sqfreeUpTo z).filter (fun e => r ∣ e), selbergLambda m z e * gSieve m e) := by
    trans (∑ d ∈ sqfreeUpTo z, ∑ r ∈ sqfreeUpTo z, ∑ e ∈ sqfreeUpTo z,
      (if r ∣ d ∧ r ∣ e then
        ((1 : ℝ) / hSieve m r) *
          (selbergLambda m z d * gSieve m d) * (selbergLambda m z e * gSieve m e)
      else 0))
    · apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_filter, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e
    · simp [hrd, hre]; ring
    · simp [hrd, hre]
    · simp [hrd, hre]
    · simp [hrd, hre]
  rw [h_swap1]
  have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz)
  have hJ_ne0 : J_selberg m z ≠ 0 := ne_of_gt hJ_pos
  have h_diag_sum :
      ∑ r ∈ sqfreeUpTo z, ((1 : ℝ) / hSieve m r) *
        (∑ d ∈ (sqfreeUpTo z).filter (fun d => r ∣ d), selbergLambda m z d * gSieve m d) *
        (∑ e ∈ (sqfreeUpTo z).filter (fun e => r ∣ e), selbergLambda m z e * gSieve m e) =
      ∑ r ∈ sqfreeUpTo z, hSieve m r / (J_selberg m z) ^ 2 := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [selberg_diagonal_projection m z r hz hr]
    have hsq_r : Squarefree r := (Finset.mem_filter.mp hr).2
    have hmu2 : (muSqfree r) ^ 2 = 1 := muSqfree_sq hsq_r
    have hhr_ne0 : hSieve m r ≠ 0 := ne_of_gt (hSieve_pos m r)
    field_simp
    nlinarith
  rw [h_diag_sum, ← Finset.sum_div]
  change J_selberg m z / (J_selberg m z) ^ 2 = 1 / J_selberg m z
  field_simp

/-! ## Section 7C.3: Explicit Two-Form Selberg Fiber Bound `F_u ≤ 1 + (2m / u) / J(z) + z⁴` -/

/-- **Theorem 7C.6 (Explicit Two-Form Selberg Sieve Bound in Terms of `J(z)`):**
For any prime `u` and any `1 ≤ z < u`,
`(F_u m u : ℝ) ≤ 1 + ((2 * m : ℝ) / (u : ℝ)) / J_selberg m z + (z : ℝ) ^ 4`. -/
theorem F_u_le_one_add_X_div_J_add_z4
    (m u z : ℕ) (hu : u.Prime) (hz1 : 1 ≤ z) (hzu : z < u) :
    (F_u m u : ℝ) ≤
      1 + ((2 * m : ℝ) / (u : ℝ)) / J_selberg m z + (z : ℝ) ^ 4 := by
  have h_base :=
    selberg_two_form_fiber_upper_bound m u z (selbergLambda m z) hz1 hzu (selbergLambda_one m hz1)
  set I := Finset.Icc u ((2 * m - 2) / u)
  set V : ℕ → ℕ := fun v => v * (2 * m - u * v)
  -- Expand ∑_{v ∈ I} (∑_{d ≤ z, d ∣ V v} λ_d)^2 = ∑_{d, e ≤ z} λ_d λ_e #{v ∈ I : lcm d e ∣ V v}
  have h_expand_sq :
      ∑ v ∈ I, (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ V v), selbergLambda m z d) ^ 2 =
        ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
          selbergLambda m z d * selbergLambda m z e *
            ((I.filter (fun v => Nat.lcm d e ∣ V v)).card : ℝ) := by
    have h_v :
        ∀ v ∈ I,
          (∑ d ∈ (Finset.Icc 1 z).filter (fun d => d ∣ V v), selbergLambda m z d) ^ 2 =
            ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
              (if Nat.lcm d e ∣ V v then selbergLambda m z d * selbergLambda m z e else 0) := by
      intro v _
      rw [Finset.sum_filter, sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hdv : d ∣ V v <;> by_cases hev : e ∣ V v
      · have hlcm : Nat.lcm d e ∣ V v := Nat.lcm_dvd hdv hev
        simp [hdv, hev, hlcm]
      · have hnlcm : ¬ (Nat.lcm d e ∣ V v) := fun hl => hev (dvd_trans (Nat.dvd_lcm_right d e) hl)
        simp [hdv, hev, hnlcm]
      · have hnlcm : ¬ (Nat.lcm d e ∣ V v) := fun hl => hdv (dvd_trans (Nat.dvd_lcm_left d e) hl)
        simp [hdv, hev, hnlcm]
      · have hnlcm : ¬ (Nat.lcm d e ∣ V v) := fun hl => hdv (dvd_trans (Nat.dvd_lcm_left d e) hl)
        simp [hdv, hev, hnlcm]
    rw [Finset.sum_congr rfl h_v, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have h_c :
        ∑ x ∈ I, (if Nat.lcm d e ∣ V x then selbergLambda m z d * selbergLambda m z e else 0) =
          selbergLambda m z d * selbergLambda m z e *
            ((I.filter (fun v => Nat.lcm d e ∣ V v)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    exact h_c
  -- Define effective remainder R_eff d e supported on sqfreeUpTo z × sqfreeUpTo z
  set R_raw : ℕ → ℕ → ℝ := fun d e =>
    ((I.filter (fun v => Nat.lcm d e ∣ V v)).card : ℝ) -
      (I.card : ℝ) * gSieve m (Nat.lcm d e)
  set R_eff : ℕ → ℕ → ℝ := fun d e =>
    if d ∈ sqfreeUpTo z ∧ e ∈ sqfreeUpTo z then R_raw d e else 0
  have h_split_main_rem :
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergLambda m z d * selbergLambda m z e *
          ((I.filter (fun v => Nat.lcm d e ∣ V v)).card : ℝ) =
      (I.card : ℝ) *
        (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
          selbergLambda m z d * selbergLambda m z e * gSieve m (Nat.lcm d e)) +
      (∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergLambda m z d * selbergLambda m z e * R_eff d e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hde : d ∈ sqfreeUpTo z ∧ e ∈ sqfreeUpTo z
    · dsimp [R_eff, R_raw]
      simp only [hde, and_self, ↓reduceIte]
      ring
    · have h_zero : selbergLambda m z d * selbergLambda m z e = 0 := by
        by_cases hd_sq : d ∈ sqfreeUpTo z
        · have he_nsq : e ∉ sqfreeUpTo z := fun he_sq => hde ⟨hd_sq, he_sq⟩
          have : selbergLambda m z e = 0 := by unfold selbergLambda; simp [he_nsq]
          rw [this, mul_zero]
        · have : selbergLambda m z d = 0 := by unfold selbergLambda; simp [hd_sq]
          rw [this, zero_mul]
      rw [h_zero]
      ring
  -- Verify |R_eff d e| ≤ rho m (lcm d e) on Icc 1 z × Icc 1 z via Theorem 7B.4
  have h_in_range : ∀ v ∈ I, u * v ≤ 2 * m := by
    intro v hv
    have hv_div : v ≤ (2 * m - 2) / u := (Finset.mem_Icc.mp hv).2
    have h1 : v * u ≤ 2 * m - 2 := (Nat.le_div_iff_mul_le hu.pos).mp hv_div
    rw [mul_comm] at h1
    exact le_trans h1 (Nat.sub_le (2 * m) 2)
  have hR_bound :
      ∀ d ∈ Finset.Icc 1 z, ∀ e ∈ Finset.Icc 1 z, |R_eff d e| ≤ (rho m (Nat.lcm d e) : ℝ) := by
    intro d _ e _
    dsimp [R_eff]
    by_cases hde : d ∈ sqfreeUpTo z ∧ e ∈ sqfreeUpTo z
    · simp only [hde, and_self, ↓reduceIte]
      rcases Finset.mem_filter.mp hde.1 with ⟨hd_icc, hsq_d⟩
      rcases Finset.mem_filter.mp hde.2 with ⟨he_icc, hsq_e⟩
      rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdz⟩
      rcases Finset.mem_Icc.mp he_icc with ⟨he1, hez⟩
      set L_de := Nat.lcm d e
      have hL1 : 1 ≤ L_de := by
        have hpos : 0 < L_de := Nat.lcm_pos (by omega) (by omega)
        omega
      -- Prove Squarefree (lcm d e) from Squarefree d and Squarefree e
      have hsq_L : Squarefree L_de := by
        intro x hx
        by_cases hu_x : IsUnit x
        · exact hu_x
        · have hx_ne1 : x ≠ 1 := mt Nat.isUnit_iff.mpr hu_x
          by_cases hx0 : x = 0
          · subst hx0; simp at hx; omega
          · set p := x.minFac
            have hp : p.Prime := Nat.minFac_prime hx_ne1
            have hpp_L : p * p ∣ L_de :=
              dvd_trans (Nat.mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)) hx
            -- If p * p ∣ lcm d e, since lcm d e = d * (e / gcd d e), check v_p:
            -- Simpler: if ¬ (p * p ∣ d) and ¬ (p * p ∣ e), then since p.Prime, d is not divisible by p^2
            -- and e is not divisible by p^2, so lcm d e divides p * (d_p' * e_p') where p ∤ d_p' * e_p'!
            have hnot_pp_d : ¬ (p * p ∣ d) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq_d p h))
            have hnot_pp_e : ¬ (p * p ∣ e) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq_e p h))
            set d' := if p ∣ d then d / p else d
            set e' := if p ∣ e then e / p else e
            have hnot_p_d' : ¬ (p ∣ d') := by
              dsimp [d']
              by_cases hpd : p ∣ d
              · simp only [hpd, ↓reduceIte]
                intro hpd'
                rcases hpd' with ⟨t, ht⟩
                have h_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
                rw [ht] at h_eq
                exact hnot_pp_d ⟨t, by rw [← h_eq]; ring⟩
              · simp [hpd]
            have hnot_p_e' : ¬ (p ∣ e') := by
              dsimp [e']
              by_cases hpe : p ∣ e
              · simp only [hpe, ↓reduceIte]
                intro hpe'
                rcases hpe' with ⟨t, ht⟩
                have h_eq : p * (e / p) = e := Nat.mul_div_cancel' hpe
                rw [ht] at h_eq
                exact hnot_pp_e ⟨t, by rw [← h_eq]; ring⟩
              · simp [hpe]
            have hd_dvd : d ∣ p * (d' * e') := by
              dsimp [d']
              by_cases hpd : p ∣ d
              · simp only [hpd, ↓reduceIte]
                have h_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
                refine ⟨e', ?_⟩
                rw [← mul_assoc, h_eq]
              · simp only [hpd, ↓reduceIte]
                exact ⟨p * e', by ring⟩
            have he_dvd : e ∣ p * (d' * e') := by
              dsimp [e']
              by_cases hpe : p ∣ e
              · simp only [hpe, ↓reduceIte]
                have h_eq : p * (e / p) = e := Nat.mul_div_cancel' hpe
                refine ⟨d', ?_⟩
                calc p * (d' * (e / p)) = (p * (e / p)) * d' := by ring
                  _ = e * d' := by rw [h_eq]
              · simp only [hpe, ↓reduceIte]
                exact ⟨p * d', by ring⟩
            have hL_dvd : L_de ∣ p * (d' * e') := Nat.lcm_dvd hd_dvd he_dvd
            have hpp_prod : p * p ∣ p * (d' * e') := dvd_trans hpp_L hL_dvd
            have hp_prod : p ∣ d' * e' := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp_prod
            rcases hp.dvd_mul.mp hp_prod with h1 | h2
            · exact absurd h1 hnot_p_d'
            · exact absurd h2 hnot_p_e'
      have h_not_u : ∀ p ∈ L_de.primeFactors, ¬ (p ∣ u) := by
        intro p hp_mem
        rw [primeFactors_lcm_eq_union (by omega) (by omega), Finset.mem_union] at hp_mem
        have hp_le_z : p ≤ z := by
          rcases hp_mem with hpd | hpe
          · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpd)) hdz
          · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpe)) hez
        intro hpu
        rcases (Nat.dvd_prime hu).mp hpu with h1 | heq
        · have hp_p : p.Prime := by
            rcases hp_mem with hpd | hpe
            · exact Nat.prime_of_mem_primeFactors hpd
            · exact Nat.prime_of_mem_primeFactors hpe
          exact hp_p.ne_one h1
        · omega
      exact interval_two_form_count_approx m u u ((2 * m - 2) / u) L_de hL1 hsq_L h_not_u h_in_range
    · simp only [hde, ↓reduceIte, abs_zero]
      positivity
  have h_rem_z4 := selberg_remainder_sum_le_z_pow_four m z hz1 R_eff hR_bound
  have h_rem_upper :
      ∑ d ∈ Finset.Icc 1 z, ∑ e ∈ Finset.Icc 1 z,
        selbergLambda m z d * selbergLambda m z e * R_eff d e ≤ (z : ℝ) ^ 4 :=
    le_trans (le_abs_self _) h_rem_z4
  -- Bound (I.card : ℝ) ≤ (2 * m : ℝ) / (u : ℝ)
  have h_I_le : (I.card : ℝ) ≤ (2 * m : ℝ) / (u : ℝ) := by
    dsimp [I]
    by_cases h_nonempty : u ≤ (2 * m - 2) / u
    · have hc : (Finset.Icc u ((2 * m - 2) / u)).card = (2 * m - 2) / u + 1 - u := by simp
      have hu2 : 2 ≤ u := hu.two_le
      have hc_le : (2 * m - 2) / u + 1 - u ≤ (2 * m - 2) / u := by omega
      have h_mul_le : ((2 * m - 2) / u) * u ≤ 2 * m :=
        le_trans (Nat.div_mul_le_self (2 * m - 2) u) (Nat.sub_le (2 * m) 2)
      have h_mul_r : (((2 * m - 2) / u : ℕ) : ℝ) * (u : ℝ) ≤ (2 * m : ℝ) := by
        exact_mod_cast h_mul_le
      have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu.pos
      have h_div_r : (((2 * m - 2) / u : ℕ) : ℝ) ≤ (2 * m : ℝ) / (u : ℝ) :=
        (le_div_iff₀ hu_pos_r).mpr h_mul_r
      have hc_r : ((Finset.Icc u ((2 * m - 2) / u)).card : ℝ) ≤ (((2 * m - 2) / u : ℕ) : ℝ) := by
        rw [hc]; exact_mod_cast hc_le
      exact le_trans hc_r h_div_r
    · rw [Finset.Icc_eq_empty h_nonempty]
      simp
      positivity
  rw [h_expand_sq, h_split_main_rem, selberg_quadratic_form_eq_inv_J m z hz1] at h_base
  have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz1)
  have h_main_le :
      (I.card : ℝ) * (1 / J_selberg m z) ≤ ((2 * m : ℝ) / (u : ℝ)) / J_selberg m z := by
    have h_eq : ((2 * m : ℝ) / (u : ℝ)) / J_selberg m z =
        ((2 * m : ℝ) / (u : ℝ)) * (1 / J_selberg m z) := by ring
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right h_I_le (by positivity)
  linarith

end GoldbachAcademic.Ch7CSelbergDiagonalization

end
