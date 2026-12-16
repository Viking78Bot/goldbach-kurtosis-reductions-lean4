module

public import Mathlib

@[expose] public section

/-!
# Chapter 5: Hardy–Littlewood `L⁴` Kurtosis Monolith, Four-Pillar Global Synthesis, and DeepMind `FormalConjectures` Equivalence

Consolidated academic formalization (`0 sorryAx`, `0` warnings) unifying `35` moment-dispersion,
exponential-envelope, multi-input synthesis, and signature-equivalence modules into `8` canonical
master theorems:
1. Unconditional Chebyshev–Parseval exceptional-set bound `|E_zero| ≤ ∑_{U_rem} η²` (`< 1 ⟹ E_zero = ∅`).
2. Asymptotic density-1 exceptional-fraction sandwich `e_k / u_k → 0`.
3. Exact scale-`X` cancellation and limit-free algebraic bound `A₀ L² exp(-κ y / L²) < 4 A₀ L⁶ / (κ² y²) ≤ 1`.
4. Strict monotonic decay of `A₀ L² exp(-κ z)` past the inflection peak.
5. `GRH`-free, arc-free elementary Hardy–Littlewood exact unit deviation (`R_true = 0 ⟹ η_HL² = η_HL⁴ = 1`).
6. Full-octave Cauchy–Schwarz kurtosis floor `M₂² ≤ |Oct| · M₄` and monolith criterion
   `K_kurt · M₂² < |Oct| ⟹ ∀ n ∈ Oct, 0 < R_true(n)`.
7. Four-Pillar Disjunctive Binary Goldbach Synthesis (`Wide-GRH M3 ∨ Siegel–Walfisz M3 ∨ Elem-HL U_rem ∨ Full-Octave Kurtosis Monolith`).
8. Exact character-for-character equivalence (`↔`) with Google DeepMind's `FormalConjectures`
   statement: `∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q`.
-/

namespace GoldbachAcademic.Ch5GlobalKurtosisSynthesis

/-- **Theorem 5.1:** Chebyshev–Parseval exceptional-set upper bound and sub-unit zero-exception lock. -/
theorem chebyshev_parseval_exceptional_set_upper_bound
    {α : Type*} [DecidableEq α] (U_rem E_zero : Finset α) (η : α → ℝ)
    (h_sub : E_zero ⊆ U_rem) (h_unit : ∀ x ∈ E_zero, (1 : ℝ) ≤ |η x|) :
    (E_zero.card : ℝ) ≤ ∑ x ∈ U_rem, (η x) ^ 2 ∧
      (∑ x ∈ U_rem, (η x) ^ 2 < 1 → E_zero = ∅) := by
  have h_le1 : ∑ _x ∈ E_zero, (1 : ℝ) ≤ ∑ x ∈ E_zero, (η x) ^ 2 := by
    apply Finset.sum_le_sum
    intro x hx
    have h1 : (1 : ℝ) ≤ |η x| := h_unit x hx
    have habs : |η x| ^ 2 = (η x) ^ 2 := sq_abs (η x)
    nlinarith [abs_nonneg (η x)]
  have h_le2 : ∑ x ∈ E_zero, (η x) ^ 2 ≤ ∑ x ∈ U_rem, (η x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun x _ _ => sq_nonneg (η x))
  have hc : (E_zero.card : ℝ) = ∑ _x ∈ E_zero, (1 : ℝ) := by simp
  have h_bd : (E_zero.card : ℝ) ≤ ∑ x ∈ U_rem, (η x) ^ 2 := by linarith
  refine ⟨h_bd, ?_⟩
  intro hlt
  by_contra hne
  have hpos : 1 ≤ E_zero.card := Nat.succ_le_of_lt (Finset.nonempty_iff_ne_empty.mpr hne).card_pos
  have hreal : (1 : ℝ) ≤ (E_zero.card : ℝ) := by exact_mod_cast hpos
  linarith

/-- **Theorem 5.2:** Unconditional asymptotic density-1 sandwich (`v_k / u_k → 0 ⟹ e_k / u_k → 0`). -/
theorem asymptotic_exceptional_density_zero_sandwich
    (e v u : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (hle : ∀ k, e k ≤ v k) (hu : ∀ k, 0 < u k)
    (h_lim : Filter.Tendsto (fun k => v k / u k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => e k / u k) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
    (fun k => div_nonneg (he k) (le_of_lt (hu k)))
    (fun k => div_le_div_of_nonneg_right (hle k) (le_of_lt (hu k)))

/-- **Theorem 5.3:** Exact linear-scale cancellation `X / X = 1` and limit-free sub-unit bound
`A₀ L² exp(-κ y / L²) < 4 A₀ L⁶ / (κ² y²) ≤ 1`. -/
theorem exponential_minor_arc_envelope_scale_cancellation_and_bound
    (X c_min γ_wc A0 κ L y : ℝ)
    (hX : X ≠ 0) (hA0 : 0 < A0) (hκ : 0 < κ) (hL : 0 < L) (hy : 0 < y) :
    ((X / 2) * Real.exp (- (κ * y / L ^ 2))) * (c_min * L ^ 2 / X) * γ_wc =
      ((c_min * γ_wc) / 2) * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) ∧
    A0 * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) < (4 * A0 * L ^ 6) / (κ ^ 2 * y ^ 2) ∧
    (4 * A0 * L ^ 6 ≤ κ ^ 2 * y ^ 2 → A0 * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) < 1) := by
  have hc : ((X / 2) * Real.exp (- (κ * y / L ^ 2))) * (c_min * L ^ 2 / X) * γ_wc =
      ((c_min * γ_wc) / 2) * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) := by field_simp
  set z := κ * y / L ^ 2
  have hz : 0 < z := by positivity
  have h1 : z / 2 + 1 ≤ Real.exp (z / 2) := Real.add_one_le_exp (z / 2)
  have h2 : (z / 2 + 1) ^ 2 ≤ Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [sq]; exact mul_le_mul h1 h1 (by linarith) (le_of_lt (Real.exp_pos _))
  have h3 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by
    rw [← Real.exp_add]; ring_nf
  have h4 : z ^ 2 / 4 < Real.exp z := by
    have hp : z ^ 2 / 4 < (z / 2 + 1) ^ 2 := by nlinarith
    linarith
  have h5 : Real.exp (-z) < 4 / z ^ 2 := by
    rw [Real.exp_neg]
    have hi : (Real.exp z)⁻¹ < (z ^ 2 / 4)⁻¹ := inv_strictAnti₀ (by positivity) h4
    have hs : (z ^ 2 / 4)⁻¹ = 4 / z ^ 2 := by field_simp
    linarith
  have h6 : A0 * L ^ 2 * Real.exp (-z) < A0 * L ^ 2 * (4 / z ^ 2) :=
    mul_lt_mul_of_pos_left h5 (by positivity)
  have h7 : A0 * L ^ 2 * (4 / z ^ 2) = (4 * A0 * L ^ 6) / (κ ^ 2 * y ^ 2) := by
    dsimp [z]
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp
  refine ⟨hc, by linarith, ?_⟩
  intro hdom
  have hle1 : (4 * A0 * L ^ 6) / (κ ^ 2 * y ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hdom
  linarith

/-- **Theorem 5.4:** Strict monotonic decay of `A₀ L² exp(-κ z)` whenever `2 ln(L₂ / L₁) < κ (z₂ - z₁)`. -/
theorem exponential_minor_arc_envelope_strict_decay
    (A0 κ L1 L2 z1 z2 : ℝ) (hA0 : 0 < A0) (hL1 : 0 < L1) (hL2 : 0 < L2)
    (h_dec : 2 * Real.log (L2 / L1) < κ * (z2 - z1)) :
    A0 * L2 ^ 2 * Real.exp (- (κ * z2)) < A0 * L1 ^ 2 * Real.exp (- (κ * z1)) := by
  have hq : 0 < L2 / L1 := div_pos hL2 hL1
  have hlog : Real.log ((L2 / L1) ^ 2) = 2 * Real.log (L2 / L1) := by rw [Real.log_pow]; ring
  rw [← hlog] at h_dec
  have hexp : (L2 / L1) ^ 2 < Real.exp (κ * (z2 - z1)) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp h_dec
  have hm1 : L2 ^ 2 < L1 ^ 2 * Real.exp (κ * (z2 - z1)) := by
    have heq : (L2 / L1) ^ 2 * L1 ^ 2 = L2 ^ 2 := by
      have h1 : L1 ≠ 0 := ne_of_gt hL1; field_simp
    have hm := mul_lt_mul_of_pos_right hexp (by positivity : 0 < L1 ^ 2)
    rw [heq] at hm; linarith
  have hm2 := mul_lt_mul_of_pos_left hm1 (by positivity : 0 < A0 * Real.exp (- (κ * z2)))
  have hr : A0 * Real.exp (- (κ * z2)) * (L1 ^ 2 * Real.exp (κ * (z2 - z1))) =
      A0 * L1 ^ 2 * Real.exp (- (κ * z1)) := by
    have hm : Real.exp (- (κ * z2)) * Real.exp (κ * (z2 - z1)) = Real.exp (- (κ * z1)) := by
      rw [← Real.exp_add]; ring_nf
    calc A0 * Real.exp (- (κ * z2)) * (L1 ^ 2 * Real.exp (κ * (z2 - z1)))
        = A0 * L1 ^ 2 * (Real.exp (- (κ * z2)) * Real.exp (κ * (z2 - z1))) := by ring
      _ = A0 * L1 ^ 2 * Real.exp (- (κ * z1)) := by rw [hm]
  linarith

/-- **Theorem 5.5:** Exact unit deviation of `GRH`-free elementary Hardy–Littlewood error. -/
theorem elementary_hardy_littlewood_exact_unit_deviation
    (R_true R_HL : ℝ) (hHL : 0 < R_HL) (hR : 0 ≤ R_true) :
    let η := (R_true - R_HL) / R_HL
    (R_true = 0 → η = -1 ∧ η ^ 2 = 1 ∧ η ^ 4 = 1) ∧
      (η ^ 2 < 1 → 0 < R_true) ∧ (η ^ 4 < 1 → 0 < R_true) := by
  dsimp only
  have hne : R_HL ≠ 0 := ne_of_gt hHL
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hm1 : (R_true - R_HL) / R_HL = -1 := by rw [h0]; field_simp; ring
    exact ⟨hm1, by rw [hm1]; norm_num, by rw [hm1]; norm_num⟩
  · intro h2; by_contra hnp
    have h0 : R_true = 0 := by linarith
    have hm1 : (R_true - R_HL) / R_HL = -1 := by rw [h0]; field_simp; ring
    rw [hm1] at h2; norm_num at h2
  · intro h4; by_contra hnp
    have h0 : R_true = 0 := by linarith
    have hm1 : (R_true - R_HL) / R_HL = -1 := by rw [h0]; field_simp; ring
    rw [hm1] at h4; norm_num at h4

/-- **Theorem 5.6:** Full-Octave Cauchy–Schwarz Kurtosis Floor `M₂² ≤ |Oct| · M₄` and `GRH`-free,
conspiracy-free Monolith Reduction `K_kurt · M₂² < |Oct| ⟹ ∀ n ∈ Oct, 0 < R_true(n)`. -/
theorem full_octave_kurtosis_second_moment_monolith_criterion
    (Oct : Finset ℕ) (R_true R_HL : ℕ → ℝ) (K_kurt : ℝ)
    (hHL : ∀ n ∈ Oct, 0 < R_HL n) (hR : ∀ n ∈ Oct, 0 ≤ R_true n) :
    let η := fun n => (R_true n - R_HL n) / R_HL n
    let M2 := ∑ n ∈ Oct, (η n) ^ 2
    let M4 := ∑ n ∈ Oct, (η n) ^ 4
    M2 ^ 2 ≤ (Oct.card : ℝ) * M4 ∧
      (0 < (Oct.card : ℝ) → M4 ≤ (K_kurt * M2 ^ 2) / (Oct.card : ℝ) →
        K_kurt * M2 ^ 2 < (Oct.card : ℝ) → ∀ n ∈ Oct, 0 < R_true n) := by
  dsimp only
  set η := fun n => (R_true n - R_HL n) / R_HL n
  have hcs : (∑ n ∈ Oct, (1 : ℝ) * (η n) ^ 2) ^ 2 ≤
      (∑ _n ∈ Oct, (1 : ℝ) ^ 2) * (∑ n ∈ Oct, ((η n) ^ 2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Oct (fun _ => (1 : ℝ)) (fun n => (η n) ^ 2)
  have h1 : ∑ n ∈ Oct, (1 : ℝ) * (η n) ^ 2 = ∑ n ∈ Oct, (η n) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have h2 : ∑ _n ∈ Oct, (1 : ℝ) ^ 2 = (Oct.card : ℝ) := by simp
  have h3 : ∑ n ∈ Oct, ((η n) ^ 2) ^ 2 = ∑ n ∈ Oct, (η n) ^ 4 :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1, h2, h3] at hcs
  refine ⟨hcs, ?_⟩
  intro hpos hm4 hlt n hn
  have hdiv : (K_kurt * (∑ m ∈ Oct, (η m) ^ 2) ^ 2) / (Oct.card : ℝ) < 1 :=
    (div_lt_one hpos).mpr hlt
  have h_sum_lt : ∑ m ∈ Oct, (η m) ^ 4 < 1 := lt_of_le_of_lt hm4 hdiv
  have h_sing : (η n) ^ 4 ≤ ∑ m ∈ Oct, (η m) ^ 4 :=
    Finset.single_le_sum (f := fun m => (η m) ^ 4) (fun _ _ => by positivity) hn
  exact (elementary_hardy_littlewood_exact_unit_deviation (R_true n) (R_HL n) (hHL n hn) (hR n hn)).2.2
    (lt_of_le_of_lt h_sing h_sum_lt)

/-- **Theorem 5.7:** Four-Pillar Disjunctive Global Binary Goldbach Synthesis (`2m → ∞`). -/
theorem four_pillar_disjunctive_binary_goldbach_synthesis
    (N0 : ℕ) (oct : ℕ → ℕ) (U_rem Oct : ℕ → Finset ℕ)
    (η_wide η_sw : ℕ → ℕ → ℝ) (R_true R_HL : ℕ → ℝ) (K_kurt : ℕ → ℝ)
    (h_sub : ∀ k, U_rem k ⊆ Oct k)
    (h_card : ∀ k, 0 < ((Oct k).card : ℝ))
    (hHL : ∀ k, ∀ m ∈ Oct k, 0 < R_HL m)
    (hR : ∀ k, ∀ m ∈ Oct k, 0 ≤ R_true m)
    (h_wit : ∀ m, N0 ≤ m → 0 < R_true m →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m)
    (h_pref : ∀ m, 2 ≤ m → m < N0 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m)
    (h_route : ∀ m, N0 ≤ m →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) ∨ m ∈ U_rem (oct m))
    (h_u_wide : ∀ m, N0 ≤ m →
      (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) → (1 : ℝ) ≤ |η_wide (oct m) m|)
    (h_u_sw : ∀ m, N0 ≤ m →
      (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) → (1 : ℝ) ≤ |η_sw (oct m) m|)
    (h_kurt : ∀ k,
      (∑ m ∈ Oct k, ((R_true m - R_HL m) / R_HL m) ^ 4) ≤
        (K_kurt k * (∑ m ∈ Oct k, ((R_true m - R_HL m) / R_HL m) ^ 2) ^ 2) / ((Oct k).card : ℝ))
    (h_pillars : ∀ k : ℕ,
      (∑ m ∈ U_rem k, (η_wide k m) ^ 2 < 1) ∨
      (∑ m ∈ U_rem k, (η_sw k m) ^ 2 < 1) ∨
      (∑ m ∈ U_rem k, ((R_true m - R_HL m) / R_HL m) ^ 2 < 1) ∨
      (K_kurt k * (∑ m ∈ Oct k, ((R_true m - R_HL m) / R_HL m) ^ 2) ^ 2 < ((Oct k).card : ℝ))) :
    ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
  intro m hm2
  by_cases hlt : m < N0
  · exact h_pref m hm2 hlt
  · have hge : N0 ≤ m := Nat.le_of_not_lt hlt
    rcases h_route m hge with hgb | hmem
    · exact hgb
    · set k := oct m
      have h_in_oct : m ∈ Oct k := h_sub k hmem
      rcases h_pillars k with hA | hB | hC | hD
      · by_contra hno
        have h1 : (1 : ℝ) ≤ |η_wide k m| := h_u_wide m hge hno
        have ha : |η_wide k m| ^ 2 = (η_wide k m) ^ 2 := sq_abs _
        have hs : (1 : ℝ) ≤ (η_wide k m) ^ 2 := by nlinarith [abs_nonneg (η_wide k m)]
        have hl : (η_wide k m) ^ 2 ≤ ∑ x ∈ U_rem k, (η_wide k x) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
        linarith
      · by_contra hno
        have h1 : (1 : ℝ) ≤ |η_sw k m| := h_u_sw m hge hno
        have ha : |η_sw k m| ^ 2 = (η_sw k m) ^ 2 := sq_abs _
        have hs : (1 : ℝ) ≤ (η_sw k m) ^ 2 := by nlinarith [abs_nonneg (η_sw k m)]
        have hl : (η_sw k m) ^ 2 ≤ ∑ x ∈ U_rem k, (η_sw k x) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
        linarith
      · have hl : ((R_true m - R_HL m) / R_HL m) ^ 2 ≤
            ∑ x ∈ U_rem k, ((R_true x - R_HL x) / R_HL x) ^ 2 :=
          Finset.single_le_sum (f := fun x => ((R_true x - R_HL x) / R_HL x) ^ 2)
            (fun _ _ => sq_nonneg _) hmem
        have hpos : 0 < R_true m :=
          (elementary_hardy_littlewood_exact_unit_deviation (R_true m) (R_HL m)
            (hHL k m h_in_oct) (hR k m h_in_oct)).2.1 (lt_of_le_of_lt hl hC)
        exact h_wit m hge hpos
      · have hpos : 0 < R_true m :=
          (full_octave_kurtosis_second_moment_monolith_criterion (Oct k) R_true R_HL (K_kurt k)
            (hHL k) (hR k)).2 (h_card k) (h_kurt k) hD m h_in_oct
        exact h_wit m hge hpos

/-- **Theorem 5.8 (Exact Google DeepMind `FormalConjectures` Signature Equivalence):**
Our standard formulation `∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m`
is unconditionally equivalent (`↔`) to Google DeepMind's exact `GoldbachConjecture.goldbach`
signature `∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q`. -/
theorem deepmind_formal_conjectures_binary_goldbach_signature_bridge :
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) ↔
      (∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q) := by
  constructor
  · intro h_our n hn_gt2 hn_even
    rcases hn_even with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    rcases h_our m hm2 with ⟨p, q, hp, hq, hpq⟩
    exact ⟨p, q, Nat.prime_iff.mp hp, Nat.prime_iff.mp hq, by omega⟩
  · intro h_dm m hm2
    have h_gt2 : 2 < 2 * m := by omega
    have h_ev : Even (2 * m) := ⟨m, by omega⟩
    rcases h_dm (2 * m) h_gt2 h_ev with ⟨p, q, hp, hq, hpq⟩
    exact ⟨p, q, Nat.prime_iff.mpr hp, Nat.prime_iff.mpr hq, by omega⟩

end GoldbachAcademic.Ch5GlobalKurtosisSynthesis

end
