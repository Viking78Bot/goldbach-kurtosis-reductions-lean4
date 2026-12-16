module

public import Mathlib
public import GoldbachKurtosisReductions.Ch1_EratosthenesRoughnessAndSemiprimeStructure
public import GoldbachKurtosisReductions.Ch2_PrimorialTotientFibresAndModularPolarization
public import GoldbachKurtosisReductions.Ch3_BilinearSieveDualityAndSpectralCoercivity
public import GoldbachKurtosisReductions.Ch4_MajorArcPinchTrigonometricRecoilAndWienerProjection
public import GoldbachKurtosisReductions.Ch5_HardyLittlewoodKurtosisAndGlobalGoldbachSynthesis

@[expose] public section

/-!
# Flagship Theorems Unifying Chapters 1–5 (`MainResults`)

Proves the seven auditable public theorems advertised in `Challenge.lean` with zero `sorry` and
only standard Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`), directly over the
concrete Goldbach representation counter `R_gb`.
-/

namespace GoldbachKurtosisReductions

open GoldbachAcademic.Ch1EratosthenesRoughness
open GoldbachAcademic.Ch2PrimorialTotientFibres
open GoldbachAcademic.Ch3BilinearSieveDuality
open GoldbachAcademic.Ch4MajorArcAndWienerProjection
open GoldbachAcademic.Ch5GlobalKurtosisSynthesis

/-- Helper: Equivalence between positive concrete `Finset.Icc` prime-pair cardinality and
existence of a Binary Goldbach representation `p + q = 2 * m` (`2 ≤ m`). -/
theorem concrete_goldbach_count_pos_iff (m : ℕ) (hm : 2 ≤ m) :
    0 < ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
  rw [Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨p, hp_mem⟩
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_icc, hp, hq⟩
    rcases Finset.mem_Icc.mp hp_icc with ⟨_, hp_hi⟩
    exact ⟨p, 2 * m - p, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, by omega⟩, hp, ?_⟩⟩
    have hsub : 2 * m - p = q := by omega
    rw [hsub]
    exact hq

/-- Helper: Explicit fast prime witnesses for `2 ≤ m ≤ 50` (`4 ≤ 2 * m ≤ 100`), avoiding deep
`decide` reductions in external kernels (`NanoDa`, `con-ron`). -/
private theorem goldbach_prefix_two_to_fifty (m : ℕ) (hm2 : 2 ≤ m) (hm50 : m ≤ 50) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hp37 : Nat.Prime 37 := by decide
  have hp41 : Nat.Prime 41 := by decide
  have hp43 : Nat.Prime 43 := by decide
  have hp47 : Nat.Prime 47 := by decide
  have hp53 : Nat.Prime 53 := by decide
  have hp59 : Nat.Prime 59 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hp67 : Nat.Prime 67 := by decide
  have hp71 : Nat.Prime 71 := by decide
  have hp73 : Nat.Prime 73 := by decide
  have hp79 : Nat.Prime 79 := by decide
  have hp83 : Nat.Prime 83 := by decide
  have hp89 : Nat.Prime 89 := by decide
  have hp97 : Nat.Prime 97 := by decide
  interval_cases m
  · exact ⟨2, 2, hp2, hp2, rfl⟩
  · exact ⟨3, 3, hp3, hp3, rfl⟩
  · exact ⟨3, 5, hp3, hp5, rfl⟩
  · exact ⟨3, 7, hp3, hp7, rfl⟩
  · exact ⟨5, 7, hp5, hp7, rfl⟩
  · exact ⟨3, 11, hp3, hp11, rfl⟩
  · exact ⟨3, 13, hp3, hp13, rfl⟩
  · exact ⟨5, 13, hp5, hp13, rfl⟩
  · exact ⟨3, 17, hp3, hp17, rfl⟩
  · exact ⟨3, 19, hp3, hp19, rfl⟩
  · exact ⟨5, 19, hp5, hp19, rfl⟩
  · exact ⟨3, 23, hp3, hp23, rfl⟩
  · exact ⟨5, 23, hp5, hp23, rfl⟩
  · exact ⟨7, 23, hp7, hp23, rfl⟩
  · exact ⟨3, 29, hp3, hp29, rfl⟩
  · exact ⟨3, 31, hp3, hp31, rfl⟩
  · exact ⟨5, 31, hp5, hp31, rfl⟩
  · exact ⟨7, 31, hp7, hp31, rfl⟩
  · exact ⟨3, 37, hp3, hp37, rfl⟩
  · exact ⟨5, 37, hp5, hp37, rfl⟩
  · exact ⟨3, 41, hp3, hp41, rfl⟩
  · exact ⟨3, 43, hp3, hp43, rfl⟩
  · exact ⟨5, 43, hp5, hp43, rfl⟩
  · exact ⟨3, 47, hp3, hp47, rfl⟩
  · exact ⟨5, 47, hp5, hp47, rfl⟩
  · exact ⟨7, 47, hp7, hp47, rfl⟩
  · exact ⟨3, 53, hp3, hp53, rfl⟩
  · exact ⟨5, 53, hp5, hp53, rfl⟩
  · exact ⟨7, 53, hp7, hp53, rfl⟩
  · exact ⟨3, 59, hp3, hp59, rfl⟩
  · exact ⟨3, 61, hp3, hp61, rfl⟩
  · exact ⟨5, 61, hp5, hp61, rfl⟩
  · exact ⟨7, 61, hp7, hp61, rfl⟩
  · exact ⟨3, 67, hp3, hp67, rfl⟩
  · exact ⟨5, 67, hp5, hp67, rfl⟩
  · exact ⟨3, 71, hp3, hp71, rfl⟩
  · exact ⟨3, 73, hp3, hp73, rfl⟩
  · exact ⟨5, 73, hp5, hp73, rfl⟩
  · exact ⟨7, 73, hp7, hp73, rfl⟩
  · exact ⟨3, 79, hp3, hp79, rfl⟩
  · exact ⟨5, 79, hp5, hp79, rfl⟩
  · exact ⟨3, 83, hp3, hp83, rfl⟩
  · exact ⟨5, 83, hp5, hp83, rfl⟩
  · exact ⟨7, 83, hp7, hp83, rfl⟩
  · exact ⟨3, 89, hp3, hp89, rfl⟩
  · exact ⟨5, 89, hp5, hp89, rfl⟩
  · exact ⟨7, 89, hp7, hp89, rfl⟩
  · exact ⟨19, 79, hp19, hp79, rfl⟩
  · exact ⟨3, 97, hp3, hp97, rfl⟩

/-- **Theorem 1.1:** Proof matching `Challenge.lean`. -/
theorem fourth_root_zero_parity_window_and_semiprime_rigidity
    (n B H : ℕ) (hB : 2 ≤ B) (h_top : B ^ 2 < 2 * n) :
    ((∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ B < q ∧ q < B ^ 2 ∧ p + q = 2 * n) ↔
      (∃ q : ℕ, B < q ∧ q < B ^ 2 ∧
        (∀ r : ℕ, Nat.Prime r → r ≤ B → ¬ (r ∣ q)) ∧ Nat.Prime (2 * n - q))) ∧
    ((∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ 2 * n) →
      ¬ Nat.Prime n ∧
      (∀ P : ℕ, Nat.Prime P → 2 * n - B ^ 2 < P → P < 2 * n - B →
        ∃ r : ℕ, Nat.Prime r ∧ r ≤ B ∧ r ∣ (2 * n - P)) ∧
      (2 * n < (H + 1) ^ 3 →
        ∀ q : ℕ, Nat.Prime q → q + 2 ≤ 2 * n →
          (∀ r : ℕ, Nat.Prime r → r ≤ H → ¬ (r ∣ (2 * n - q))) →
          ∃ u v : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ H < u ∧ H < v ∧ 2 * n - q = u * v)) ∧
    (∀ q1 q2 u : ℕ, q1 < q2 → q2 ≤ 2 * n → q2 - q1 ≤ H → H < u →
      ¬ (u ∣ (2 * n - q1) ∧ u ∣ (2 * n - q2))) := by
  refine ⟨zero_parity_window_partner_equivalence n B hB (le_of_lt h_top), ?_, ?_⟩
  · intro h_fail
    rcases counterexample_forces_composite_midpoint_and_small_divisor n B hB h_top h_fail with
      ⟨hn_comp, h_div⟩
    refine ⟨hn_comp, h_div, ?_⟩
    intro h_cube q hq hq_le h_rough
    have h_not_prime : ¬ Nat.Prime (2 * n - q) := fun hp_part =>
      h_fail (2 * n - q) q hp_part hq (by omega)
    exact cube_root_rough_composite_is_exact_semiprime (2 * n - q) H (by omega) (by omega)
      h_not_prime h_rough
  · intro q1 q2 u hlt hle hspan hu ⟨hd1, hd2⟩
    exact rough_factor_injectivity_on_bounded_span (2 * n) q1 q2 H u hlt hle hspan hu hd1 hd2

/-- **Theorem 1.2:** Proof matching `Challenge.lean`. -/
theorem semiprime_mod_six_polarization_and_neighbor_factor_disjointness
    (u v h : ℕ) (hu : Nat.Prime u) (hv : Nat.Prime v) (hu3 : 3 < u) (hv3 : 3 < v)
    (hh : 0 < h) (hhu : h < u) (hhv : h < v) :
    ((u * v) % 6 = 1 → u % 6 = v % 6 ∧ 3 ∣ (u * v + 2) ∧ 3 ∣ (u * v - 4)) ∧
    ((u * v) % 6 = 5 → u % 6 ≠ v % 6 ∧ 3 ∣ (u * v - 2) ∧ 3 ∣ (u * v + 4)) ∧
    (¬ (u ∣ (u * v + h)) ∧ ¬ (v ∣ (u * v + h)) ∧
      ¬ (u ∣ (u * v - h)) ∧ ¬ (v ∣ (u * v - h))) := by
  have hu2 : u % 2 = 1 := hu.eq_two_or_odd.resolve_left (by omega)
  have hv2 : v % 2 = 1 := hv.eq_two_or_odd.resolve_left (by omega)
  have hu_nd3 : ¬ (3 ∣ u) := fun hd => by
    rcases (Nat.dvd_prime hu).mp hd with h1 | h3 <;> omega
  have hv_nd3 : ¬ (3 ∣ v) := fun hd => by
    rcases (Nat.dvd_prime hv).mp hd with h1 | h3 <;> omega
  have huv_ge : 16 ≤ u * v := by nlinarith
  have hle : h ≤ u * v := by nlinarith
  rcases semiprime_mod_six_factor_alignment_and_neighbor_divisibility u v hu2 hv2 hu_nd3 hv_nd3 with
    ⟨h_case1, h_case5⟩
  exact ⟨fun h1 => h_case1 h1 (by omega), fun h5 => h_case5 h5 (by omega),
    rough_semiprime_neighbor_translate_factor_disjointness u v h hh hhu hhv hle⟩

/-- **Theorem 1.3:** Proof matching `Challenge.lean`. -/
theorem buchstab_bilinear_role_reversal_duality_and_jurkat_richert_kiss
    (e_gamma HL α t θ : ℝ) (heg : e_gamma ≠ 0) (hHL : 0 < HL)
    (hα : 0 < α) (hαθ : α < θ) (ht : 0 < t) (htθ : t < θ) (hθ : θ < 1) :
    (3 / e_gamma) * (2 * e_gamma * Real.log 2 / 3) * HL = (2 * Real.log 2) * HL ∧
    (1 + Real.log 2) * HL - (2 * Real.log 2) * HL = (1 - Real.log 2) * HL ∧
    0 < (1 - Real.log 2) * HL ∧
    Real.log ((θ - α) / (1 - α)) < 0 ∧
    2 / (t * (θ - t)) - 2 / (θ * t * (1 - t)) =
      2 * (1 - θ) / (θ * (θ - t) * (1 - t)) ∧
    0 < 2 / (t * (θ - t)) - 2 / (θ * t * (1 - t)) := by
  rcases jurkat_richert_cube_root_parity_kiss_identity e_gamma HL heg hHL with ⟨hk1, hk2, hk3⟩
  have h_var := (buchstab_threshold_variation_parity_conservation α θ hα hαθ hθ).2
  rcases bilinear_role_reversal_integrand_duality t θ ht htθ (le_of_lt hθ) with ⟨h_id, _, _⟩
  have hθ_pos : 0 < θ := lt_trans ht htθ
  have h_sub1 : 0 < θ - t := by linarith
  have h_sub2 : 0 < 1 - t := by linarith
  have h_num : 0 < 1 - θ := by linarith
  have h_strict : 0 < 2 / (t * (θ - t)) - 2 / (θ * t * (1 - t)) := by
    rw [h_id]
    positivity
  exact ⟨hk1, hk2, hk3, h_var, h_id, h_strict⟩

/-- **Theorem 1.4:** Proof matching `Challenge.lean`. -/
theorem disjoint_wide_farey_arcs_and_de_la_vallee_poussin_recoil
    (a1 a2 : ℤ) (q1 q2 q Q0 H : ℕ) (θ ε : ℝ)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (h1Q : q1 ≤ Q0) (h2Q : q2 ≤ Q0)
    (h_pinch : 2 * Q0 < H) (h_neq : a1 * (q2 : ℤ) ≠ a2 * (q1 : ℤ))
    (h_dir : 1 ≤ q ∧ q < H) (h_minor : ¬ (q ≤ Q0)) :
    (1 : ℝ) / ((q1 : ℝ) * (H : ℝ)) + (1 : ℝ) / ((q2 : ℝ) * (H : ℝ)) <
      |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| ∧
    (Q0 < q ∧ q < H) ∧
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) ∧
    3 - 4 * Real.cos (2 * θ) + Real.cos (4 * θ) = 8 * (Real.sin θ) ^ 4 ∧
    (Real.cos θ ≤ -1 + ε → 0 ≤ ε → ε ≤ 1 → 1 - 4 * ε + 2 * ε ^ 2 ≤ Real.cos (2 * θ)) := by
  have h_farey :=
    disjoint_wide_major_arcs_of_double_cutoff_lt_scale a1 a2 q1 q2 Q0 H hq1 hq2 h1Q h2Q h_pinch h_neq
  have h_cond := single_dyadic_octave_minor_arc_conductor_pinch q Q0 H h_dir h_minor
  rcases de_la_vallee_poussin_and_fourth_power_phase_recoil θ ε with ⟨hp1, hp2, hp3, hp4⟩
  exact ⟨h_farey, h_cond, hp1, hp2, hp3, hp4⟩

/-- **Theorem 1.5:** Proof matching `Challenge.lean`. -/
theorem concrete_goldbach_counter_and_kurtosis_monolith_criterion
    (Oct : Finset ℕ) (R_HL : ℕ → ℝ) (K_kurt : ℝ)
    (hOct : ∀ m ∈ Oct, 2 ≤ m) (hHL : ∀ m ∈ Oct, 0 < R_HL m) :
    let R_gb : ℕ → ℕ := fun m =>
      ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
    let η : ℕ → ℝ := fun m => ((R_gb m : ℝ) - R_HL m) / R_HL m
    let E_zero : Finset ℕ := Oct.filter (fun m => R_gb m = 0)
    let M2 : ℝ := ∑ m ∈ Oct, (η m) ^ 2
    let M4 : ℝ := ∑ m ∈ Oct, (η m) ^ 4
    (∀ m : ℕ, 2 ≤ m →
      (0 < R_gb m ↔ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m)) ∧
    (∀ m ∈ E_zero, η m = -1 ∧ (η m) ^ 2 = 1 ∧ (η m) ^ 4 = 1) ∧
    (E_zero.card : ℝ) ≤ M2 ∧
    (E_zero.card : ℝ) ≤ M4 ∧
    M2 ^ 2 ≤ (Oct.card : ℝ) * M4 ∧
    (0 < (Oct.card : ℝ) → M4 ≤ (K_kurt * M2 ^ 2) / (Oct.card : ℝ) →
      K_kurt * M2 ^ 2 < (Oct.card : ℝ) →
      E_zero = ∅ ∧ ∀ m ∈ Oct, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) := by
  dsimp only
  set R_gb : ℕ → ℕ := fun m =>
    ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
  set η : ℕ → ℝ := fun m => ((R_gb m : ℝ) - R_HL m) / R_HL m
  set E_zero : Finset ℕ := Oct.filter (fun m => R_gb m = 0)
  have hR_nonneg : ∀ m ∈ Oct, (0 : ℝ) ≤ (R_gb m : ℝ) := fun m _ => Nat.cast_nonneg _
  have h_unit_all : ∀ m ∈ E_zero, η m = -1 ∧ (η m) ^ 2 = 1 ∧ (η m) ^ 4 = 1 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_oct, hm_z⟩
    have hm_zr : (R_gb m : ℝ) = 0 := by exact_mod_cast hm_z
    exact (elementary_hardy_littlewood_exact_unit_deviation (R_gb m : ℝ) (R_HL m)
      (hHL m hm_oct) (hR_nonneg m hm_oct)).1 hm_zr
  have h_sub : E_zero ⊆ Oct := Finset.filter_subset _ _
  have h_cheb2 : (E_zero.card : ℝ) ≤ ∑ m ∈ Oct, (η m) ^ 2 :=
    (chebyshev_parseval_exceptional_set_upper_bound Oct E_zero η h_sub
      (fun m hm => by rw [(h_unit_all m hm).1]; norm_num)).1
  have h_cheb4 : (E_zero.card : ℝ) ≤ ∑ m ∈ Oct, (η m) ^ 4 := by
    have h1 : ∑ _m ∈ E_zero, (1 : ℝ) ≤ ∑ m ∈ E_zero, (η m) ^ 4 :=
      Finset.sum_le_sum (fun m hm => by rw [(h_unit_all m hm).2.2])
    have h2 : ∑ m ∈ E_zero, (η m) ^ 4 ≤ ∑ m ∈ Oct, (η m) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun m _ _ => by positivity)
    have hc : (E_zero.card : ℝ) = ∑ _m ∈ E_zero, (1 : ℝ) := by simp
    linarith
  rcases full_octave_kurtosis_second_moment_monolith_criterion Oct (fun m => (R_gb m : ℝ)) R_HL K_kurt
      hHL hR_nonneg with ⟨h_cs, h_mono⟩
  refine ⟨concrete_goldbach_count_pos_iff, h_unit_all, h_cheb2, h_cheb4, h_cs, ?_⟩
  intro h_pos h_m4 h_lt
  have h_all_pos : ∀ m ∈ Oct, (0 : ℝ) < (R_gb m : ℝ) := h_mono h_pos h_m4 h_lt
  refine ⟨?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_oct, hm_z⟩
    have h_gt : (0 : ℝ) < (R_gb m : ℝ) := h_all_pos m hm_oct
    have h_eq : (R_gb m : ℝ) = 0 := by exact_mod_cast hm_z
    linarith
  · intro m hm_oct
    have h_nat_pos : 0 < R_gb m := by exact_mod_cast (h_all_pos m hm_oct)
    exact (concrete_goldbach_count_pos_iff m (hOct m hm_oct)).mp h_nat_pos

/-- **Theorem 1.6:** Proof matching `Challenge.lean`. -/
theorem verified_finite_prefix_and_exponential_envelope_decay
    (X c_min γ_wc A0 κ L y L1 L2 z1 z2 : ℝ)
    (hX : X ≠ 0) (hA0 : 0 < A0) (hκ : 0 < κ) (hL : 0 < L) (hy : 0 < y)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (h_dec : 2 * Real.log (L2 / L1) < κ * (z2 - z1)) :
    (∀ m : ℕ, 2 ≤ m → m ≤ 50 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) ∧
    ((X / 2) * Real.exp (- (κ * y / L ^ 2))) * (c_min * L ^ 2 / X) * γ_wc =
      ((c_min * γ_wc) / 2) * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) ∧
    A0 * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) < (4 * A0 * L ^ 6) / (κ ^ 2 * y ^ 2) ∧
    (4 * A0 * L ^ 6 ≤ κ ^ 2 * y ^ 2 → A0 * L ^ 2 * Real.exp (- (κ * y / L ^ 2)) < 1) ∧
    A0 * L2 ^ 2 * Real.exp (- (κ * z2)) < A0 * L1 ^ 2 * Real.exp (- (κ * z1)) := by
  rcases exponential_minor_arc_envelope_scale_cancellation_and_bound X c_min γ_wc A0 κ L y
      hX hA0 hκ hL hy with ⟨he1, he2, he3⟩
  have he4 := exponential_minor_arc_envelope_strict_decay A0 κ L1 L2 z1 z2 hA0 hL1 hL2 h_dec
  exact ⟨goldbach_prefix_two_to_fifty, he1, he2, he3, he4⟩

/-- **Theorem 1.7:** Proof matching `Challenge.lean`. -/
theorem conditional_four_pillar_closure_of_formal_conjectures_goldbach
    (N0 : ℕ) (oct : ℕ → ℕ) (U_rem Oct : ℕ → Finset ℕ)
    (η_wide η_sw : ℕ → ℕ → ℝ) (R_HL K_kurt : ℕ → ℝ)
    (h_sub : ∀ k, U_rem k ⊆ Oct k)
    (h_card : ∀ k, 0 < ((Oct k).card : ℝ))
    (hHL : ∀ k, ∀ m ∈ Oct k, 0 < R_HL m)
    (h_pref : ∀ m, 2 ≤ m → m < N0 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m)
    (h_route : ∀ m, N0 ≤ m →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) ∨ m ∈ U_rem (oct m))
    (h_u_wide : ∀ m, N0 ≤ m →
      (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) → (1 : ℝ) ≤ |η_wide (oct m) m|)
    (h_u_sw : ∀ m, N0 ≤ m →
      (¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) → (1 : ℝ) ≤ |η_sw (oct m) m|)
    (h_kurt : ∀ k,
      let R_gb : ℕ → ℕ := fun m =>
        ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
      (∑ m ∈ Oct k, (((R_gb m : ℝ) - R_HL m) / R_HL m) ^ 4) ≤
        (K_kurt k * (∑ m ∈ Oct k, (((R_gb m : ℝ) - R_HL m) / R_HL m) ^ 2) ^ 2) / ((Oct k).card : ℝ))
    (h_pillars : ∀ k : ℕ,
      let R_gb : ℕ → ℕ := fun m =>
        ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
      (∑ m ∈ U_rem k, (η_wide k m) ^ 2 < 1) ∨
      (∑ m ∈ U_rem k, (η_sw k m) ^ 2 < 1) ∨
      (∑ m ∈ U_rem k, (((R_gb m : ℝ) - R_HL m) / R_HL m) ^ 2 < 1) ∨
      (K_kurt k * (∑ m ∈ Oct k, (((R_gb m : ℝ) - R_HL m) / R_HL m) ^ 2) ^ 2 < ((Oct k).card : ℝ))) :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q := by
  set R_gb : ℕ → ℕ := fun m =>
    ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
  have h_our : ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
    intro m hm2
    by_cases hlt : m < N0
    · exact h_pref m hm2 hlt
    · have hge : N0 ≤ m := Nat.le_of_not_lt hlt
      exact four_pillar_disjunctive_binary_goldbach_synthesis
        (max N0 2) oct U_rem Oct η_wide η_sw (fun x => (R_gb x : ℝ)) R_HL K_kurt
        h_sub h_card hHL (fun _ _ _ => Nat.cast_nonneg _)
        (fun x hx hpos =>
          (concrete_goldbach_count_pos_iff x (le_trans (le_max_right N0 2) hx)).mp
            (by exact_mod_cast hpos))
        (fun x hx2 hxlt => h_pref x hx2 (by omega))
        (fun x hx => h_route x (le_trans (le_max_left N0 2) hx))
        (fun x hx => h_u_wide x (le_trans (le_max_left N0 2) hx))
        (fun x hx => h_u_sw x (le_trans (le_max_left N0 2) hx))
        h_kurt h_pillars m hm2
  exact deepmind_formal_conjectures_binary_goldbach_signature_bridge.mp h_our

end GoldbachKurtosisReductions

end
