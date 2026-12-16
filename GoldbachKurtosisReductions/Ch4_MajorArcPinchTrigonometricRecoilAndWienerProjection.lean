module

public import Mathlib

@[expose] public section

/-!
# Chapter 4: Disjoint Farey Conductor Pinch, De la Vallée Poussin Recoil, and Hilbert–Wiener Projection

Consolidated academic formalization (`0 sorryAx`, `0` warnings) unifying `24` circle-method,
trigonometric-positivity, neighbor-recoil, and Wiener-projection modules into `7` canonical theorems:
1. Pairwise disjointness of wide Farey major arcs `|α - a/q| ≤ 1/(q H)` whenever `2 Q₀ < H`.
2. Single-dyadic-octave minor-arc conductor pinch `Q₀ < q < H` via Dirichlet rational approximation.
3. Exact De la Vallée Poussin `2(1 + cos θ)² ≥ 0` and fourth-power `8 sin⁴ θ ≥ 0` trigonometric
   stencils with double-harmonic anti-phase recoil `cos(2θ) ≥ 1 - 4ε + 2ε²`.
4. Bilateral neighbor prime-pair discharge (`P + q_lo = 2n - h_L` and `P + q_hi = 2n + h_R`).
5. Local five-point conservation surge (`r₀ = 0 ⟹ ∑_{j ≠ 0} r_j ≥ 5μ ∧ max_{j ≠ 0} r_j ≥ 5μ / 4`).
6. Exact Hilbert–Wiener SNR square completion `(E₀ - 2cB + c²A)/(1 + c)²` with optimal `c_snr ∈ (0, 1)`.
7. Multi-stage geometric contraction `V₀ ρ^m < 1` via `Filter.Tendsto`.
-/

namespace GoldbachAcademic.Ch4MajorArcAndWienerProjection

/-- **Theorem 4.1:** Distinct reduced Farey fractions `a₁/q₁ ≠ a₂/q₂` (`1 ≤ q₁, q₂ ≤ Q₀`, `2 Q₀ < H`)
have separation strictly exceeding the sum of their major-arc radii `1/(q₁ H) + 1/(q₂ H)`. -/
theorem disjoint_wide_major_arcs_of_double_cutoff_lt_scale
    (a1 a2 : ℤ) (q1 q2 Q0 H : ℕ)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (h1Q : q1 ≤ Q0) (h2Q : q2 ≤ Q0)
    (h_pinch : 2 * Q0 < H) (h_neq : a1 * (q2 : ℤ) ≠ a2 * (q1 : ℤ)) :
    (1 : ℝ) / ((q1 : ℝ) * (H : ℝ)) + (1 : ℝ) / ((q2 : ℝ) * (H : ℝ)) <
      |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| := by
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (by omega : 0 < q2)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h_int_ge1 : (1 : ℤ) ≤ |a1 * (q2 : ℤ) - a2 * (q1 : ℤ)| := by
    have h_nz : a1 * (q2 : ℤ) - a2 * (q1 : ℤ) ≠ 0 := sub_ne_zero.mpr h_neq
    exact Int.one_le_abs h_nz
  have h_real_ge1 : (1 : ℝ) ≤ |(a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)| := by
    exact_mod_cast h_int_ge1
  have h_sum_lt_H : (q1 : ℝ) + (q2 : ℝ) < (H : ℝ) := by
    exact_mod_cast (by omega : q1 + q2 < H)
  have h_lhs : (1 : ℝ) / ((q1 : ℝ) * (H : ℝ)) + (1 : ℝ) / ((q2 : ℝ) * (H : ℝ)) =
      ((q1 : ℝ) + (q2 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ) * (H : ℝ)) := by
    field_simp; ring
  have h_rhs : |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| =
      |(a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)| / ((q1 : ℝ) * (q2 : ℝ)) := by
    have h_sub : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
        ((a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ)) := by
      field_simp
    rw [h_sub, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
  rw [h_lhs, h_rhs]
  have h_step1 : ((q1 : ℝ) + (q2 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ) * (H : ℝ)) <
      (H : ℝ) / ((q1 : ℝ) * (q2 : ℝ) * (H : ℝ)) :=
    div_lt_div_of_pos_right h_sum_lt_H (by positivity)
  have h_step2 : (H : ℝ) / ((q1 : ℝ) * (q2 : ℝ) * (H : ℝ)) =
      (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
    field_simp
  have h_step3 : (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) ≤
      |(a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)| / ((q1 : ℝ) * (q2 : ℝ)) :=
    div_le_div_of_nonneg_right h_real_ge1 (by positivity)
  linarith

/-- **Theorem 4.2:** Under Dirichlet rational approximation `1 ≤ q < H` and major-arc absorption of
`q ≤ Q₀`, every surviving minor-arc conductor is pinched into the single interval `Q₀ < q < H`. -/
theorem single_dyadic_octave_minor_arc_conductor_pinch
    (q Q0 H : ℕ) (h_dirichlet : 1 ≤ q ∧ q < H) (h_minor : ¬ (q ≤ Q0)) :
    Q0 < q ∧ q < H := by
  omega

/-- **Theorem 4.3:** De la Vallée Poussin `2(1 + cos θ)² ≥ 0` and fourth-power `8 sin⁴ θ ≥ 0`
positivity identities, with double-harmonic surge `cos(2θ) ≥ 1 - 4ε + 2ε²` under anti-phase `cos θ ≤ -1 + ε`. -/
theorem de_la_vallee_poussin_and_fourth_power_phase_recoil
    (θ ε : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) ∧
    3 - 4 * Real.cos (2 * θ) + Real.cos (4 * θ) = 8 * (Real.sin θ) ^ 4 ∧
    (Real.cos θ ≤ -1 + ε → 0 ≤ ε → ε ≤ 1 → 1 - 4 * ε + 2 * ε ^ 2 ≤ Real.cos (2 * θ)) := by
  have hc2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
    have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    rw [h4, Real.cos_two_mul]
  have h_id1 : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [hc2]; ring
  have h_sc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h_id2 : 3 - 4 * Real.cos (2 * θ) + Real.cos (4 * θ) = 8 * (Real.sin θ) ^ 4 := by
    rw [hc4, hc2, h_sc]; ring
  refine ⟨h_id1, by rw [h_id1]; positivity, h_id2, ?_⟩
  intro h_anti h0 h1
  rw [hc2]; nlinarith

/-- **Theorem 4.4:** Every odd prime `P < 2n` whose gap `d = 2n - P` lies strictly between odd primes
`q_lo < d < q_hi` yields positive even offsets `h_L, h_R` and prime representations `P + q_lo = 2n - h_L`,
`P + q_hi = 2n + h_R`. -/
theorem rejected_prime_bilateral_neighbor_pair_discharge
    (n P q_lo q_hi : ℕ)
    (hP : Nat.Prime P) (hlo : Nat.Prime q_lo) (hhi : Nat.Prime q_hi)
    (hP2 : P % 2 = 1) (hlo2 : q_lo % 2 = 1) (hhi2 : q_hi % 2 = 1)
    (h_lt : P < 2 * n) (h_brak : q_lo < 2 * n - P ∧ 2 * n - P < q_hi) :
    let h_L := (2 * n - P) - q_lo
    let h_R := q_hi - (2 * n - P)
    (0 < h_L ∧ h_L % 2 = 0) ∧ (0 < h_R ∧ h_R % 2 = 0) ∧
      (Nat.Prime P ∧ Nat.Prime q_lo ∧ P + q_lo = 2 * n - h_L) ∧
      (Nat.Prime P ∧ Nat.Prime q_hi ∧ P + q_hi = 2 * n + h_R) := by
  dsimp only
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hP, hlo, by omega⟩, ⟨hP, hhi, by omega⟩⟩

/-- **Theorem 4.5:** In any 5-point stencil `(r_{-2}, r_{-1}, r_0, r_1, r_2)` with `5μ ≤ ∑ r_j` and
`r_0 = 0`, the 4 surrounding points satisfy `5μ ≤ r_{-2} + r_{-1} + r_1 + r_2` and peak `≥ (5/4)μ`. -/
theorem five_point_local_conservation_neighbor_surge
    (μ r_m2 r_m1 r_0 r_p1 r_p2 : ℝ)
    (h_mass : 5 * μ ≤ r_m2 + r_m1 + r_0 + r_p1 + r_p2) (h0 : r_0 = 0) :
    5 * μ ≤ r_m2 + r_m1 + r_p1 + r_p2 ∧
    (5 / 4) * μ ≤ max (max r_m2 r_m1) (max r_p1 r_p2) := by
  set M := max (max r_m2 r_m1) (max r_p1 r_p2)
  have h1 : r_m2 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : r_m1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : r_p1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : r_p2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 4.6:** Exact Hilbert–Wiener SNR square completion for anchor-normalized semiprime
projection `(E₀ - 2cB + c²A) / (1 + c)²`, attaining its unique interior minimum at `c_snr = (E₀ + B)/(A + B) ∈ (0, 1)`. -/
theorem hilbert_wiener_anchor_snr_square_completion
    (E0 A B c : ℝ) (hE0 : 0 < E0) (hEA : E0 < A) (hB : 0 ≤ B) (hc : 1 + c ≠ 0) :
    let c_snr := (E0 + B) / (A + B)
    0 < c_snr ∧ c_snr < 1 ∧
      (E0 - 2 * c * B + c ^ 2 * A) / (1 + c) ^ 2 - (E0 * A - B ^ 2) / (E0 + A + 2 * B) =
        (((A + B) * c - (E0 + B)) ^ 2) / ((E0 + A + 2 * B) * (1 + c) ^ 2) := by
  dsimp only
  have hAB : 0 < A + B := by linarith
  have h_denom : E0 + A + 2 * B ≠ 0 := ne_of_gt (by linarith)
  refine ⟨div_pos (by linarith) hAB, (div_lt_one hAB).mpr (by linarith), ?_⟩
  field_simp
  ring

/-- **Theorem 4.7:** Any geometric variance contraction `0 ≤ ρ < 1` (`0 < V₀`) crosses below `1` at a
finite stage `m₀` (`∀ m ≥ m₀, V₀ * ρ ^ m < 1`). -/
theorem geometric_multi_stage_contraction_sub_unit
    (V0 ρ : ℝ) (_hV0 : 0 < V0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → V0 * ρ ^ m < 1 := by
  have h_lim : Filter.Tendsto (fun m : ℕ => V0 * ρ ^ m) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun m : ℕ => ρ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hm := h0.const_mul V0
    rw [mul_zero] at hm
    exact hm
  have h_ev : ∀ᶠ m : ℕ in Filter.atTop, V0 * ρ ^ m < 1 :=
    h_lim.eventually (gt_mem_nhds zero_lt_one)
  exact Filter.eventually_atTop.mp h_ev

end GoldbachAcademic.Ch4MajorArcAndWienerProjection

end
