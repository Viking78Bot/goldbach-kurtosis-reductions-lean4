module

public import Mathlib
public import GoldbachKurtosisReductions.Ch7_EdgeSemiprimeNegligibility
public import GoldbachKurtosisReductions.Ch7A_DyadicPrimeReciprocal
public import GoldbachKurtosisReductions.Ch7B_TwoFormCRT
public import GoldbachKurtosisReductions.Ch7C_SelbergDiagonalization
public import GoldbachKurtosisReductions.Ch7D_RadicalHarmonicLowerBound

@[expose] public section

/-!
# Chapter 7E: Unconditional Closure of `F_edge = o(HL)`, Liouville Parity Localization, and `N_{22}` Semiprime-Ally Identity

Eliminates BOTH analytic hypotheses (`h_sel_coprime` and `h_mertens`) from Chapter 7, proving an
unconditional, parameter-free logarithmic-saving bound on the Bombieri–Vinogradov boundary collar
`F_edge`, and formalizes the exact post-Chapter-7 parity localization mechanisms:

1. **Unconditional Two-Form Selberg Fiber Bound (`unconditional_F_u_upper_bound`):**
   For `51 ≤ m` (`2m ≥ 102`), `2m < (H + 1)³`, and EVERY prime `u ∈ (H, ⌊√(2m - 2)⌋]`:
   `(F_u m u : ℝ) ≤ 512 · (2m / φ(2m)) · (2m / (u · log²(2m)))`.
2. **Concrete Singular Series Domination (`totient_ratio_le_two_mul_singularSeries`):**
   For `singularSeries C2 m := 2 * C2 * ∏_{p ∣ 2m, p > 2} (p - 1)/(p - 2)` with `1/2 ≤ C2`,
   `2m / φ(2m) ≤ 2 · singularSeries C2 m`.
3. **Unconditional `F_edge` Bound (`unconditional_F_edge_upper_bound` — ZERO Analytic Hypotheses):**
   For `51 ≤ m`, `2m < (H + 1)³`, `1 ≤ B`, and `U0 = ⌊√(2m) / (log 2m)^B⌋`:
   - `(F_edge m H U0 : ℝ) ≤ 2 + 6144 * B * (2m / φ(2m)) * (2m * log(log 2m)) / (log 2m)³`;
   - `(F_edge m H U0 : ℝ) ≤ 2 + 12288 * B * singularSeries C2 m * (2m * log(log 2m)) / (log 2m)³` (`1/2 ≤ C2`).
4. **Liouville Sign Localization & Two-Sided Rough Lattice `N₁₁ = S₁ - S₂ + N₂₂` (`liouville_and_two_sided_n22_synthesis`):**
   - Exact Liouville identity `2 * W_prime = G - ∑_{q ∈ roughPrimeShifts} λ_Liouville(2m - q)`;
   - Exact Balloon deflation step `|(B \ (P + q))| = |B| - |B ∩ (P + q)|`;
   - Exact two-sided `H`-rough lattice identity `N₁₁ = S₁ - S₂ + N₂₂` (`N₁₂ = N₂₁`), turning
     semiprime+semiprime sums `u v + r s = 2m` (`N₂₂`) into a positive ally (`S₂ - S₁ < N₂₂ ⟹ 0 < N₁₁`).
-/

namespace GoldbachAcademic.Ch7EUnconditionalEdgeClosure

open GoldbachAcademic.Ch6ConcreteBilinearClosure
open GoldbachAcademic.Ch7EdgeSemiprimeNegligibility
open GoldbachAcademic.Ch7ADyadicPrimeReciprocal
open GoldbachAcademic.Ch7BTwoFormCRT
open GoldbachAcademic.Ch7CSelbergDiagonalization
open GoldbachAcademic.Ch7DRadicalHarmonicLowerBound

/-! ## Section 7E.1: Unconditional Two-Form Selberg Fiber Bound (`C_sel = 512` on `2m / φ(2m)`) -/

/-- Elementary calculus-free bound `2 * L² * exp(-L / 10) < 112` for all `0 < L`,
derived from `1 + t ≤ exp t` at `t = L / 20 - 1` and `2.7182818283 < exp 1`. -/
theorem two_L_sq_exp_neg_tenth_lt_112 {L : ℝ} (hL : 0 < L) :
    2 * L ^ 2 * Real.exp (- (L / 10)) < 112 := by
  set w : ℝ := L / 20
  have hw_pos : 0 < w := by positivity
  have h1 : w ≤ Real.exp (w - 1) := by
    have ha := Real.add_one_le_exp (w - 1)
    linarith
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : w * Real.exp 1 ≤ Real.exp w := by
    calc w * Real.exp 1
        ≤ Real.exp (w - 1) * Real.exp 1 := mul_le_mul_of_nonneg_right h1 (le_of_lt he1_pos)
      _ = Real.exp ((w - 1) + 1) := (Real.exp_add (w - 1) 1).symm
      _ = Real.exp w := by ring_nf
  have h3 : (w * Real.exp 1) ^ 2 ≤ (Real.exp w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h_exp_sq : (Real.exp w) ^ 2 = Real.exp (L / 10) := by
    dsimp [w]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [h_exp_sq] at h3
  have h_prod_one : Real.exp (L / 10) * Real.exp (- (L / 10)) = 1 := by
    rw [← Real.exp_add]; simp
  have h_mul := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos (- (L / 10))))
  rw [h_prod_one] at h_mul
  have h_lhs_alg :
      (w * Real.exp 1) ^ 2 * Real.exp (- (L / 10)) =
        (2 * L ^ 2 * Real.exp (- (L / 10))) * ((Real.exp 1) ^ 2 / 800) := by
    dsimp [w]; ring
  rw [h_lhs_alg] at h_mul
  have he1_sq_gt : (800 : ℝ) / 112 < (Real.exp 1) ^ 2 := by
    have he_gt := Real.exp_one_gt_d9
    nlinarith
  have h_bound : 2 * L ^ 2 * Real.exp (- (L / 10)) ≤ 800 / (Real.exp 1) ^ 2 := by
    have he2_pos : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos he1_pos
    rw [le_div_iff₀ he2_pos]
    nlinarith
  have h_strict : (800 : ℝ) / (Real.exp 1) ^ 2 < 112 := by
    have he2_pos : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos he1_pos
    rw [div_lt_iff₀ he2_pos]
    nlinarith
  exact lt_of_le_of_lt h_bound h_strict

/-- **Theorem 7E.1 (Unconditional Two-Form Selberg Fiber Bound):**
For `51 ≤ m` (`2m ≥ 102`), `2 * m < (H + 1) ^ 3`, and EVERY prime `u` with `H < u` and
`u * u ≤ 2 * m - 2`,
`(F_u m u : ℝ) ≤ 512 * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * (2 * m : ℝ) / ((u : ℝ) * (Real.log (2 * m : ℝ)) ^ 2)`. -/
theorem unconditional_F_u_upper_bound
    (m H u : ℕ) (hm : 51 ≤ m) (hcube : 2 * m < (H + 1) ^ 3)
    (hu : u.Prime) (hu_gt : H < u) (hu_sq : u * u ≤ 2 * m - 2) :
    (F_u m u : ℝ) ≤
      512 * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * (2 * m : ℝ) /
        ((u : ℝ) * (Real.log (2 * m : ℝ)) ^ 2) := by
  set N_r : ℝ := (2 * m : ℝ)
  set L : ℝ := Real.log N_r
  set X : ℝ := N_r / (u : ℝ)
  have hN_ge102 : (102 : ℝ) ≤ N_r := by dsimp [N_r]; exact_mod_cast (by omega : 102 ≤ 2 * m)
  have hN_pos : 0 < N_r := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu.pos
  have hu_sq_lt_N : (u : ℝ) ^ 2 < N_r := by
    have h1 : ((u * u : ℕ) : ℝ) ≤ ((2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast hu_sq
    have h2 : ((2 * m - 2 : ℕ) : ℝ) < N_r := by
      dsimp [N_r]; rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; linarith
    have h3 : ((u * u : ℕ) : ℝ) = (u : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hN_lt_X2 : N_r < X ^ 2 := by
    dsimp [X]
    have hu2_pos : 0 < (u : ℝ) ^ 2 := sq_pos_of_pos hu_pos_r
    rw [div_pow, lt_div_iff₀ hu2_pos]
    nlinarith
  have hX_gt1 : 1 < X := by
    by_contra hle
    have hX_le1 : X ≤ 1 := by linarith
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hX2_le1 : X ^ 2 ≤ 1 := by nlinarith
    linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hL_lt_2logX : L < 2 * Real.log X := by
    have hlt := Real.log_lt_log hN_pos hN_lt_X2
    rw [Real.log_pow] at hlt
    norm_num at hlt
    dsimp [L]
    linarith
  -- Define y10 = exp(log X / 10), y5 = exp(log X / 5), M = floor y10, z = floor y5
  set y10 : ℝ := Real.exp (Real.log X / 10)
  set y5 : ℝ := Real.exp (Real.log X / 5)
  have hy10_sq : y10 ^ 2 = y5 := by
    dsimp [y10, y5]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hy5_pow5 : y5 ^ 5 = X := by
    dsimp [y5]
    rw [← Real.exp_nat_mul]
    have h5 : ((5 : ℕ) : ℝ) * (Real.log X / 5) = Real.log X := by norm_num; ring
    rw [h5, Real.exp_log hX_pos]
  set M : ℕ := Nat.floor y10
  set z : ℕ := Nat.floor y5
  have hy10_ge1 : 1 ≤ y10 := Real.one_le_exp (by positivity)
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hy10_ge1)
  have hMz : M * M ≤ z := by
    apply Nat.le_floor
    have hM_le : (M : ℝ) ≤ y10 := Nat.floor_le (by positivity)
    have hM_sq : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
    rw [hM_sq, ← hy10_sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
  have hz1 : 1 ≤ z := le_trans (Nat.mul_pos hM1 hM1) hMz
  -- Prove z < u via z^5 ≤ X < u^2 ≤ u^5
  have hzu : z < u := by
    have hz_le_y5 : (z : ℝ) ≤ y5 := Nat.floor_le (le_of_lt (Real.exp_pos _))
    have hz5_le_X : (z : ℝ) ^ 5 ≤ X := by
      rw [← hy5_pow5]
      exact pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_y5 5
    have h_2m_lt_u3 : N_r < (u : ℝ) ^ 3 := by
      have h_nat : 2 * m < u ^ 3 :=
        lt_of_lt_of_le hcube (Nat.pow_le_pow_left (by omega : H + 1 ≤ u) 3)
      dsimp [N_r]; exact_mod_cast h_nat
    have hX_lt_u2 : X < (u : ℝ) ^ 2 := by
      dsimp [X]
      rw [div_lt_iff₀ hu_pos_r]
      have hu3_eq : (u : ℝ) ^ 2 * (u : ℝ) = (u : ℝ) ^ 3 := by ring
      rwa [hu3_eq]
    have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (le_trans (by norm_num) hu.two_le)
    have hu2_le_u5 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := by
      have : (u : ℝ) ^ 5 = (u : ℝ) ^ 2 * (u : ℝ) ^ 3 := by ring
      have hu3_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ 3 := one_le_pow₀ hu1_r
      nlinarith [sq_nonneg (u : ℝ)]
    have hz5_lt_u5 : (z : ℝ) ^ 5 < (u : ℝ) ^ 5 := lt_of_le_of_lt hz5_le_X (lt_of_lt_of_le hX_lt_u2 hu2_le_u5)
    by_contra h_not_lt
    have hu_le_z : (u : ℝ) ≤ (z : ℝ) := by exact_mod_cast (Nat.le_of_not_lt h_not_lt)
    have hu5_le_z5 : (u : ℝ) ^ 5 ≤ (z : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hu_le_z 5
    linarith
  -- Apply Ch7C and Ch7D
  have h_sel := F_u_le_one_add_X_div_J_add_z4 m u z hu hz1 hzu
  have h_J_low := (J_selberg_lower_bound_of_radical_harmonic m M z (by omega) hM1 hMz).2
  -- Show L / 20 < log(M + 1), hence L^2 / 400 < log(M + 1)^2
  have h_L20_lt : L / 20 < Real.log ((M + 1 : ℕ) : ℝ) := by
    have hy10_lt : y10 < ((M + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one y10
    have hlog_y10 : Real.log y10 < Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (Real.exp_pos _) hy10_lt
    dsimp [y10] at hlog_y10
    rw [Real.log_exp] at hlog_y10
    linarith
  have h_L2_400 : L ^ 2 / 400 ≤ (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (L / 20) ^ 2 ≤ (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_of_lt h_L20_lt) 2
    linarith
  set T_rat : ℝ := N_r / (Nat.totient (2 * m) : ℝ)
  have htot_pos : (0 : ℝ) < (Nat.totient (2 * m) : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 2 * m))
  have hT_ge1 : 1 ≤ T_rat := by
    dsimp [T_rat, N_r]
    rw [one_le_div htot_pos]
    have hle := Nat.totient_le (2 * m)
    exact_mod_cast hle
  have hJ_ge_400 : ((Nat.totient (2 * m) : ℝ) / N_r) * (L ^ 2 / 400) ≤ J_selberg m z := by
    have h_nn : 0 ≤ (Nat.totient (2 * m) : ℝ) / N_r := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left h_L2_400 h_nn) h_J_low
  have h_X_div_J : X / J_selberg m z ≤ 400 * T_rat * (X / L ^ 2) := by
    have hJ_pos : 0 < J_selberg m z := lt_of_lt_of_le zero_lt_one (J_selberg_ge_one hz1)
    have h_low_pos : 0 < ((Nat.totient (2 * m) : ℝ) / N_r) * (L ^ 2 / 400) := by positivity
    have h1 : X / J_selberg m z ≤ X / (((Nat.totient (2 * m) : ℝ) / N_r) * (L ^ 2 / 400)) :=
      div_le_div_of_nonneg_left (le_of_lt hX_pos) h_low_pos hJ_ge_400
    have h_eq :
        X / (((Nat.totient (2 * m) : ℝ) / N_r) * (L ^ 2 / 400)) =
          400 * T_rat * (X / L ^ 2) := by
      dsimp [T_rat]
      have hN_ne : N_r ≠ 0 := ne_of_gt hN_pos
      have hL_ne : L ≠ 0 := ne_of_gt hL_pos
      have htot_ne : (Nat.totient (2 * m) : ℝ) ≠ 0 := ne_of_gt htot_pos
      field_simp
    rwa [h_eq] at h1
  -- Absorb 1 + z^4 ≤ 2 * y5^4 ≤ 2 * X * exp(-L / 10) ≤ 112 * T_rat * (X / L^2)
  have h_rem_112 : 1 + (z : ℝ) ^ 4 ≤ 112 * T_rat * (X / L ^ 2) := by
    have hz1_r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hz4_ge1 : (1 : ℝ) ≤ (z : ℝ) ^ 4 := one_le_pow₀ hz1_r
    have hz_le_y5 : (z : ℝ) ≤ y5 := Nat.floor_le (le_of_lt (Real.exp_pos _))
    have hz4_le_y54 : (z : ℝ) ^ 4 ≤ y5 ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_y5 4
    have hy54_eq : y5 ^ 4 = X * Real.exp (- (Real.log X / 5)) := by
      have h_mul : y5 ^ 4 * y5 = X := by
        calc y5 ^ 4 * y5 = y5 ^ 5 := by ring
          _ = X := hy5_pow5
      dsimp [y5] at h_mul ⊢
      have hexp_inv : Real.exp (Real.log X / 5) * Real.exp (- (Real.log X / 5)) = 1 := by
        rw [← Real.exp_add]; simp
      calc (Real.exp (Real.log X / 5)) ^ 4
          = ((Real.exp (Real.log X / 5)) ^ 4 * Real.exp (Real.log X / 5)) *
              Real.exp (- (Real.log X / 5)) := by rw [mul_assoc, hexp_inv, mul_one]
        _ = X * Real.exp (- (Real.log X / 5)) := by rw [h_mul]
    have hexp_le : Real.exp (- (Real.log X / 5)) ≤ Real.exp (- (L / 10)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_step1 : 1 + (z : ℝ) ^ 4 ≤ 2 * X * Real.exp (- (L / 10)) := by
      have h_a : 1 + (z : ℝ) ^ 4 ≤ 2 * y5 ^ 4 := by linarith
      rw [hy54_eq] at h_a
      have h_b : 2 * (X * Real.exp (- (Real.log X / 5))) ≤ 2 * X * Real.exp (- (L / 10)) := by
        have : X * Real.exp (- (Real.log X / 5)) ≤ X * Real.exp (- (L / 10)) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hX_pos)
        linarith
      linarith
    have h_112 := le_of_lt (two_L_sq_exp_neg_tenth_lt_112 hL_pos)
    have h_step2 : 2 * X * Real.exp (- (L / 10)) ≤ 112 * (X / L ^ 2) := by
      have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      have h_eq : 112 * (X / L ^ 2) = (X / L ^ 2) * 112 := by ring
      have h_lhs : 2 * X * Real.exp (- (L / 10)) = (X / L ^ 2) * (2 * L ^ 2 * Real.exp (- (L / 10))) := by
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      rw [h_lhs, h_eq]
      exact mul_le_mul_of_nonneg_left h_112 (by positivity)
    have h_step3 : 112 * (X / L ^ 2) ≤ 112 * T_rat * (X / L ^ 2) := by
      have h_nn : 0 ≤ X / L ^ 2 := by positivity
      nlinarith
    exact le_trans h_step1 (le_trans h_step2 h_step3)
  have h_sum_512 :
      1 + X / J_selberg m z + (z : ℝ) ^ 4 ≤ 512 * T_rat * (X / L ^ 2) := by
    linarith
  have h_target_eq :
      512 * T_rat * (X / L ^ 2) =
        512 * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * (2 * m : ℝ) /
          ((u : ℝ) * (Real.log (2 * m : ℝ)) ^ 2) := by
    dsimp [T_rat, X, N_r, L]
    ring
  rw [← h_target_eq]
  exact le_trans h_sel h_sum_512

/-! ## Section 7E.2: Concrete Singular Series Domination and Unconditional `F_edge` Closure -/

/-- Concrete Hardy–Littlewood singular series parameterized by twin-prime constant `C2` (`1/2 ≤ C2`):
`S(2m) = 2 * C2 * ∏_{p ∈ (2m).primeFactors.erase 2} (p - 1) / (p - 2)`. -/
noncomputable def singularSeries (C2 : ℝ) (m : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ (2 * m).primeFactors.erase 2, (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- **Theorem 7E.2:** For `1 ≤ m` and `1 / 2 ≤ C2`, `(2m : ℝ) / φ(2m) ≤ 2 * singularSeries C2 m`. -/
theorem totient_ratio_le_two_mul_singularSeries
    {C2 : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hC2 : (1 : ℝ) / 2 ≤ C2) :
    (2 * m : ℝ) / (Nat.totient (2 * m) : ℝ) ≤ 2 * singularSeries C2 m := by
  have h_tot := totient_ratio_eq_prod_primeFactors (2 * m) (by omega)
  have h2m_cast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
  rw [h2m_cast] at h_tot
  rw [h_tot]
  have h2_mem : 2 ∈ (2 * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 m, by omega⟩
  rw [← Finset.insert_erase h2_mem, Finset.prod_insert (Finset.notMem_erase 2 _)]
  have h2_fac : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2_fac]
  unfold singularSeries
  -- Compare ∏_{p ∈ erase 2} p / (p - 1) ≤ ∏_{p ∈ erase 2} (p - 1) / (p - 2) by induction on Finset
  have h_odd_prod :
      ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ≠ 2) →
        0 ≤ (∏ p ∈ U, ((p : ℝ) / ((p : ℝ) - 1))) ∧
        (∏ p ∈ U, ((p : ℝ) / ((p : ℝ) - 1))) ≤
          (∏ p ∈ U, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert q V hq_not ih =>
      intro hUV
      rcases hUV q (Finset.mem_insert_self q V) with ⟨hq_p, hq_ne2⟩
      rcases ih (fun p hp => hUV p (Finset.mem_insert_of_mem hp)) with ⟨hV_nn, hV_le⟩
      rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have : 3 ≤ q := by have := hq_p.two_le; omega
        exact_mod_cast this
      have hsub1 : 0 < (q : ℝ) - 1 := by linarith
      have hsub2 : 0 < (q : ℝ) - 2 := by linarith
      have hq_le : (q : ℝ) / ((q : ℝ) - 1) ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
        rw [div_le_div_iff₀ hsub1 hsub2]
        nlinarith
      have hq_nn : 0 ≤ (q : ℝ) / ((q : ℝ) - 1) := div_nonneg (by linarith) (le_of_lt hsub1)
      have hq2_nn : 0 ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) := le_trans hq_nn hq_le
      exact ⟨mul_nonneg hq_nn hV_nn, mul_le_mul hq_le hV_le hV_nn hq2_nn⟩
  have h_erase_odd : ∀ p ∈ (2 * m).primeFactors.erase 2, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hne2, hmem⟩
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne2⟩
  rcases h_odd_prod ((2 * m).primeFactors.erase 2) h_erase_odd with ⟨h_nn1, h_le_odd⟩
  have h_nn2 : 0 ≤ ∏ p ∈ (2 * m).primeFactors.erase 2, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    le_trans h_nn1 h_le_odd
  nlinarith

/-- **Theorem 7E.3 (Unconditional `F_edge = o(HL)` Bound — Zero Analytic Hypotheses):**
For `51 ≤ m` (`2m ≥ 102`), `2 * m < (H + 1) ^ 3`, `1 ≤ B`, and
`U0 = ⌊√(2m) / (log(2m))^B⌋`:
1. `(F_edge m H U0 : ℝ) ≤ 2 + 6144 * B * (2m / φ(2m)) * (2m * log(log(2m))) / (log(2m))³`;
2. For any `C2 ≥ 1 / 2`,
   `(F_edge m H U0 : ℝ) ≤ 2 + 12288 * B * singularSeries C2 m * (2m * log(log(2m))) / (log(2m))³`. -/
theorem unconditional_F_edge_upper_bound
    (m H : ℕ) (B C2 : ℝ)
    (hm : 51 ≤ m) (hcube : 2 * m < (H + 1) ^ 3)
    (hB : 1 ≤ B) (hC2 : (1 : ℝ) / 2 ≤ C2) :
    let U0 : ℕ := Nat.floor (Real.sqrt (2 * m : ℝ) / (Real.log (2 * m : ℝ)) ^ B)
    (F_edge m H U0 : ℝ) ≤
      2 + 6144 * B * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) *
        (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 ∧
    (F_edge m H U0 : ℝ) ≤
      2 + 12288 * B * singularSeries C2 m *
        (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
  dsimp only
  set U0 : ℕ := Nat.floor (Real.sqrt (2 * m : ℝ) / (Real.log (2 * m : ℝ)) ^ B)
  set T_rat : ℝ := (2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)
  have hT_nn : 0 ≤ T_rat := by
    dsimp [T_rat]; positivity
  have h_sel_all :
      ∀ u ∈ (edgePrimes m H U0).filter (fun u => ¬ (u ∣ 2 * m)),
        (F_u m u : ℝ) ≤ 512 * T_rat * (2 * m : ℝ) / ((u : ℝ) * (Real.log (2 * m : ℝ)) ^ 2) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_edge, _⟩
    unfold edgePrimes at hu_edge
    rcases Finset.mem_filter.mp hu_edge with ⟨hu_icc, hu_p⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hu_lo, hu_sqrt⟩
    have hu_gt : H < u := lt_of_le_of_lt (le_max_left H U0) (Nat.lt_of_succ_le hu_lo)
    have hu_sq : u * u ≤ 2 * m - 2 := Nat.le_sqrt.mp hu_sqrt
    exact unconditional_F_u_upper_bound m H u hm hcube hu_p hu_gt hu_sq
  have h_mert := (edge_prime_reciprocal_sum_le_twelve_B m H B hm hcube hB).2
  have h_raw :=
    F_edge_negligibility_of_selberg_and_mertens m H U0 512 (12 * B) T_rat
      (by omega) hcube (by norm_num) hT_nn h_sel_all h_mert
  have h_alg1 :
      2 + 512 * (12 * B) * T_rat * (2 * m : ℝ) *
          Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 =
        2 + 6144 * B * T_rat * (2 * m : ℝ) *
          Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
    ring
  rw [h_alg1] at h_raw
  refine ⟨h_raw, ?_⟩
  have hT_le_2S : T_rat ≤ 2 * singularSeries C2 m :=
    totient_ratio_le_two_mul_singularSeries (by omega) hC2
  -- Show log(log(2m)) > 0 for m ≥ 51
  have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_lt27 : Real.exp 3 < 27 := by
    have h3 : Real.exp ((3 : ℕ) * (1 : ℝ)) = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
    have h3_arg : ((3 : ℕ) * (1 : ℝ)) = 3 := by norm_num
    rw [h3_arg] at h3
    rw [h3]
    calc (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ he1_lt3 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      _ = 27 := by norm_num
  have hL_gt3 : 3 < Real.log (2 * m : ℝ) := by
    have hN : (102 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : 102 ≤ 2 * m)
    have hlt : Real.exp 3 < (2 * m : ℝ) := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos 3) hlt
    rwa [Real.log_exp] at hlog
  have hlnL_pos : 0 < Real.log (Real.log (2 * m : ℝ)) :=
    Real.log_pos (by linarith)
  have hL3_pos : 0 < (Real.log (2 * m : ℝ)) ^ 3 := pow_pos (by linarith) 3
  have h_mult_nn :
      0 ≤ 6144 * B * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
    positivity
  have h_step_S :
      6144 * B * T_rat * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 ≤
        12288 * B * singularSeries C2 m * (2 * m : ℝ) *
          Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
    have h1 :
        T_rat * (6144 * B * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) ≤
          (2 * singularSeries C2 m) *
            (6144 * B * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_right hT_le_2S h_mult_nn
    have h_l :
        T_rat * (6144 * B * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) =
          6144 * B * T_rat * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
      ring
    have h_r :
        (2 * singularSeries C2 m) *
            (6144 * B * (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) =
          12288 * B * singularSeries C2 m * (2 * m : ℝ) *
            Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3 := by
      ring
    rw [h_l, h_r] at h1
    exact h1
  linarith

/-! ## Section 7E.3: Liouville Parity Localization, Balloon Deflation Step, and `N₁₁ = S₁ - S₂ + N₂₂` -/

/-- Effective Liouville parity sign `(-1)^Ω(n)` on `H`-rough numbers below `(H + 1)³`
(`-1` on primes, `+1` on semiprimes). -/
def liouvilleOnRough (n : ℕ) : ℤ :=
  if n.Prime then -1 else 1

/-- Two-sided `H`-rough shift lattice `{a ∈ [2, 2m - 2] : H < a.minFac ∧ H < (2m - a).minFac}`. -/
def twoSidedRough (m H : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2 * m - 2)).filter fun a =>
    H < a.minFac ∧ H < (2 * m - a).minFac

/-- Four two-sided `H`-rough sector counters (`N11`, `N12`, `N21`, `N22`). -/
def N11 (m H : ℕ) : ℕ :=
  ((twoSidedRough m H).filter (fun a => a.Prime ∧ (2 * m - a).Prime)).card

def N12 (m H : ℕ) : ℕ :=
  ((twoSidedRough m H).filter (fun a => a.Prime ∧ ¬ (2 * m - a).Prime)).card

def N21 (m H : ℕ) : ℕ :=
  ((twoSidedRough m H).filter (fun a => ¬ a.Prime ∧ (2 * m - a).Prime)).card

def N22 (m H : ℕ) : ℕ :=
  ((twoSidedRough m H).filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime)).card

/-- **Theorem 7E.4 (Liouville Parity Localization, Balloon Recursion, and `N₁₁ = S₁ - S₂ + N₂₂`):**
1. Exact Liouville parity identity on `roughPrimeShifts m H` (`2 ≤ m`, `2m < (H + 1)³`):
   `2 * (W_prime m H : ℤ) = (G m H : ℤ) - ∑ q ∈ roughPrimeShifts m H, liouvilleOnRough (2 * m - q)`.
2. Exact Balloon deflation recursion for any remaining even set `B` and single-prime strike `Strike_q`:
   `((B \ Strike_q).card : ℤ) = (B.card : ℤ) - ((B ∩ Strike_q).card : ℤ)`.
3. Exact two-sided rough lattice symmetry `N12 m H = N21 m H`, identity
   `(N11 m H : ℤ) = (2 * (N11 m H + N12 m H) : ℤ) - ((twoSidedRough m H).card : ℤ) + (N22 m H : ℤ)`,
   and semiprime-ally closure `(twoSidedRough m H).card - 2 * (N11 m H + N12 m H) < N22 m H` (in `ℤ`)
   `⟹ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m`. -/
theorem liouville_balloon_and_two_sided_n22_synthesis
    (m H : ℕ) (B Strike_q : Finset ℕ)
    (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    (2 * (W_prime m H : ℤ) =
      (G m H : ℤ) - ∑ q ∈ roughPrimeShifts m H, liouvilleOnRough (2 * m - q)) ∧
    (((B \ Strike_q).card : ℤ) = (B.card : ℤ) - ((B ∩ Strike_q).card : ℤ)) ∧
    N12 m H = N21 m H ∧
    ((N11 m H : ℤ) =
      (2 * (N11 m H + N12 m H) : ℤ) - ((twoSidedRough m H).card : ℤ) + (N22 m H : ℤ)) ∧
    ((((twoSidedRough m H).card : ℤ) - (2 * (N11 m H + N12 m H) : ℤ) < (N22 m H : ℤ)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) := by
  have _ := hcube
  -- 1. Liouville identity
  have h_liouv :
      2 * (W_prime m H : ℤ) =
        (G m H : ℤ) - ∑ q ∈ roughPrimeShifts m H, liouvilleOnRough (2 * m - q) := by
    unfold G W_prime primeRoughShifts liouvilleOnRough
    set R := roughPrimeShifts m H
    have h_part_R :
        R.card = (R.filter (fun q => (2 * m - q).Prime)).card +
          (R.filter (fun q => ¬ (2 * m - q).Prime)).card :=
      (Finset.card_filter_add_card_filter_not (s := R) (p := fun q => (2 * m - q).Prime)).symm
    have h_sum_R :
        ∑ q ∈ R, (if (2 * m - q).Prime then (-1 : ℤ) else 1) =
          - ((R.filter (fun q => (2 * m - q).Prime)).card : ℤ) +
            ((R.filter (fun q => ¬ (2 * m - q).Prime)).card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun q => (2 * m - q).Prime)]
      have h1 :
          ∑ q ∈ R.filter (fun q => (2 * m - q).Prime),
            (if (2 * m - q).Prime then (-1 : ℤ) else 1) =
          - ((R.filter (fun q => (2 * m - q).Prime)).card : ℤ) := by
        calc ∑ q ∈ R.filter (fun q => (2 * m - q).Prime),
              (if (2 * m - q).Prime then (-1 : ℤ) else 1)
            = ∑ _q ∈ R.filter (fun q => (2 * m - q).Prime), (-1 : ℤ) := by
                apply Finset.sum_congr rfl
                intro q hq; simp [(Finset.mem_filter.mp hq).2]
          _ = - ((R.filter (fun q => (2 * m - q).Prime)).card : ℤ) := by simp
      have h2 :
          ∑ q ∈ R.filter (fun q => ¬ (2 * m - q).Prime),
            (if (2 * m - q).Prime then (-1 : ℤ) else 1) =
          ((R.filter (fun q => ¬ (2 * m - q).Prime)).card : ℤ) := by
        calc ∑ q ∈ R.filter (fun q => ¬ (2 * m - q).Prime),
              (if (2 * m - q).Prime then (-1 : ℤ) else 1)
            = ∑ _q ∈ R.filter (fun q => ¬ (2 * m - q).Prime), (1 : ℤ) := by
                apply Finset.sum_congr rfl
                intro q hq; simp [(Finset.mem_filter.mp hq).2]
          _ = ((R.filter (fun q => ¬ (2 * m - q).Prime)).card : ℤ) := by simp
      rw [h1, h2]
    have h_part_z :
        (R.card : ℤ) = ((R.filter (fun q => (2 * m - q).Prime)).card : ℤ) +
          ((R.filter (fun q => ¬ (2 * m - q).Prime)).card : ℤ) := by
      exact_mod_cast h_part_R
    linarith
  -- 2. Balloon deflation recursion
  have h_balloon : ((B \ Strike_q).card : ℤ) = (B.card : ℤ) - ((B ∩ Strike_q).card : ℤ) := by
    have hc : (B \ Strike_q).card + (B ∩ Strike_q).card = B.card :=
      Finset.card_sdiff_add_card_inter B Strike_q
    have hcz : ((B \ Strike_q).card : ℤ) + ((B ∩ Strike_q).card : ℤ) = (B.card : ℤ) := by
      exact_mod_cast hc
    linarith
  -- 3. Symmetry N12 = N21 via involution a ↦ 2m - a
  have h_symm : N12 m H = N21 m H := by
    unfold N12 N21
    set A12 := (twoSidedRough m H).filter (fun a => a.Prime ∧ ¬ (2 * m - a).Prime)
    set A21 := (twoSidedRough m H).filter (fun a => ¬ a.Prime ∧ (2 * m - a).Prime)
    have h_le1 : A12.card ≤ A21.card := by
      apply Finset.card_le_card_of_injOn (fun a => 2 * m - a)
      · intro a ha
        dsimp only
        rcases Finset.mem_filter.mp ha with ⟨ha_ts, _hap, hnb⟩
        unfold twoSidedRough at ha_ts
        rcases Finset.mem_filter.mp ha_ts with ⟨ha_icc, hmin_a, hmin_b⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha_lo, ha_hi⟩
        have h_inv : 2 * m - (2 * m - a) = a := by omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            hmin_b, by rwa [h_inv]⟩, hnb, by rwa [h_inv]⟩
      · intro a1 ha1 a2 ha2 heq
        dsimp only at heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).2
        omega
    have h_le2 : A21.card ≤ A12.card := by
      apply Finset.card_le_card_of_injOn (fun a => 2 * m - a)
      · intro a ha
        dsimp only
        rcases Finset.mem_filter.mp ha with ⟨ha_ts, _hna, hbp⟩
        unfold twoSidedRough at ha_ts
        rcases Finset.mem_filter.mp ha_ts with ⟨ha_icc, hmin_a, hmin_b⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha_lo, ha_hi⟩
        have h_inv : 2 * m - (2 * m - a) = a := by omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            hmin_b, by rwa [h_inv]⟩, hbp, by rwa [h_inv]⟩
      · intro a1 ha1 a2 ha2 heq
        dsimp only at heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).2
        omega
    exact le_antisymm h_le1 h_le2
  -- 4. Four-sector partition S2 = N11 + N12 + N21 + N22
  have h_four :
      (twoSidedRough m H).card = N11 m H + N12 m H + N21 m H + N22 m H := by
    have hp1 :
        (twoSidedRough m H).card =
          ((twoSidedRough m H).filter (fun a => a.Prime)).card +
          ((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card :=
      (Finset.card_filter_add_card_filter_not
        (s := twoSidedRough m H) (p := fun a => a.Prime)).symm
    have hp2 :
        ((twoSidedRough m H).filter (fun a => a.Prime)).card =
          (((twoSidedRough m H).filter (fun a => a.Prime)).filter (fun a => (2 * m - a).Prime)).card +
          (((twoSidedRough m H).filter (fun a => a.Prime)).filter (fun a => ¬ (2 * m - a).Prime)).card :=
      (Finset.card_filter_add_card_filter_not
        (s := (twoSidedRough m H).filter (fun a => a.Prime))
        (p := fun a => (2 * m - a).Prime)).symm
    have hp3 :
        ((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card =
          (((twoSidedRough m H).filter (fun a => ¬ a.Prime)).filter (fun a => (2 * m - a).Prime)).card +
          (((twoSidedRough m H).filter (fun a => ¬ a.Prime)).filter (fun a => ¬ (2 * m - a).Prime)).card :=
      (Finset.card_filter_add_card_filter_not
        (s := (twoSidedRough m H).filter (fun a => ¬ a.Prime))
        (p := fun a => (2 * m - a).Prime)).symm
    unfold N11 N12 N21 N22
    rw [Finset.filter_filter, Finset.filter_filter] at hp2 hp3
    rw [hp1, hp2, hp3]
    omega
  have h_id_n11 :
      (N11 m H : ℤ) =
        (2 * (N11 m H + N12 m H) : ℤ) - ((twoSidedRough m H).card : ℤ) + (N22 m H : ℤ) := by
    have h4z : ((twoSidedRough m H).card : ℤ) =
        (N11 m H : ℤ) + (N12 m H : ℤ) + (N21 m H : ℤ) + (N22 m H : ℤ) := by
      exact_mod_cast h_four
    have hsz : (N12 m H : ℤ) = (N21 m H : ℤ) := by exact_mod_cast h_symm
    linarith
  refine ⟨h_liouv, h_balloon, h_symm, h_id_n11, ?_⟩
  intro h_ally
  have hN11_pos_z : (0 : ℤ) < (N11 m H : ℤ) := by linarith
  have hN11_pos : 0 < N11 m H := by exact_mod_cast hN11_pos_z
  unfold N11 at hN11_pos
  rcases Finset.card_pos.mp hN11_pos with ⟨a, ha⟩
  rcases Finset.mem_filter.mp ha with ⟨ha_ts, hap, hbp⟩
  have ha_hi : a ≤ 2 * m - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_ts).1).2
  exact ⟨a, 2 * m - a, hap, hbp, by omega⟩

end GoldbachAcademic.Ch7EUnconditionalEdgeClosure

namespace GoldbachKurtosisReductions

open GoldbachAcademic.Ch6ConcreteBilinearClosure
open GoldbachAcademic.Ch7EdgeSemiprimeNegligibility
open GoldbachAcademic.Ch7EUnconditionalEdgeClosure

/-- **Theorem 1.11:** Proof matching `Challenge.lean` (Unconditional Chapter 7E closure of `F_u` and
`F_edge` with zero analytic hypotheses — `C_mert = 12 * B`, `C_sel = 1024` — plus exact Liouville
parity localization and two-sided `N₁₁ = S₁ - S₂ + N₂₂` semiprime-ally closure). -/
theorem unconditional_edge_negligibility_and_liouville_n22_synthesis
    (m H u : ℕ) (B C2 : ℝ)
    (hm : 51 ≤ m) (hcube : 2 * m < (H + 1) ^ 3)
    (hB : 1 ≤ B) (hC2 : (1 : ℝ) / 2 ≤ C2) :
    let U0 : ℕ := Nat.floor (Real.sqrt (2 * m : ℝ) / (Real.log (2 * m : ℝ)) ^ B)
    let roughPrimeShifts : Finset ℕ :=
      (Finset.Icc 2 (2 * m - 2)).filter (fun q => q.Prime ∧ H < (2 * m - q).minFac)
    let W_prime : ℕ := (roughPrimeShifts.filter (fun q => (2 * m - q).Prime)).card
    let roughSemiprimePairs : Finset (ℕ × ℕ) :=
      ((Finset.Icc (H + 1) (2 * m)) ×ˢ (Finset.Icc (H + 1) (2 * m))).filter (fun uv =>
        uv.1.Prime ∧ uv.2.Prime ∧ uv.1 ≤ uv.2 ∧
        uv.1 * uv.2 ≤ 2 * m - 2 ∧ (2 * m - uv.1 * uv.2).Prime)
    let F_edge : ℕ := (roughSemiprimePairs.filter (fun uv => ¬ (uv.1 ≤ U0))).card
    let F_u : ℕ :=
      ((Finset.Icc u ((2 * m - 2) / u)).filter (fun v =>
        v.Prime ∧ (2 * m - u * v).Prime)).card
    let S_HL : ℝ :=
      2 * C2 * ∏ p ∈ (2 * m).primeFactors.erase 2, (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let twoSidedRough : Finset ℕ :=
      (Finset.Icc 2 (2 * m - 2)).filter (fun a => H < a.minFac ∧ H < (2 * m - a).minFac)
    let N11 : ℕ := (twoSidedRough.filter (fun a => a.Prime ∧ (2 * m - a).Prime)).card
    let N12 : ℕ := (twoSidedRough.filter (fun a => a.Prime ∧ ¬ (2 * m - a).Prime)).card
    let N22 : ℕ := (twoSidedRough.filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime)).card
    (u.Prime → H < u → u * u ≤ 2 * m - 2 →
      (F_u : ℝ) ≤
        512 * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * (2 * m : ℝ) /
          ((u : ℝ) * (Real.log (2 * m : ℝ)) ^ 2)) ∧
    ((F_edge : ℝ) ≤
      2 + 6144 * B * ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) *
        (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) ∧
    ((F_edge : ℝ) ≤
      2 + 12288 * B * S_HL *
        (2 * m : ℝ) * Real.log (Real.log (2 * m : ℝ)) / (Real.log (2 * m : ℝ)) ^ 3) ∧
    (2 * (W_prime : ℤ) =
      (roughPrimeShifts.card : ℤ) -
        ∑ q ∈ roughPrimeShifts, (if (2 * m - q).Prime then (-1 : ℤ) else 1)) ∧
    ((N11 : ℤ) = (2 * (N11 + N12) : ℤ) - (twoSidedRough.card : ℤ) + (N22 : ℤ)) ∧
    (((twoSidedRough.card : ℤ) - (2 * (N11 + N12) : ℤ) < (N22 : ℤ)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) := by
  dsimp only
  rcases unconditional_F_edge_upper_bound m H B C2 hm hcube hB hC2 with ⟨he1, he2⟩
  rcases liouville_balloon_and_two_sided_n22_synthesis m H ∅ ∅ (by omega) hcube with
    ⟨h_liouv, _, _, h_n11, h_ally⟩
  exact ⟨fun hu hgt hsq => unconditional_F_u_upper_bound m H u hm hcube hu hgt hsq,
    he1, he2, h_liouv, h_n11, h_ally⟩

end GoldbachKurtosisReductions

end
