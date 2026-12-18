module

public import Mathlib
public import GoldbachKurtosisReductions.Ch7_EdgeSemiprimeNegligibility

@[expose] public section

/-!
# Chapter 7A: Elementary Binomial Prime-Reciprocal Bound (`C_mert = 12 * B`)

Discharges `h_mertens` of `Ch7_EdgeSemiprimeNegligibility` unconditionally without PNT or
zeta-zero-free regions:
1. Every prime `p ∈ (a, 2a]` divides `(2a).choose a`, hence `∏_{a < p ≤ 2a} p ∣ (2a).choose a ≤ 2^(2a)`.
2. Consequently `(a + 1)^(#{a < p ≤ 2a}) ≤ 2^(2a)`, yielding
   `∑_{a < p ≤ 2a} 1/p ≤ 2 log 2 / log(a + 1)`.
3. For `a ≥ A = max(H, ⌊√(2m) / (log 2m)^B⌋)` with `2m < (H + 1)³` (`51 ≤ m`, `1 ≤ B`),
   `log(a + 1) > log(2m) / 3`, so each dyadic block `[2^j A + 1, 2^(j+1) A]` contributes at most
   `6 log 2 / log(2m)`.
4. Covering `(A, ⌊√(2m - 2)⌋]` by `K = ⌊B log(log 2m) / log 2⌋ + 2` dyadic blocks gives
   `∑_{A < p ≤ ⌊√(2m - 2)⌋, p prime} 1/p ≤ (12 * B) * log(log(2m)) / log(2m)`.
-/

namespace GoldbachAcademic.Ch7ADyadicPrimeReciprocal

open GoldbachAcademic.Ch7EdgeSemiprimeNegligibility

/-! ## Section 7A.1: Binomial Divisibility on `(a, 2a]` -/

/-- Every prime `p` with `a < p ≤ 2 * a` divides `(2 * a).choose a`. -/
theorem prime_dvd_two_mul_choose_self {a p : ℕ} (hp : p.Prime) (hlo : a < p) (hhi : p ≤ 2 * a) :
    p ∣ (2 * a).choose a := by
  have h_fact : (2 * a).choose a * a.factorial * a.factorial = (2 * a).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ 2 * a)
    have hsub : 2 * a - a = a := by omega
    rwa [hsub] at h1
  have hp_dvd_2a : p ∣ (2 * a).factorial := Nat.dvd_factorial hp.pos hhi
  rw [← h_fact] at hp_dvd_2a
  have h_not_a : ¬ (p ∣ a.factorial) := by
    intro hd
    have hle : p ≤ a := hp.dvd_factorial.mp hd
    omega
  rcases hp.dvd_mul.mp hp_dvd_2a with h_left | h_right
  · rcases hp.dvd_mul.mp h_left with h_ch | h_fa
    · exact h_ch
    · exact absurd h_fa h_not_a
  · exact absurd h_right h_not_a

/-- For any subset `S` of primes in `[a + 1, 2 * a]`, `∏ p ∈ S, p` divides `(2 * a).choose a`
and satisfies `(a + 1) ^ S.card ≤ ∏ p ∈ S, p`. -/
theorem prod_primes_subset_dvd_choose_and_pow_le
    (a : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ a < p ∧ p ≤ 2 * a) :
    (∏ p ∈ S, p) ∣ (2 * a).choose a ∧ (a + 1) ^ S.card ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert q T hq_not ih =>
    have hq_info := hS q (Finset.mem_insert_self q T)
    have hT_info : ∀ p ∈ T, p.Prime ∧ a < p ∧ p ≤ 2 * a :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rcases ih hT_info with ⟨hdvd_T, hpow_T⟩
    have hq_dvd : q ∣ (2 * a).choose a :=
      prime_dvd_two_mul_choose_self hq_info.1 hq_info.2.1 hq_info.2.2
    have h_cop : Nat.Coprime q (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_p : p.Prime := (hT_info p hp).1
      have hne : q ≠ p := fun heq => hq_not (heq ▸ hp)
      exact (Nat.coprime_primes hq_info.1 hp_p).mpr hne
    rw [Finset.prod_insert hq_not, Finset.card_insert_of_notMem hq_not, pow_succ']
    refine ⟨h_cop.mul_dvd_of_dvd_of_dvd hq_dvd hdvd_T, ?_⟩
    exact Nat.mul_le_mul (by omega : a + 1 ≤ q) hpow_T

/-- **Theorem 7A.1 (Dyadic Prime Reciprocal Block Bound):**
For every `a ≥ 1`, `∑_{a < p ≤ 2a, p prime} 1/p ≤ 2 log 2 / log(a + 1)`. -/
theorem dyadic_prime_reciprocal_sum_le (a : ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ (Finset.Icc (a + 1) (2 * a)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ) := by
  set P := (Finset.Icc (a + 1) (2 * a)).filter Nat.Prime
  have hP_info : ∀ p ∈ P, p.Prime ∧ a < p ∧ p ≤ 2 * a := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_p⟩
    rcases Finset.mem_Icc.mp hp_icc with ⟨h1, h2⟩
    exact ⟨hp_p, by omega, h2⟩
  rcases prod_primes_subset_dvd_choose_and_pow_le a P hP_info with ⟨hdvd, hpow⟩
  have h_ch_pos : 0 < (2 * a).choose a := Nat.choose_pos (by omega)
  have h_prod_le_ch : (∏ p ∈ P, p) ≤ (2 * a).choose a := Nat.le_of_dvd h_ch_pos hdvd
  have h_ch_le_pow : (2 * a).choose a ≤ 2 ^ (2 * a) := Nat.choose_le_two_pow (2 * a) a
  have h_nat_bound : (a + 1) ^ P.card ≤ 2 ^ (2 * a) :=
    le_trans hpow (le_trans h_prod_le_ch h_ch_le_pow)
  have ha1_gt1 : (1 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a + 1)
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by linarith
  have hlog_a1_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) := Real.log_pos ha1_gt1
  have h_real_pow : (((a + 1 : ℕ) : ℝ) ^ P.card) ≤ (2 : ℝ) ^ (2 * a) := by
    exact_mod_cast h_nat_bound
  have h_pow_pos : (0 : ℝ) < (((a + 1 : ℕ) : ℝ) ^ P.card) := pow_pos ha1_pos P.card
  have h_log_le :
      Real.log (((a + 1 : ℕ) : ℝ) ^ P.card) ≤ Real.log ((2 : ℝ) ^ (2 * a)) :=
    Real.log_le_log h_pow_pos h_real_pow
  rw [Real.log_pow, Real.log_pow] at h_log_le
  have h_card_bound :
      (P.card : ℝ) ≤ ((2 * a : ℕ) : ℝ) * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hlog_a1_pos).mpr h_log_le
  have h_sum_le_card :
      ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (P.card : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ P, ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_ge : ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le ha1_pos hp_ge
      _ = (P.card : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by simp
  have h_inv_pos : (0 : ℝ) ≤ (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by positivity
  have h_step :
      (P.card : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
        (((2 * a : ℕ) : ℝ) * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ)) *
          ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right h_card_bound h_inv_pos
  have h_ratio_le :
      (((2 * a : ℕ) : ℝ) * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ)) *
          ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
        2 * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ) := by
    have h_eq :
        (((2 * a : ℕ) : ℝ) * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ)) *
            ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) =
          (2 * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ)) *
            ((a : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [h_eq]
    have h_frac_le1 : (a : ℝ) / ((a + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one ha1_pos]
      push_cast; linarith
    have h_coeff_nonneg : 0 ≤ 2 * Real.log 2 / Real.log ((a + 1 : ℕ) : ℝ) := by
      have hln2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
      positivity
    nlinarith
  exact le_trans h_sum_le_card (le_trans h_step h_ratio_le)

/-! ## Section 7A.2: Dyadic Union Covering and Elementary `C_mert = 12 * B` Bound -/

/-- By induction on `K`, `[A + 1, 2^K * A]` is contained in the union of `K` dyadic blocks
`[2^j * A + 1, 2^(j + 1) * A]` (`j ∈ range K`). -/
theorem Icc_subset_biUnion_dyadic_blocks (A K : ℕ) :
    Finset.Icc (A + 1) (2 ^ K * A) ⊆
      (Finset.range K).biUnion (fun j => Finset.Icc (2 ^ j * A + 1) (2 ^ (j + 1) * A)) := by
  induction K with
  | zero =>
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    simp at h2
    omega
  | succ k ih =>
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨hlo, hhi⟩
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union]
    by_cases hmid : x ≤ 2 ^ k * A
    · exact Or.inr (ih (Finset.mem_Icc.mpr ⟨hlo, hmid⟩))
    · exact Or.inl (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)

/-- Sum of `1 / p` over primes in `K` dyadic blocks starting at `A` (`1 ≤ A`, `2m < (H + 1)³`,
`H ≤ A`, `51 ≤ m`) is bounded by `K * (6 * log 2 / log(2m))`. -/
theorem sum_dyadic_blocks_prime_reciprocals_le
    (m H A K : ℕ) (hm : 51 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) (hHA : H ≤ A) :
    ∑ p ∈ (Finset.Icc (A + 1) (2 ^ K * A)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (K : ℝ) * (6 * Real.log 2 / Real.log (2 * m : ℝ)) := by
  have hH_ge4 : 4 ≤ H := by
    by_contra hlt
    have hH3 : H ≤ 3 := by omega
    have hc : (H + 1) ^ 3 ≤ 64 := by
      have : H + 1 ≤ 4 := by omega
      calc (H + 1) ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left this 3
        _ = 64 := by norm_num
    omega
  have hA_ge1 : 1 ≤ A := by omega
  have h2m_gt1 : (1 : ℝ) < (2 * m : ℝ) := by
    have : (102 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : 102 ≤ 2 * m)
    linarith
  have hL_pos : 0 < Real.log (2 * m : ℝ) := Real.log_pos h2m_gt1
  induction K with
  | zero =>
    have hempty : (Finset.Icc (A + 1) (2 ^ 0 * A)).filter Nat.Prime = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩
      simp at h2
      omega
    rw [hempty]
    simp
  | succ k ih =>
    set S_next := (Finset.Icc (A + 1) (2 ^ (k + 1) * A)).filter Nat.Prime
    set S_prev := (Finset.Icc (A + 1) (2 ^ k * A)).filter Nat.Prime
    set B_k := (Finset.Icc (2 ^ k * A + 1) (2 ^ (k + 1) * A)).filter Nat.Prime
    have h_eq_union : S_next = S_prev ∪ B_k := by
      ext p
      simp only [S_next, S_prev, B_k, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hp_p⟩
        by_cases hmid : p ≤ 2 ^ k * A
        · exact Or.inl ⟨⟨hlo, hmid⟩, hp_p⟩
        · exact Or.inr ⟨⟨by omega, hhi⟩, hp_p⟩
      · rintro (⟨⟨hlo, hmid⟩, hp_p⟩ | ⟨⟨hmid, hhi⟩, hp_p⟩)
        · have h_le_next : 2 ^ k * A ≤ 2 ^ (k + 1) * A := by
            have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact Nat.mul_le_mul_right A this
          exact ⟨⟨hlo, le_trans hmid h_le_next⟩, hp_p⟩
        · have h_ge_A1 : A + 1 ≤ 2 ^ k * A + 1 := by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            nlinarith
          exact ⟨⟨le_trans h_ge_A1 hmid, hhi⟩, hp_p⟩
    have h_disj : Disjoint S_prev B_k := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have h_union_le :
        ∑ p ∈ S_next, (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ S_prev, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ B_k, (1 : ℝ) / (p : ℝ)) := by
      rw [h_eq_union, Finset.sum_union h_disj]
    set a_k := 2 ^ k * A
    have h_pow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have ha_k_geA : A ≤ a_k := by dsimp [a_k]; nlinarith
    have ha_k_ge1 : 1 ≤ a_k := le_trans hA_ge1 ha_k_geA
    have hBk_eq : B_k = (Finset.Icc (a_k + 1) (2 * a_k)).filter Nat.Prime := by
      dsimp [B_k, a_k]
      have h_mul : 2 ^ (k + 1) * A = 2 * (2 ^ k * A) := by ring
      rw [h_mul]
    have h_dyad := dyadic_prime_reciprocal_sum_le a_k ha_k_ge1
    rw [← hBk_eq] at h_dyad
    -- Show log(2m) < 3 * log(a_k + 1)
    have h_cube_real : (2 * m : ℝ) < (((a_k + 1 : ℕ) : ℝ) ^ 3) := by
      have h_nat : 2 * m < (a_k + 1) ^ 3 := by
        have h1 : H + 1 ≤ a_k + 1 := by omega
        exact lt_of_lt_of_le hcube (Nat.pow_le_pow_left h1 3)
      exact_mod_cast h_nat
    have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
    have hak1_gt1 : (1 : ℝ) < ((a_k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a_k + 1)
    have hlog_ak_pos : 0 < Real.log ((a_k + 1 : ℕ) : ℝ) := Real.log_pos hak1_gt1
    have h_log3 : Real.log (2 * m : ℝ) < 3 * Real.log ((a_k + 1 : ℕ) : ℝ) := by
      have hlt := Real.log_lt_log h2m_pos h_cube_real
      rw [Real.log_pow] at hlt
      have h_ak : ((a_k + 1 : ℕ) : ℝ) = (a_k : ℝ) + 1 := by push_cast; rfl
      rw [h_ak] at hlt ⊢
      norm_num at hlt
      linarith
    have h_block_6 :
        2 * Real.log 2 / Real.log ((a_k + 1 : ℕ) : ℝ) ≤
          6 * Real.log 2 / Real.log (2 * m : ℝ) := by
      rw [div_le_div_iff₀ hlog_ak_pos hL_pos]
      have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have hBk_bound : ∑ p ∈ B_k, (1 : ℝ) / (p : ℝ) ≤ 6 * Real.log 2 / Real.log (2 * m : ℝ) :=
      le_trans h_dyad h_block_6
    push_cast
    linarith

/-- **Theorem 7A.2 (Unconditional Elementary Prime Reciprocal Collar Bound `C_mert = 12 * B`):**
For `51 ≤ m` (`2m ≥ 102`), `2 * m < (H + 1) ^ 3`, `1 ≤ B`, and
`U0 = ⌊√(2m) / (log(2m))^B⌋`, the sum of `1 / u` over all primes in `edgePrimes m H U0`
(and over its `u ∤ 2m` subset) is unconditionally bounded by
`(12 * B) * log(log(2m)) / log(2m)`. -/
theorem edge_prime_reciprocal_sum_le_twelve_B
    (m H : ℕ) (B : ℝ)
    (hm : 51 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) (hB : 1 ≤ B) :
    let U0 : ℕ := Nat.floor (Real.sqrt (2 * m : ℝ) / (Real.log (2 * m : ℝ)) ^ B)
    (∑ u ∈ edgePrimes m H U0, (1 : ℝ) / (u : ℝ) ≤
      (12 * B) * Real.log (Real.log (2 * m : ℝ)) / Real.log (2 * m : ℝ)) ∧
    (∑ u ∈ (edgePrimes m H U0).filter (fun u => ¬ (u ∣ 2 * m)), (1 : ℝ) / (u : ℝ) ≤
      (12 * B) * Real.log (Real.log (2 * m : ℝ)) / Real.log (2 * m : ℝ)) := by
  dsimp only
  set N_r : ℝ := (2 * m : ℝ)
  set L : ℝ := Real.log N_r
  set U0 : ℕ := Nat.floor (Real.sqrt N_r / (L ^ B))
  set A : ℕ := max H U0
  have hN_ge102 : (102 : ℝ) ≤ N_r := by
    dsimp [N_r]; exact_mod_cast (by omega : 102 ≤ 2 * m)
  have hN_pos : 0 < N_r := by linarith
  -- Prove 4 < L = log(2m) via exp(1) < 3 ⟹ exp(4) < 81 < 102
  have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he4_lt81 : Real.exp 4 < 81 := by
    have h4 : Real.exp ((4 : ℕ) * (1 : ℝ)) = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
    have h4_arg : ((4 : ℕ) * (1 : ℝ)) = 4 := by norm_num
    rw [h4_arg] at h4
    rw [h4]
    calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he1_lt3 (le_of_lt he1_pos) (by norm_num)
      _ = 81 := by norm_num
  have h4_lt_L : 4 < L := by
    have hlt : Real.exp 4 < N_r := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos 4) hlt
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := by linarith
  have hLB_pos : 0 < L ^ B := Real.rpow_pos_of_pos hL_pos B
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Prove 2 * log 2 < log L (since exp(2 * log 2) = 4 < L)
  have h_2ln2_lt_lnL : 2 * Real.log 2 < Real.log L := by
    have hexp4 : Real.exp (2 * Real.log 2) = 4 := by
      have h_eq : (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 := by ring
      rw [h_eq, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hlt : Real.exp (2 * Real.log 2) < L := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog
  have hlnL_pos : 0 < Real.log L := lt_trans (by positivity) h_2ln2_lt_lnL
  -- Choose dyadic block count K = floor(B * log L / log 2) + 2
  set y : ℝ := B * Real.log L / Real.log 2
  have hy_nonneg : 0 ≤ y := by positivity
  set K : ℕ := Nat.floor y + 2
  -- Prove A ≥ 4 ≥ 1
  have hH_ge4 : 4 ≤ H := by
    by_contra hlt
    have : H + 1 ≤ 4 := by omega
    have hc : (H + 1) ^ 3 ≤ 64 :=
      le_trans (Nat.pow_le_pow_left this 3) (by norm_num)
    omega
  have hA_ge1 : 1 ≤ A := le_trans (by norm_num) (le_trans hH_ge4 (le_max_left H U0))
  -- Prove Nat.sqrt(2m - 2) ≤ 2^K * A
  have h_sqrt_lt_2ALB : Real.sqrt N_r < 2 * (A : ℝ) * (L ^ B) := by
    have h_fl : Real.sqrt N_r / (L ^ B) < (U0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hU0_le_A : (U0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right H U0
    have hA_ge1_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge1
    have h_le2A : Real.sqrt N_r / (L ^ B) < 2 * (A : ℝ) := by linarith
    exact (div_lt_iff₀ hLB_pos).mp h_le2A
  have h_LB_lt_pow : L ^ B < (2 : ℝ) ^ (Nat.floor y + 1) := by
    have h_fl : y < ((Nat.floor y + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one y
    have h_mul : B * Real.log L < ((Nat.floor y + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : y * Real.log 2 < ((Nat.floor y + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right h_fl hln2_pos
      have hy_eq : y * Real.log 2 = B * Real.log L := by
        dsimp [y]; field_simp
      linarith
    have h_lhs : L ^ B = Real.exp (B * Real.log L) := by
      rw [Real.rpow_def_of_pos hL_pos B, mul_comm]
    have h_rhs : ((2 : ℝ) ^ (Nat.floor y + 1)) = Real.exp (((Nat.floor y + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [h_lhs, h_rhs]
    exact Real.exp_lt_exp.mpr h_mul
  have h_natsqrt_le_2KA : Nat.sqrt (2 * m - 2) ≤ 2 ^ K * A := by
    have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have h_2KA_eq : ((2 ^ K * A : ℕ) : ℝ) = 2 * (A : ℝ) * ((2 : ℝ) ^ (Nat.floor y + 1)) := by
      dsimp [K]
      have hk : Nat.floor y + 2 = (Nat.floor y + 1) + 1 := by omega
      rw [hk, pow_succ']
      push_cast; ring
    have h_rhs_gt : Real.sqrt N_r < ((2 ^ K * A : ℕ) : ℝ) := by
      rw [h_2KA_eq]
      have h_m1 : 2 * (A : ℝ) * (L ^ B) < 2 * (A : ℝ) * ((2 : ℝ) ^ (Nat.floor y + 1)) :=
        mul_lt_mul_of_pos_left h_LB_lt_pow (by positivity)
      exact lt_trans h_sqrt_lt_2ALB h_m1
    have h_lhs_le : ((Nat.sqrt (2 * m - 2) : ℕ) : ℝ) ≤ Real.sqrt N_r := by
      have h_sq_nat : Nat.sqrt (2 * m - 2) * Nat.sqrt (2 * m - 2) ≤ 2 * m :=
        le_trans (Nat.sqrt_le (2 * m - 2)) (Nat.sub_le (2 * m) 2)
      have h_sq_r : (((Nat.sqrt (2 * m - 2) : ℕ) : ℝ) ^ 2) ≤ N_r := by
        have h1 : ((Nat.sqrt (2 * m - 2) * Nat.sqrt (2 * m - 2) : ℕ) : ℝ) ≤ N_r := by
          dsimp [N_r]; exact_mod_cast h_sq_nat
        simpa [sq] using h1
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt h_sq_r
    have h_lt_cast : ((Nat.sqrt (2 * m - 2) : ℕ) : ℝ) < ((2 ^ K * A : ℕ) : ℝ) :=
      lt_of_le_of_lt h_lhs_le h_rhs_gt
    exact le_of_lt (by exact_mod_cast h_lt_cast)
  -- Subset from edgePrimes m H U0 into (Icc (A + 1) (2^K * A)).filter Nat.Prime
  have h_edge_sub :
      edgePrimes m H U0 ⊆ (Finset.Icc (A + 1) (2 ^ K * A)).filter Nat.Prime := by
    intro u hu
    unfold edgePrimes at hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_p⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, le_trans hhi h_natsqrt_le_2KA⟩, hu_p⟩
  have h_sum1 :
      ∑ u ∈ edgePrimes m H U0, (1 : ℝ) / (u : ℝ) ≤
        ∑ u ∈ (Finset.Icc (A + 1) (2 ^ K * A)).filter Nat.Prime, (1 : ℝ) / (u : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_edge_sub (fun _ _ _ => by positivity)
  have h_sum2 :
      ∑ u ∈ (Finset.Icc (A + 1) (2 ^ K * A)).filter Nat.Prime, (1 : ℝ) / (u : ℝ) ≤
        (K : ℝ) * (6 * Real.log 2 / L) :=
    sum_dyadic_blocks_prime_reciprocals_le m H A K hm hcube (le_max_left H U0)
  have hK_le : (K : ℝ) ≤ y + 2 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le hy_nonneg]
  have h_alg :
      (K : ℝ) * (6 * Real.log 2 / L) ≤ (12 * B) * Real.log L / L := by
    have h_step1 : (K : ℝ) * (6 * Real.log 2 / L) ≤ (y + 2) * (6 * Real.log 2 / L) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h_eq : (y + 2) * (6 * Real.log 2 / L) = (6 * B * Real.log L + 12 * Real.log 2) / L := by
      dsimp [y]
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt hln2_pos
      have hneL : L ≠ 0 := ne_of_gt hL_pos
      field_simp
      ring
    have h_num : 6 * B * Real.log L + 12 * Real.log 2 ≤ (12 * B) * Real.log L := by
      have h1 : 12 * Real.log 2 ≤ 6 * Real.log L := by linarith
      have h2 : 6 * Real.log L ≤ 6 * B * Real.log L := by nlinarith
      linarith
    have h_step2 : (6 * B * Real.log L + 12 * Real.log 2) / L ≤ (12 * B) * Real.log L / L :=
      div_le_div_of_nonneg_right h_num (le_of_lt hL_pos)
    linarith
  have h_main :
      ∑ u ∈ edgePrimes m H U0, (1 : ℝ) / (u : ℝ) ≤ (12 * B) * Real.log L / L :=
    le_trans h_sum1 (le_trans h_sum2 h_alg)
  refine ⟨h_main, ?_⟩
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    h_main

end GoldbachAcademic.Ch7ADyadicPrimeReciprocal

end
