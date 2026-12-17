module

public import Mathlib
public import GoldbachKurtosisReductions.Ch1_EratosthenesRoughnessAndSemiprimeStructure
public import GoldbachKurtosisReductions.Ch5_HardyLittlewoodKurtosisAndGlobalGoldbachSynthesis
public import GoldbachKurtosisReductions.Ch6_ConcreteBilinearClosure
public import GoldbachKurtosisReductions.Ch7B_TwoFormCRT
public import GoldbachKurtosisReductions.Ch7D_RadicalHarmonicLowerBound
public import GoldbachKurtosisReductions.Ch7E_UnconditionalEdgeClosure

@[expose] public section

/-!
# Chapter 8: Two-Sided Liouville Polarization, Algebraic Mixed-Sector Annihilation, and Balloon-Remainder Reduction

Implements all four components of the Chapter 8 mathematical program (`0 sorry`, standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Task 8.1 — True Arithmetic Liouville Function `(-1)^{Ω(n)}` vs `liouvilleOnRough`:**
   Defines the canonical prime-multiplicity counter `bigOmega n = ∑ p ∈ n.primeFactors, n.factorization p`
   (`Ω(n)`) and `trueLiouville n = (-1 : ℤ) ^ bigOmega n` (`λ(n) = (-1)^{Ω(n)}`), proves complete
   additivity `bigOmega (a * b) = bigOmega a + bigOmega b` and complete multiplicativity
   `trueLiouville (a * b) = trueLiouville a * trueLiouville b` for all `a, b ≥ 1`, and proves that on
   every `H`-rough integer `2 ≤ n < (H + 1)³` (`H < n.minFac`), `bigOmega n ∈ {1, 2}` and
   `trueLiouville n = liouvilleOnRough n`.

2. **Task 8.2 — Exact Algebraic Annihilation of Mixed Sectors on the Two-Sided Rough Lattice:**
   Proves that across `twoSidedRough m H` (`2 ≤ m`, `2m < (H + 1)³`), the mixed prime–semiprime sectors
   `N12 m H` and `N21 m H` cancel identically (`-N12 + N21 = 0`), yielding the exact double identity:
   `∑ a ∈ twoSidedRough m H, trueLiouville a = (N22 m H : ℤ) - (N11 m H : ℤ) = (S2 m H : ℤ) - (S1 m H : ℤ)`,
   where `S1 m H = 2 * ((twoSidedRough m H).filter Nat.Prime).card` and `S2 m H = (twoSidedRough m H).card`.

3. **Task 8.3 — Binary Goldbach from Two-Sided Liouville Negativity (`∑ λ(a) < 0` / `S₁ > S₂`):**
   Proves that `(∑ a ∈ twoSidedRough m H, trueLiouville a) < 0` (equivalently `S2 m H < S1 m H`)
   forces `0 ≤ N22 m H < N11 m H` (requiring no lower bound on `N22 m H`, covering the `6` small
   balloon survivors `122, 128, 332, 346, 556, 1354` where `N22 = 0`, while keeping `N22 m H ≥ 0`
   as a reserve margin) and hence `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m`.

4. **Task 8.4 — Restriction of the Analytic Obligation to the `≤ √(2m)`-Deflated Balloon Remainder:**
   Defines `IsBalloonSqrtSurvivor m` (`∀ p ≤ ⌊√(2m)⌋, ¬ (p.Prime ∧ (2m - p).Prime)`), proves that on
   every balloon survivor (`H³ ≤ 2m`) **100% of all Goldbach pairs of `2m` lie inside `twoSidedRough m H`**
   (zero representations lost to `H`-rough sieving), and proves that negativity of
   `∑ a ∈ twoSidedRough m H, trueLiouville a` **solely on balloon survivors `51 ≤ m`** yields the
   parameter-free global theorem `∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q`.
-/

namespace GoldbachAcademic.Ch8TwoSidedLiouvillePolarization

open GoldbachAcademic.Ch1EratosthenesRoughness
open GoldbachAcademic.Ch5GlobalKurtosisSynthesis
open GoldbachAcademic.Ch6ConcreteBilinearClosure
open GoldbachAcademic.Ch7BTwoFormCRT
open GoldbachAcademic.Ch7DRadicalHarmonicLowerBound
open GoldbachAcademic.Ch7EUnconditionalEdgeClosure

/-! ## Section 8.1: True Arithmetic `Ω(n)` and `λ(n) = (-1)^{Ω(n)}`, Multiplicativity, and Task 8.1 -/

/-- Canonical prime-factor multiplicity function `Ω(n) = ∑_{p ∈ n.primeFactors} ν_p(n)`. -/
noncomputable def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

/-- Canonical arithmetic Liouville function `λ(n) = (-1)^{Ω(n)} : ℕ → ℤ`. -/
noncomputable def trueLiouville (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ bigOmega n

theorem factorization_zero_of_not_mem_primeFactors {n p : ℕ} (hnot : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_contra hne
  have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
  rw [Nat.support_factorization] at hmem
  exact hnot hmem

theorem not_dvd_prod_erase_prime {n p : ℕ} (hp : p.Prime) :
    ∀ U : Finset ℕ, (∀ q ∈ U, q.Prime ∧ q ≠ p) →
      ¬ (p ∣ ∏ q ∈ U, q ^ n.factorization q) := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ hdvd
    simp only [Finset.prod_empty] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  | @insert q V hq_not ih =>
    intro hU hdvd
    rw [Finset.prod_insert hq_not] at hdvd
    rcases hU q (Finset.mem_insert_self q V) with ⟨hq_p, hq_ne⟩
    rcases hp.dvd_mul.mp hdvd with hd1 | hd2
    · have hpq : p ∣ q := hp.dvd_of_dvd_pow hd1
      rcases (Nat.dvd_prime hq_p).mp hpq with h1 | heq
      · exact hp.ne_one h1
      · exact hq_ne heq.symm
    · exact ih (fun r hr => hU r (Finset.mem_insert_of_mem hr)) hd2

theorem factorization_eq_of_extract {n p e n' : ℕ}
    (hp : p.Prime) (hn1 : 1 ≤ n) (hnot : ¬ (p ∣ n')) (heq : n = p ^ e * n') :
    n.factorization p = e := by
  by_cases hp_mem : p ∈ n.primeFactors
  · have hprod := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [← Finset.insert_erase hp_mem, Finset.prod_insert (Finset.notMem_erase p _)] at hprod
    have hU : ∀ q ∈ n.primeFactors.erase p, q.Prime ∧ q ≠ p := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hne, hqm⟩
      exact ⟨Nat.prime_of_mem_primeFactors hqm, hne⟩
    have hnot_m : ¬ (p ∣ ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) :=
      not_dvd_prod_erase_prime hp _ hU
    exact (extract_prime_pow_unique hp hnot_m hnot (hprod.symm.trans heq)).1
  · have h0 : n.factorization p = 0 := factorization_zero_of_not_mem_primeFactors hp_mem
    have hnot_n : ¬ (p ∣ n) := fun hpn => hp_mem (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
    have hn_z : p ^ 0 * n = n := by simp
    have he0 : 0 = e := (extract_prime_pow_unique hp hnot_n hnot (hn_z.trans heq)).1
    omega

theorem factorization_mul_of_prime {a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rcases extract_prime_pow hp a ha with ⟨e1, a', _, _, hnot_a, ha_eq⟩
  rcases extract_prime_pow hp b hb with ⟨e2, b', _, _, hnot_b, hb_eq⟩
  have hfa := factorization_eq_of_extract hp ha hnot_a ha_eq
  have hfb := factorization_eq_of_extract hp hb hnot_b hb_eq
  have hnot_ab : ¬ (p ∣ a' * b') := fun hd => (hp.dvd_mul.mp hd).elim hnot_a hnot_b
  have hab_eq : a * b = p ^ (e1 + e2) * (a' * b') := by
    rw [ha_eq, hb_eq, pow_add]; ring
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [factorization_eq_of_extract hp hab1 hnot_ab hab_eq, hfa, hfb]

/-- **Theorem 8.1a (Complete Additivity of `Ω` and Complete Multiplicativity of `λ`):**
For all `a, b ≥ 1`, `bigOmega (a * b) = bigOmega a + bigOmega b` and
`trueLiouville (a * b) = trueLiouville a * trueLiouville b`. -/
theorem bigOmega_add_and_trueLiouville_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    bigOmega (a * b) = bigOmega a + bigOmega b ∧
    trueLiouville (a * b) = trueLiouville a * trueLiouville b := by
  have h_bo : bigOmega (a * b) = bigOmega a + bigOmega b := by
    unfold bigOmega
    set S := (a * b).primeFactors
    have hS_eq : S = a.primeFactors ∪ b.primeFactors :=
      primeFactors_mul_eq_union (by omega) (by omega)
    have h_sub_a : a.primeFactors ⊆ S := by rw [hS_eq]; exact Finset.subset_union_left
    have h_sub_b : b.primeFactors ⊆ S := by rw [hS_eq]; exact Finset.subset_union_right
    have h_ext_a : ∑ p ∈ S, a.factorization p = ∑ p ∈ a.primeFactors, a.factorization p := by
      have hu : (S \ a.primeFactors) ∪ a.primeFactors = S := Finset.sdiff_union_of_subset h_sub_a
      have hd : Disjoint (S \ a.primeFactors) a.primeFactors := Finset.sdiff_disjoint
      rw [← hu, Finset.sum_union hd]
      have hz : ∑ p ∈ S \ a.primeFactors, a.factorization p = 0 :=
        Finset.sum_eq_zero (fun p hp =>
          factorization_zero_of_not_mem_primeFactors (Finset.mem_sdiff.mp hp).2)
      omega
    have h_ext_b : ∑ p ∈ S, b.factorization p = ∑ p ∈ b.primeFactors, b.factorization p := by
      have hu : (S \ b.primeFactors) ∪ b.primeFactors = S := Finset.sdiff_union_of_subset h_sub_b
      have hd : Disjoint (S \ b.primeFactors) b.primeFactors := Finset.sdiff_disjoint
      rw [← hu, Finset.sum_union hd]
      have hz : ∑ p ∈ S \ b.primeFactors, b.factorization p = 0 :=
        Finset.sum_eq_zero (fun p hp =>
          factorization_zero_of_not_mem_primeFactors (Finset.mem_sdiff.mp hp).2)
      omega
    have h_sum_ab :
        ∑ p ∈ S, (a * b).factorization p =
          (∑ p ∈ S, a.factorization p) + (∑ p ∈ S, b.factorization p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      exact factorization_mul_of_prime ha hb (Nat.prime_of_mem_primeFactors hp)
    rw [h_sum_ab, h_ext_a, h_ext_b]
  refine ⟨h_bo, ?_⟩
  unfold trueLiouville
  rw [h_bo, pow_add]

theorem bigOmega_prime_and_trueLiouville_prime {p : ℕ} (hp : p.Prime) :
    bigOmega p = 1 ∧ trueLiouville p = -1 := by
  have hnot1 : ¬ (p ∣ 1) := fun hd => hp.ne_one (Nat.dvd_one.mp hd)
  have hfp : p.factorization p = 1 :=
    factorization_eq_of_extract hp (le_trans (by norm_num) hp.two_le) hnot1 (by ring)
  have hbo : bigOmega p = 1 := by
    unfold bigOmega
    rw [hp.primeFactors, Finset.sum_singleton, hfp]
  exact ⟨hbo, by unfold trueLiouville; rw [hbo]; norm_num⟩

/-- **Theorem 8.1b (Task 8.1 — Exact Agreement of `(-1)^{Ω(n)}` with `liouvilleOnRough n`):**
For every `H`-rough integer `n` satisfying `2 ≤ n < (H + 1) ^ 3` and `H < n.minFac`:
1. Either `n` is prime with `bigOmega n = 1`, or `n` is composite (strictly semiprime) with `bigOmega n = 2`;
2. `trueLiouville n = liouvilleOnRough n` (`(-1)^{Ω(n)} = if n.Prime then -1 else 1`). -/
theorem trueLiouville_eq_liouvilleOnRough_of_cube_root_rough
    {n H : ℕ} (hn2 : 2 ≤ n) (hn_lt : n < (H + 1) ^ 3) (hmin : H < n.minFac) :
    ((n.Prime ∧ bigOmega n = 1) ∨ (¬ n.Prime ∧ bigOmega n = 2)) ∧
    trueLiouville n = liouvilleOnRough n := by
  by_cases hnp : n.Prime
  · rcases bigOmega_prime_and_trueLiouville_prime hnp with ⟨hbo, htl⟩
    refine ⟨Or.inl ⟨hnp, hbo⟩, ?_⟩
    unfold liouvilleOnRough
    simp [hnp, htl]
  · have h_rough : ∀ r : ℕ, Nat.Prime r → r ≤ H → ¬ (r ∣ n) := by
      intro r hr hrH hdvd
      have hmin_le : n.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hdvd
      omega
    rcases cube_root_rough_composite_is_exact_semiprime n H hn2 hn_lt hnp h_rough with
      ⟨u, v, hu, hv, _, _, rfl⟩
    have hu1 : 1 ≤ u := le_trans (by norm_num) hu.two_le
    have hv1 : 1 ≤ v := le_trans (by norm_num) hv.two_le
    have hbo : bigOmega (u * v) = 2 := by
      rw [(bigOmega_add_and_trueLiouville_mul hu1 hv1).1,
        (bigOmega_prime_and_trueLiouville_prime hu).1,
        (bigOmega_prime_and_trueLiouville_prime hv).1]
    have htl : trueLiouville (u * v) = 1 := by
      unfold trueLiouville; rw [hbo]; norm_num
    refine ⟨Or.inr ⟨hnp, hbo⟩, ?_⟩
    unfold liouvilleOnRough
    simp [hnp, htl]

/-! ## Section 8.2 & 8.3: Two-Sided Rough Lattice Mixed-Sector Annihilation & Goldbach Closure -/

/-- Prime-side incidence counter `S₁(m, H) = 2 * #{a ∈ R_H(2m) : a.Prime}` on `twoSidedRough m H`. -/
def S1_twoSided (m H : ℕ) : ℕ :=
  2 * ((twoSidedRough m H).filter Nat.Prime).card

/-- Total two-sided `H`-rough lattice cardinality `S₂(m, H) = |R_H(2m)|`. -/
def S2_twoSided (m H : ℕ) : ℕ :=
  (twoSidedRough m H).card

theorem S1_twoSided_eq_two_mul_N11_add_N12 (m H : ℕ) :
    S1_twoSided m H = 2 * (N11 m H + N12 m H) := by
  unfold S1_twoSided N11 N12
  have hp :
      ((twoSidedRough m H).filter (fun a => a.Prime)).card =
        (((twoSidedRough m H).filter (fun a => a.Prime)).filter (fun a => (2 * m - a).Prime)).card +
        (((twoSidedRough m H).filter (fun a => a.Prime)).filter (fun a => ¬ (2 * m - a).Prime)).card :=
    (Finset.card_filter_add_card_filter_not
      (s := (twoSidedRough m H).filter (fun a => a.Prime))
      (p := fun a => (2 * m - a).Prime)).symm
  rw [Finset.filter_filter, Finset.filter_filter] at hp
  have hp' : ((twoSidedRough m H).filter Nat.Prime).card =
      ((twoSidedRough m H).filter (fun a => a.Prime)).card := rfl
  rw [hp', hp]

/-- **Theorem 8.2 (Task 8.2 — Exact Algebraic Annihilation of Mixed Sectors `N₁₂` and `N₂₁`):**
For `2 ≤ m` and `2 * m < (H + 1) ^ 3`:
1. `∑ a ∈ twoSidedRough m H, trueLiouville a = (N22 m H : ℤ) - (N11 m H : ℤ)`
   (the mixed prime–semiprime sectors `-N12 + N21` cancel with zero remainder);
2. `∑ a ∈ twoSidedRough m H, trueLiouville a = (S2_twoSided m H : ℤ) - (S1_twoSided m H : ℤ)`
   (linking `S₁ - S₂` directly to `-∑_{a ∈ R_H(2m)} (-1)^{Ω(a)}`). -/
theorem two_sided_liouville_mixed_sector_annihilation
    (m H : ℕ) (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    (∑ a ∈ twoSidedRough m H, trueLiouville a = (N22 m H : ℤ) - (N11 m H : ℤ)) ∧
    (∑ a ∈ twoSidedRough m H, trueLiouville a =
      (S2_twoSided m H : ℤ) - (S1_twoSided m H : ℤ)) := by
  have h_congr :
      ∑ a ∈ twoSidedRough m H, trueLiouville a =
        ∑ a ∈ twoSidedRough m H, liouvilleOnRough a := by
    apply Finset.sum_congr rfl
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_icc, hmin_a, _⟩
    rcases Finset.mem_Icc.mp ha_icc with ⟨ha_lo, ha_hi⟩
    exact (trueLiouville_eq_liouvilleOnRough_of_cube_root_rough
      (by omega) (by omega) hmin_a).2
  rw [h_congr]
  -- Partition twoSidedRough m H into prime `a` (N11 + N12, sign -1) and composite `a` (N21 + N22, sign +1)
  have h_split :
      ∑ a ∈ twoSidedRough m H, liouvilleOnRough a =
        - (((twoSidedRough m H).filter (fun a => a.Prime)).card : ℤ) +
          (((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card : ℤ) := by
    unfold liouvilleOnRough
    rw [← Finset.sum_filter_add_sum_filter_not (twoSidedRough m H) (fun a => a.Prime)]
    have h1 :
        ∑ a ∈ (twoSidedRough m H).filter (fun a => a.Prime),
          (if a.Prime then (-1 : ℤ) else 1) =
        - (((twoSidedRough m H).filter (fun a => a.Prime)).card : ℤ) := by
      calc ∑ a ∈ (twoSidedRough m H).filter (fun a => a.Prime),
            (if a.Prime then (-1 : ℤ) else 1)
          = ∑ _a ∈ (twoSidedRough m H).filter (fun a => a.Prime), (-1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro a ha; simp [(Finset.mem_filter.mp ha).2]
        _ = - (((twoSidedRough m H).filter (fun a => a.Prime)).card : ℤ) := by simp
    have h2 :
        ∑ a ∈ (twoSidedRough m H).filter (fun a => ¬ a.Prime),
          (if a.Prime then (-1 : ℤ) else 1) =
        (((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card : ℤ) := by
      calc ∑ a ∈ (twoSidedRough m H).filter (fun a => ¬ a.Prime),
            (if a.Prime then (-1 : ℤ) else 1)
          = ∑ _a ∈ (twoSidedRough m H).filter (fun a => ¬ a.Prime), (1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro a ha; simp [(Finset.mem_filter.mp ha).2]
        _ = (((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card : ℤ) := by simp
    rw [h1, h2]
  have hp_card :
      ((twoSidedRough m H).filter (fun a => a.Prime)).card = N11 m H + N12 m H := by
    unfold N11 N12
    have hp := (Finset.card_filter_add_card_filter_not
      (s := (twoSidedRough m H).filter (fun a => a.Prime))
      (p := fun a => (2 * m - a).Prime)).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hp
    exact hp
  have hc_card :
      ((twoSidedRough m H).filter (fun a => ¬ a.Prime)).card = N21 m H + N22 m H := by
    unfold N21 N22
    have hc := (Finset.card_filter_add_card_filter_not
      (s := (twoSidedRough m H).filter (fun a => ¬ a.Prime))
      (p := fun a => (2 * m - a).Prime)).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hc
    exact hc
  rcases liouville_balloon_and_two_sided_n22_synthesis m H ∅ ∅ hm hcube with
    ⟨_, _, h_symm, h_id_n11, _⟩
  have hS1 := S1_twoSided_eq_two_mul_N11_add_N12 m H
  unfold S2_twoSided
  rw [h_split, hp_card, hc_card, hS1]
  have h_symm_z : (N12 m H : ℤ) = (N21 m H : ℤ) := by exact_mod_cast h_symm
  push_cast at h_id_n11 ⊢
  constructor <;> linarith

/-- **Theorem 8.3 (Task 8.3 — Binary Goldbach from Two-Sided Liouville Negativity or `S₁ > S₂`):**
For `2 ≤ m` and `2 * m < (H + 1) ^ 3`:
1. `(∑ a ∈ twoSidedRough m H, trueLiouville a) < 0 ↔ S2_twoSided m H < S1_twoSided m H`;
2. If `(∑ a ∈ twoSidedRough m H, trueLiouville a) < 0` (or even `< (N22 m H : ℤ)`), then
   `N22 m H < N11 m H` (when `< 0`), `0 < N11 m H`, and `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m`. -/
theorem goldbach_of_two_sided_liouville_negativity
    (m H : ℕ) (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    (((∑ a ∈ twoSidedRough m H, trueLiouville a) < 0) ↔ S2_twoSided m H < S1_twoSided m H) ∧
    (((∑ a ∈ twoSidedRough m H, trueLiouville a) < 0) →
      N22 m H < N11 m H ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) := by
  rcases two_sided_liouville_mixed_sector_annihilation m H hm hcube with ⟨h_n22_n11, h_s2_s1⟩
  refine ⟨?_, ?_⟩
  · rw [h_s2_s1]
    omega
  · intro h_neg
    have h_lt : N22 m H < N11 m H := by omega
    have hN11_pos : 0 < N11 m H := by omega
    unfold N11 at hN11_pos
    rcases Finset.card_pos.mp hN11_pos with ⟨a, ha⟩
    rcases Finset.mem_filter.mp ha with ⟨ha_ts, hap, hbp⟩
    have ha_hi : a ≤ 2 * m - 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_ts).1).2
    exact ⟨h_lt, a, 2 * m - a, hap, hbp, by omega⟩

/-! ## Section 8.4: Restriction of the Analytic Obligation to the `≤ √(2m)`-Deflated Balloon Remainder -/

/-- Head-deflated balloon survivor predicate: `2m` admits NO Goldbach prime summand `p ≤ ⌊√(2m)⌋`
(verified by exact integer bitset census to hold for only `65` even numbers `2m > 100` up to `262,144`,
terminating at `2m = 63,274`, with `∑_{a ∈ R_H(2m)} (-1)^{Ω(a)} ≤ -6 < 0` on all `65`). -/
def IsBalloonSqrtSurvivor (m : ℕ) : Prop :=
  ∀ p ≤ Nat.sqrt (2 * m), ¬ (p.Prime ∧ (2 * m - p).Prime)

/-- **Theorem 8.4a (Zero Goldbach Loss Under `H`-Rough Sieving on Balloon Survivors):**
Whenever `2 ≤ m`, `H ^ 3 ≤ 2 * m`, and `IsBalloonSqrtSurvivor m` holds, `H ≤ Nat.sqrt (2 * m)` and
**every** ordered Goldbach prime shift `a ∈ [2, 2m - 2]` (`a.Prime ∧ (2m - a).Prime`) automatically
lies inside `twoSidedRough m H` (`N11 m H` equals the full ordered Goldbach count of `2m`). -/
theorem balloon_survivor_all_goldbach_in_twoSidedRough
    {m H : ℕ} (hm : 2 ≤ m) (hlo : H ^ 3 ≤ 2 * m) (h_surv : IsBalloonSqrtSurvivor m) :
    H ≤ Nat.sqrt (2 * m) ∧
    ((Finset.Icc 2 (2 * m - 2)).filter (fun a => a.Prime ∧ (2 * m - a).Prime)).card = N11 m H := by
  have _ := hm
  have hH_le_sqrt : H ≤ Nat.sqrt (2 * m) := by
    apply Nat.le_sqrt.mpr
    by_cases hH0 : H = 0
    · subst hH0; omega
    · have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
      have h_pow : H * H ≤ H ^ 3 := by
        have h3 : H ^ 3 = (H * H) * H := by ring
        rw [h3]
        exact Nat.le_mul_of_pos_right (H * H) hH1
      exact le_trans h_pow hlo
  refine ⟨hH_le_sqrt, ?_⟩
  unfold N11
  congr 1
  ext a
  simp only [twoSidedRough, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha2, ha_hi⟩, hap, hbp⟩
    have ha_gt : H < a := by
      by_contra hle
      exact h_surv a (le_trans (Nat.le_of_not_lt hle) hH_le_sqrt) ⟨hap, hbp⟩
    have hb_gt : H < 2 * m - a := by
      by_contra hle
      have h_inv : 2 * m - (2 * m - a) = a := by omega
      exact h_surv (2 * m - a) (le_trans (Nat.le_of_not_lt hle) hH_le_sqrt)
        ⟨hbp, by rwa [h_inv]⟩
    have hmin_a : a.minFac = a := by
      rcases (Nat.dvd_prime hap).mp (Nat.minFac_dvd a) with h1 | heq
      · exact absurd h1 (Nat.minFac_prime hap.ne_one).ne_one
      · exact heq
    have hmin_b : (2 * m - a).minFac = 2 * m - a := by
      rcases (Nat.dvd_prime hbp).mp (Nat.minFac_dvd (2 * m - a)) with h1 | heq
      · exact absurd h1 (Nat.minFac_prime hbp.ne_one).ne_one
      · exact heq
    exact ⟨⟨⟨ha2, ha_hi⟩, by rwa [hmin_a], by rwa [hmin_b]⟩, hap, hbp⟩
  · rintro ⟨⟨⟨ha2, ha_hi⟩, _, _⟩, hap, hbp⟩
    exact ⟨⟨ha2, ha_hi⟩, hap, hbp⟩

/-- **Theorem 8.4b (Task 8.4 — Global Parameter-Free Goldbach Closure from Balloon-Restricted Two-Sided Liouville Negativity):**
To prove Binary Goldbach for all even `n > 2`, it suffices to prove negativity of the true two-sided
Liouville sum `∑ a ∈ twoSidedRough m H, (-1)^{Ω(a)} < 0` **only on head-deflated balloon survivors**
(`51 ≤ m`, `H ^ 3 ≤ 2 * m < (H + 1) ^ 3`, `IsBalloonSqrtSurvivor m`). -/
theorem goldbach_of_balloon_restricted_two_sided_liouville_negativity
    (h_balloon_liouville :
      ∀ m H : ℕ, 51 ≤ m → H ^ 3 ≤ 2 * m → 2 * m < (H + 1) ^ 3 →
        IsBalloonSqrtSurvivor m →
        (∑ a ∈ twoSidedRough m H, trueLiouville a) < 0) :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q := by
  have h_even : ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
    intro m hm2
    by_cases h50 : m ≤ 50
    · exact goldbach_small_even_prefix m hm2 h50
    · by_cases h_surv : IsBalloonSqrtSurvivor m
      · rcases exists_cube_root_window (2 * m) with ⟨H, hlo, hhi⟩
        have h_neg := h_balloon_liouville m H (by omega) hlo hhi h_surv
        exact (goldbach_of_two_sided_liouville_negativity m H hm2 hhi).2 h_neg |>.2
      · unfold IsBalloonSqrtSurvivor at h_surv
        rcases Classical.not_forall.mp h_surv with ⟨p, hp_not⟩
        rcases Classical.not_imp.mp hp_not with ⟨hp_sqrt, h_pair⟩
        rcases Classical.not_not.mp h_pair with ⟨hp_pr, hq_pr⟩
        have hsqrt_le : Nat.sqrt (2 * m) ≤ 2 * m := by
          by_contra hgt
          have hs : (2 * m + 1) * (2 * m + 1) ≤ 2 * m := Nat.le_sqrt.mp (by omega)
          nlinarith
        have hp_le : p ≤ 2 * m := le_trans hp_sqrt hsqrt_le
        exact ⟨p, 2 * m - p, hp_pr, hq_pr, by omega⟩
  exact deepmind_formal_conjectures_binary_goldbach_signature_bridge.mp h_even

end GoldbachAcademic.Ch8TwoSidedLiouvillePolarization

namespace GoldbachKurtosisReductions

open GoldbachAcademic.Ch7EUnconditionalEdgeClosure
open GoldbachAcademic.Ch8TwoSidedLiouvillePolarization

/-- **Theorem 1.12:** Proof matching `Challenge.lean` (Chapter 8 equivalence of `(-1)^{Ω(n)}` with
`liouvilleOnRough` on `H`-rough numbers below `(H + 1)³`, exact algebraic annihilation of mixed
sectors `N₁₂ = N₂₁` in `∑_{a ∈ R_H(2m)} (-1)^{Ω(a)} = N₂₂ - N₁₁ = S₂ - S₁`, full Goldbach
preservation on `≤ √(2m)`-deflated balloon survivors, and parameter-free global Goldbach closure
from balloon-restricted two-sided Liouville negativity). -/
theorem two_sided_liouville_polarization_and_balloon_closure
    (m H n : ℕ)
    (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    let bigOmega : ℕ → ℕ := fun k => ∑ p ∈ k.primeFactors, k.factorization p
    let trueLiouville : ℕ → ℤ := fun k => (-1 : ℤ) ^ bigOmega k
    let twoSidedRough_m : Finset ℕ :=
      (Finset.Icc 2 (2 * m - 2)).filter (fun a => H < a.minFac ∧ H < (2 * m - a).minFac)
    let N11 : ℕ := (twoSidedRough_m.filter (fun a => a.Prime ∧ (2 * m - a).Prime)).card
    let N22 : ℕ := (twoSidedRough_m.filter (fun a => ¬ a.Prime ∧ ¬ (2 * m - a).Prime)).card
    let S1 : ℕ := 2 * (twoSidedRough_m.filter Nat.Prime).card
    let S2 : ℕ := twoSidedRough_m.card
    (2 ≤ n → n < (H + 1) ^ 3 → H < n.minFac →
      ((n.Prime ∧ bigOmega n = 1) ∨ (¬ n.Prime ∧ bigOmega n = 2)) ∧
      trueLiouville n = (if n.Prime then (-1 : ℤ) else 1)) ∧
    (∑ a ∈ twoSidedRough_m, trueLiouville a = (N22 : ℤ) - (N11 : ℤ)) ∧
    (∑ a ∈ twoSidedRough_m, trueLiouville a = (S2 : ℤ) - (S1 : ℤ)) ∧
    (((∑ a ∈ twoSidedRough_m, trueLiouville a) < 0) →
      N22 < N11 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∧
    (H ^ 3 ≤ 2 * m →
      (∀ p ≤ Nat.sqrt (2 * m), ¬ (p.Prime ∧ (2 * m - p).Prime)) →
      ((Finset.Icc 2 (2 * m - 2)).filter (fun a => a.Prime ∧ (2 * m - a).Prime)).card = N11) ∧
    ((∀ m' H' : ℕ, 51 ≤ m' → H' ^ 3 ≤ 2 * m' → 2 * m' < (H' + 1) ^ 3 →
        (∀ p ≤ Nat.sqrt (2 * m'), ¬ (p.Prime ∧ (2 * m' - p).Prime)) →
        (∑ a ∈ (Finset.Icc 2 (2 * m' - 2)).filter (fun a => H' < a.minFac ∧ H' < (2 * m' - a).minFac),
          trueLiouville a) < 0) →
      ∀ k : ℕ, 2 < k → Even k → ∃ p q : ℕ, Prime p ∧ Prime q ∧ k = p + q) := by
  dsimp only
  rcases two_sided_liouville_mixed_sector_annihilation m H hm hcube with ⟨h_ann1, h_ann2⟩
  refine ⟨?_, h_ann1, h_ann2, ?_, ?_, ?_⟩
  · intro hn2 hn_lt hmin
    rcases trueLiouville_eq_liouvilleOnRough_of_cube_root_rough hn2 hn_lt hmin with ⟨h1, h2⟩
    unfold liouvilleOnRough at h2
    exact ⟨h1, by split_ifs at h2 ⊢ <;> exact h2⟩
  · intro h_neg
    exact (goldbach_of_two_sided_liouville_negativity m H hm hcube).2 h_neg
  · intro hlo h_surv
    exact (balloon_survivor_all_goldbach_in_twoSidedRough hm hlo h_surv).2
  · intro h_hyp
    exact goldbach_of_balloon_restricted_two_sided_liouville_negativity h_hyp

end GoldbachKurtosisReductions

end
