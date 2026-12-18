module

public import Mathlib

@[expose] public section

/-!
# Chapter 7B: Two-Linear-Form Chinese Remainder Theorem, Multiplicativity of `ρ`, and Interval Sieve Count

Establishes the local arithmetic foundation for eliminating `h_sel_coprime` in Chapter 7:
1. Defines the two-form local forbidden-residue factor `rhoFactor m p` (`1` if `p ∣ 2m`, `2` if `p ∤ 2m`),
   its multiplicative extension `rho m d`, density `gSieve m d = rho m d / d`, Selberg dual factor
   `hSieve m d = ∏_{p ∣ d} ρ(p) / (p - ρ(p))`, and `J_selberg m z = ∑_{d ≤ z, sqfree} hSieve m d`.
2. Proves that because `2 ∣ 2m` (`1 ≤ m`), `1 ≤ (p : ℝ) - rhoFactor m p` for EVERY prime `p ≥ 2`
   (preventing division by zero at `p = 2`), `rho m (lcm d e) * rho m (gcd d e) = rho m d * rho m e`,
   and proves the squarefree local Möbius-inversion identity `1 / gSieve m n = ∑_{r ∣ n} 1 / hSieve m r`
   plus squarefree Möbius orthogonality.
3. Proves via the Chinese Remainder Theorem (`Nat.chineseRemainder`) and finite pigeonhole surjectivity
   that for every squarefree `d ≥ 1` coprime to `u` (`∀ p ∈ d.primeFactors, ¬ (p ∣ u)`), the exact count
   of residues `r ∈ [0, d)` with `d ∣ r(2m - u r)` in `ℤ` equals `rho m d`, and on any interval
   `[a, b]` with `u * b ≤ 2 * m`,
   `|#{v ∈ [a, b] : d ∣ v(2m - u v)} - |[a, b]| · gSieve m d| ≤ rho m d`.
-/

namespace GoldbachAcademic.Ch7BTwoFormCRT

/-! ## Section 7B.1: Multiplicative Two-Form Sieve Functions `ρ`, `g`, `h`, `J` -/

/-- Number of forbidden residue classes modulo a prime `p` for `v(2m - u v)`:
`1` when `p ∣ 2m`, and `2` when `p ∤ 2m`. -/
def rhoFactor (m p : ℕ) : ℕ :=
  if p ∣ 2 * m then 1 else 2

/-- Multiplicative extension of `rhoFactor` to squarefree moduli via `primeFactors`. -/
def rho (m d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, rhoFactor m p

/-- Local sieve density `g(d) = ρ(d) / d`. -/
noncomputable def gSieve (m d : ℕ) : ℝ :=
  (rho m d : ℝ) / (d : ℝ)

/-- Dual Selberg weight `h(d) = ∏_{p ∣ d} ρ(p) / (p - ρ(p))`. -/
noncomputable def hSieve (m d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((rhoFactor m p : ℝ) / ((p : ℝ) - (rhoFactor m p : ℝ)))

/-- Squarefree positive integers up to `z`. -/
def sqfreeUpTo (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

/-- Total Selberg denominator `J(z) = ∑_{1 ≤ d ≤ z, squarefree} h(d)`. -/
noncomputable def J_selberg (m z : ℕ) : ℝ :=
  ∑ d ∈ sqfreeUpTo z, hSieve m d

/-- Real-valued Möbius sign `(-1)^ω(d)` on squarefree integers (`0` otherwise). -/
noncomputable def muSqfree (d : ℕ) : ℝ :=
  if Squarefree d then (-1 : ℝ) ^ d.primeFactors.card else 0

/-- Because `2 ∣ 2 * m`, every prime `p` (including `p = 2`) satisfies `1 ≤ p - rhoFactor m p`. -/
theorem rhoFactor_bounds {m p : ℕ} (hp : p.Prime) :
    1 ≤ rhoFactor m p ∧ rhoFactor m p ≤ 2 ∧ (1 : ℝ) ≤ (p : ℝ) - (rhoFactor m p : ℝ) := by
  unfold rhoFactor
  by_cases hdvd : p ∣ 2 * m
  · simp only [hdvd, ↓reduceIte]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact ⟨le_rfl, by norm_num, by norm_num; linarith⟩
  · simp only [hdvd, ↓reduceIte]
    have hp_ne2 : p ≠ 2 := fun h2 => hdvd (h2 ▸ dvd_mul_right 2 m)
    have hp3_nat : 3 ≤ p := by have := hp.two_le; omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3_nat
    exact ⟨by norm_num, le_rfl, by norm_num; linarith⟩

theorem rho_pos (m d : ℕ) : 1 ≤ rho m d := by
  unfold rho
  exact Finset.one_le_prod (fun p hp => (rhoFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1)

theorem hSieve_pos (m d : ℕ) : 0 < hSieve m d := by
  unfold hSieve
  apply Finset.prod_pos
  intro p hp
  rcases rhoFactor_bounds (m := m) (Nat.prime_of_mem_primeFactors hp) with ⟨h1, _, hsub⟩
  have hnum : (0 : ℝ) < (rhoFactor m p : ℝ) := by exact_mod_cast (by omega : 0 < rhoFactor m p)
  have hden : (0 : ℝ) < (p : ℝ) - (rhoFactor m p : ℝ) := by linarith
  exact div_pos hnum hden

theorem gSieve_pos {m d : ℕ} (hd : 1 ≤ d) : 0 < gSieve m d := by
  unfold gSieve
  have h1 : (0 : ℝ) < (rho m d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (rho_pos m d))
  have h2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact div_pos h1 h2

@[simp] theorem rho_one (m : ℕ) : rho m 1 = 1 := by
  unfold rho; simp

@[simp] theorem hSieve_one (m : ℕ) : hSieve m 1 = 1 := by
  unfold hSieve; simp

@[simp] theorem gSieve_one (m : ℕ) : gSieve m 1 = 1 := by
  unfold gSieve; simp

theorem one_mem_sqfreeUpTo {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sqfreeUpTo z := by
  unfold sqfreeUpTo
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩

theorem J_selberg_ge_one {m z : ℕ} (hz : 1 ≤ z) : 1 ≤ J_selberg m z := by
  unfold J_selberg
  have h_le := Finset.single_le_sum (f := hSieve m)
    (fun d _ => le_of_lt (hSieve_pos m d)) (one_mem_sqfreeUpTo hz)
  rwa [hSieve_one] at h_le

/-! ## Section 7B.2: Prime-Factor Set Identities, Multiplicativity, and Squarefree Möbius Inversion -/

theorem primeFactors_mul_eq_union {d1 d2 : ℕ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    (d1 * d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, mul_ne_zero_iff]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Or.inl ⟨hp, h1, hd1⟩
    · exact Or.inr ⟨hp, h2, hd2⟩
  · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
    · exact ⟨hp, dvd_mul_of_dvd_left h1 d2, hd1, hd2⟩
    · exact ⟨hp, dvd_mul_of_dvd_right h2 d1, hd1, hd2⟩

theorem disjoint_primeFactors_of_coprime {d1 d2 : ℕ} (hcop : Nat.Coprime d1 d2) :
    Disjoint d1.primeFactors d2.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Nat.mem_primeFactors.mp hp1 with ⟨hp, hd1, _⟩
  rcases Nat.mem_primeFactors.mp hp2 with ⟨_, hd2, _⟩
  have hd_gcd : p ∣ Nat.gcd d1 d2 := Nat.dvd_gcd hd1 hd2
  rw [hcop.gcd_eq_one] at hd_gcd
  exact hp.not_dvd_one hd_gcd

theorem rho_mul_of_coprime (m : ℕ) {d1 d2 : ℕ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hcop : Nat.Coprime d1 d2) :
    rho m (d1 * d2) = rho m d1 * rho m d2 := by
  unfold rho
  rw [primeFactors_mul_eq_union hd1 hd2, Finset.prod_union (disjoint_primeFactors_of_coprime hcop)]

theorem hSieve_mul_of_coprime (m : ℕ) {d1 d2 : ℕ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hcop : Nat.Coprime d1 d2) :
    hSieve m (d1 * d2) = hSieve m d1 * hSieve m d2 := by
  unfold hSieve
  rw [primeFactors_mul_eq_union hd1 hd2, Finset.prod_union (disjoint_primeFactors_of_coprime hcop)]

theorem gSieve_mul_of_coprime (m : ℕ) {d1 d2 : ℕ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hcop : Nat.Coprime d1 d2) :
    gSieve m (d1 * d2) = gSieve m d1 * gSieve m d2 := by
  unfold gSieve
  rw [rho_mul_of_coprime m hd1 hd2 hcop]
  push_cast
  ring

theorem primeFactors_lcm_eq_union {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  have hlcm_ne : Nat.lcm d e ≠ 0 := mt Nat.lcm_eq_zero_iff.mp (by tauto)
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hdvd_mul : p ∣ d * e := dvd_trans hdvd (Nat.lcm_dvd_mul d e)
    rcases hp.dvd_mul.mp hdvd_mul with h1 | h2
    · exact Or.inl ⟨hp, h1, hd⟩
    · exact Or.inr ⟨hp, h2, he⟩
  · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
    · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left d e), hlcm_ne⟩
    · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right d e), hlcm_ne⟩

theorem primeFactors_gcd_eq_inter {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.gcd d e).primeFactors = d.primeFactors ∩ e.primeFactors := by
  have hgcd_ne : Nat.gcd d e ≠ 0 :=
    Nat.ne_of_gt (Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hd))
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hp, ⟨h1, h2⟩, _⟩
    exact ⟨⟨hp, h1, hd⟩, ⟨hp, h2, he⟩⟩
  · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
    exact ⟨hp, ⟨h1, h2⟩, hgcd_ne⟩

/-- **Theorem 7B.1 (LCM–GCD Multiplicativity for `ρ` and `gSieve`):** -/
theorem rho_and_gSieve_lcm_gcd (m : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    rho m (Nat.lcm d e) * rho m (Nat.gcd d e) = rho m d * rho m e ∧
    rho m (Nat.lcm d e) ≤ rho m d * rho m e ∧
    gSieve m (Nat.lcm d e) * gSieve m (Nat.gcd d e) = gSieve m d * gSieve m e := by
  have h_rho : rho m (Nat.lcm d e) * rho m (Nat.gcd d e) = rho m d * rho m e := by
    unfold rho
    rw [primeFactors_lcm_eq_union hd he, primeFactors_gcd_eq_inter hd he]
    exact Finset.prod_union_inter
  have h_le : rho m (Nat.lcm d e) ≤ rho m d * rho m e := by
    rw [← h_rho]
    exact Nat.le_mul_of_pos_right _ (rho_pos m (Nat.gcd d e))
  refine ⟨h_rho, h_le, ?_⟩
  unfold gSieve
  have h_num : (rho m (Nat.lcm d e) : ℝ) * (rho m (Nat.gcd d e) : ℝ) =
      (rho m d : ℝ) * (rho m e : ℝ) := by exact_mod_cast h_rho
  have h_den_nat : Nat.lcm d e * Nat.gcd d e = d * e := by
    rw [mul_comm, Nat.gcd_mul_lcm]
  have h_den : (Nat.lcm d e : ℝ) * (Nat.gcd d e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast h_den_nat
  have hlcm_ne : (Nat.lcm d e : ℝ) ≠ 0 := by
    exact_mod_cast (mt Nat.lcm_eq_zero_iff.mp (by tauto) : Nat.lcm d e ≠ 0)
  have hgcd_ne : (Nat.gcd d e : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hd)) : Nat.gcd d e ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast he
  rw [div_mul_div_comm, div_mul_div_comm, h_num, h_den]

/-- Helper: Any divisor of a squarefree positive integer `n` is squarefree and belongs to `n.divisors`. -/
theorem squarefree_of_dvd_of_squarefree {r n : ℕ} (hr : r ∣ n) (hn : Squarefree n) :
    Squarefree r :=
  hn.squarefree_of_dvd hr

/-- Helper: Splitting `n.divisors` when `n = p * k` with `p.Prime` and `¬ (p ∣ k)` (`k ≠ 0`). -/
theorem divisors_prime_mul_split {p k : ℕ} (hp : p.Prime) (hk_ne0 : k ≠ 0) (hnot_dvd : ¬ (p ∣ k)) :
    (p * k).divisors = k.divisors ∪ k.divisors.image (p * ·) ∧
      Disjoint k.divisors (k.divisors.image (p * ·)) := by
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot_dvd
  have hpk_ne0 : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk_ne0
  refine ⟨?_, ?_⟩
  · ext r
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hr_dvd, _⟩
      by_cases hpr : p ∣ r
      · rcases hpr with ⟨r', rfl⟩
        have hr'_dvd : r' ∣ k := (Nat.mul_dvd_mul_iff_left hp.pos).mp hr_dvd
        exact Or.inr ⟨r', ⟨hr'_dvd, hk_ne0⟩, rfl⟩
      · have hcop_pr : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr hpr).symm
        have hr_dvd_k : r ∣ k := hcop_pr.dvd_of_dvd_mul_left hr_dvd
        exact Or.inl ⟨hr_dvd_k, hk_ne0⟩
    · rintro (⟨hr_k, _⟩ | ⟨r', ⟨hr'_k, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hr_k p, hpk_ne0⟩
      · exact ⟨Nat.mul_dvd_mul_left p hr'_k, hpk_ne0⟩
  · rw [Finset.disjoint_left]
    intro r hr_k hr_img
    rcases Finset.mem_image.mp hr_img with ⟨r', _, rfl⟩
    exact hnot_dvd (dvd_trans (dvd_mul_right p r') (Nat.mem_divisors.mp hr_k).1)

/-- **Theorem 7B.2 (Local Selberg Inversion & Squarefree Möbius Orthogonality):**
For every squarefree `n ≥ 1`:
1. `1 / gSieve m n = ∑ r ∈ n.divisors, 1 / hSieve m r`;
2. `∑ r ∈ n.divisors, muSqfree r = (if n = 1 then 1 else 0)`. -/
theorem squarefree_selberg_inversion_and_moebius (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n → Squarefree n →
      ((1 : ℝ) / gSieve m n = ∑ r ∈ n.divisors, (1 : ℝ) / hSieve m r) ∧
      (∑ r ∈ n.divisors, muSqfree r = if n = 1 then 1 else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 hsq
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have hdiv1 : (1 : ℕ).divisors = {1} := rfl
      rw [hdiv1, Finset.sum_singleton, Finset.sum_singleton, gSieve_one, hSieve_one]
      unfold muSqfree
      simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_eq1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set k := n / p
      have hpk : p * k = n := Nat.mul_div_cancel' hp_dvd
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · exfalso; rw [hk0, mul_zero] at hpk; omega
        · exact Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := Nat.div_lt_self (by omega) hp.one_lt
      have hsq_k : Squarefree k := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpk]⟩
      have hnot_dvd_pk : ¬ (p ∣ k) := by
        intro hpk_dvd
        rcases hpk_dvd with ⟨t, ht⟩
        have hpp : p * p ∣ n := ⟨t, by rw [← hpk, ht]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot_dvd_pk
      rcases ih k hk_lt hk1 hsq_k with ⟨ih_inv, ih_mu⟩
      rcases divisors_prime_mul_split hp (by omega) hnot_dvd_pk with ⟨h_div_eq, h_disj⟩
      rw [hpk] at h_div_eq
      have hp_pf : p.primeFactors = {p} := hp.primeFactors
      -- Part 1: 1 / gSieve m n = ∑ r ∈ n.divisors, 1 / hSieve m r
      have h_part1 : (1 : ℝ) / gSieve m n = ∑ r ∈ n.divisors, (1 : ℝ) / hSieve m r := by
        rw [h_div_eq, Finset.sum_union h_disj,
          Finset.sum_image (fun x _ y _ h => Nat.mul_left_cancel hp.pos h)]
        have h_img_sum :
            ∑ r' ∈ k.divisors, (1 : ℝ) / hSieve m (p * r') =
              ((1 : ℝ) / hSieve m p) * ∑ r' ∈ k.divisors, (1 : ℝ) / hSieve m r' := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r' hr'
          have hr'_dvd : r' ∣ k := (Nat.mem_divisors.mp hr').1
          have hr'_ne0 : r' ≠ 0 := fun h0 => by
            rw [h0] at hr'_dvd; exact (by omega : k ≠ 0) (zero_dvd_iff.mp hr'_dvd)
          have hcop_pr' : Nat.Coprime p r' := hcop.coprime_dvd_right hr'_dvd
          rw [hSieve_mul_of_coprime m hp.ne_zero hr'_ne0 hcop_pr']
          ring
        rw [h_img_sum, ← ih_inv]
        have hg_split : gSieve m n = gSieve m p * gSieve m k := by
          rw [← hpk]
          exact gSieve_mul_of_coprime m hp.ne_zero (by omega) hcop
        have h1_plus_h : 1 + (1 : ℝ) / hSieve m p = (1 : ℝ) / gSieve m p := by
          unfold hSieve gSieve rho
          rw [hp_pf, Finset.prod_singleton, Finset.prod_singleton]
          rcases rhoFactor_bounds (m := m) hp with ⟨hr1, _, hsub⟩
          have hr_ne0 : (rhoFactor m p : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : rhoFactor m p ≠ 0)
          have hsub_ne0 : (p : ℝ) - (rhoFactor m p : ℝ) ≠ 0 := by linarith
          field_simp
          ring
        calc (1 : ℝ) / gSieve m n
            = ((1 : ℝ) / gSieve m p) * ((1 : ℝ) / gSieve m k) := by rw [hg_split]; ring
          _ = (1 + (1 : ℝ) / hSieve m p) * ((1 : ℝ) / gSieve m k) := by rw [h1_plus_h]
          _ = (1 : ℝ) / gSieve m k + (1 : ℝ) / hSieve m p * ((1 : ℝ) / gSieve m k) := by ring
      -- Part 2: ∑ r ∈ n.divisors, muSqfree r = 0
      have h_part2 : ∑ r ∈ n.divisors, muSqfree r = if n = 1 then 1 else 0 := by
        simp only [hn_eq1, ↓reduceIte]
        rw [h_div_eq, Finset.sum_union h_disj,
          Finset.sum_image (fun x _ y _ h => Nat.mul_left_cancel hp.pos h)]
        have h_mu_img :
            ∑ r' ∈ k.divisors, muSqfree (p * r') = - ∑ r' ∈ k.divisors, muSqfree r' := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro r' hr'
          have hr'_dvd : r' ∣ k := (Nat.mem_divisors.mp hr').1
          have hr'_ne0 : r' ≠ 0 := fun h0 => by
            rw [h0] at hr'_dvd; exact (by omega : k ≠ 0) (zero_dvd_iff.mp hr'_dvd)
          have hsq_r' : Squarefree r' := hsq_k.squarefree_of_dvd hr'_dvd
          have hcop_pr' : Nat.Coprime p r' := hcop.coprime_dvd_right hr'_dvd
          have hsq_pr' : Squarefree (p * r') :=
            hsq.squarefree_of_dvd (hpk ▸ Nat.mul_dvd_mul_left p hr'_dvd)
          unfold muSqfree
          simp only [hsq_pr', hsq_r', ↓reduceIte]
          rw [primeFactors_mul_eq_union hp.ne_zero hr'_ne0,
            Finset.card_union_of_disjoint (disjoint_primeFactors_of_coprime hcop_pr'),
            hp_pf, Finset.card_singleton, pow_add, pow_one]
          ring
        rw [h_mu_img]
        ring
      exact ⟨h_part1, h_part2⟩

/-! ## Section 7B.3: Two-Linear-Form CRT Residue Count and Interval Remainder Bound -/

/-- Integer-valued periodic divisibility predicate `(d : ℤ) ∣ v * (2m - u * v)`. -/
def badModPred (m u d v : ℕ) : Prop :=
  (d : ℤ) ∣ (v : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (v : ℤ))

instance (m u d v : ℕ) : Decidable (badModPred m u d v) := by
  unfold badModPred
  infer_instance

/-- Count of forbidden residues in `[0, d)`. -/
def rhoMod (m u d : ℕ) : ℕ :=
  ((Finset.range d).filter (badModPred m u d)).card

/-- Equivalence between natural divisibility `d ∣ v * (2m - u * v)` and `badModPred m u d v`
whenever `u * v ≤ 2 * m`. -/
theorem dvd_two_form_iff_badModPred {m u d v : ℕ} (huv : u * v ≤ 2 * m) :
    d ∣ v * (2 * m - u * v) ↔ badModPred m u d v := by
  unfold badModPred
  rw [← Int.ofNat_dvd]
  push_cast [Nat.cast_sub huv]
  rfl

/-- Periodicity of `badModPred m u d` under `v ↦ v % d` (`0 < d`). -/
theorem badModPred_mod_iff {m u d : ℕ} (_hd : 0 < d) (v : ℕ) :
    badModPred m u d v ↔ badModPred m u d (v % d) := by
  unfold badModPred
  have h_decomp : (v : ℤ) = (d : ℤ) * ((v / d : ℕ) : ℤ) + ((v % d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod v d).symm
  set qz : ℤ := ((v / d : ℕ) : ℤ)
  set rz : ℤ := ((v % d : ℕ) : ℤ)
  have h_diff :
      (v : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (v : ℤ)) -
        rz * ((2 * m : ℤ) - (u : ℤ) * rz) =
        (d : ℤ) * (qz * ((2 * m : ℤ) - (u : ℤ) * ((v : ℤ) + rz))) := by
    rw [h_decomp]; ring
  constructor
  · intro h1
    have h_mul : (d : ℤ) ∣ (d : ℤ) * (qz * ((2 * m : ℤ) - (u : ℤ) * ((v : ℤ) + rz))) :=
      dvd_mul_right _ _
    have h2 := dvd_sub h1 h_mul
    have h_eq :
        (v : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (v : ℤ)) -
          (d : ℤ) * (qz * ((2 * m : ℤ) - (u : ℤ) * ((v : ℤ) + rz))) =
          rz * ((2 * m : ℤ) - (u : ℤ) * rz) := by
      linarith
    rwa [h_eq] at h2
  · intro h2
    have h_mul : (d : ℤ) ∣ (d : ℤ) * (qz * ((2 * m : ℤ) - (u : ℤ) * ((v : ℤ) + rz))) :=
      dvd_mul_right _ _
    have h1 := dvd_add h2 h_mul
    have h_eq :
        rz * ((2 * m : ℤ) - (u : ℤ) * rz) +
          (d : ℤ) * (qz * ((2 * m : ℤ) - (u : ℤ) * ((v : ℤ) + rz))) =
          (v : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (v : ℤ)) := by
      linarith
    rwa [h_eq] at h1

/-- CRT multiplicativity of `rhoMod m u` on coprime positive moduli. -/
theorem rhoMod_mul_of_coprime (m u : ℕ) {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hcop : Nat.Coprime d1 d2) :
    rhoMod m u (d1 * d2) = rhoMod m u d1 * rhoMod m u d2 := by
  unfold rhoMod
  set S12 := (Finset.range (d1 * d2)).filter (badModPred m u (d1 * d2))
  set S1 := (Finset.range d1).filter (badModPred m u d1)
  set S2 := (Finset.range d2).filter (badModPred m u d2)
  rw [← Finset.card_product]
  have h_le1 : S12.card ≤ (S1 ×ˢ S2).card := by
    apply Finset.card_le_card_of_injOn (fun r => (r % d1, r % d2))
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hbad⟩
      unfold badModPred at hbad
      have hd1_z : (d1 : ℤ) ∣ (r : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) :=
        dvd_trans ⟨(d2 : ℤ), by push_cast; ring⟩ hbad
      have hd2_z : (d2 : ℤ) ∣ (r : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) :=
        dvd_trans ⟨(d1 : ℤ), by push_cast; ring⟩ hbad
      have hb1 : badModPred m u d1 (r % d1) := (badModPred_mod_iff hd1 r).mp hd1_z
      have hb2 : badModPred m u d2 (r % d2) := (badModPred_mod_iff hd2 r).mp hd2_z
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd1), hb1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd2), hb2⟩⟩
    · intro r1 hr1 r2 hr2 heq
      have hlt1 : r1 < d1 * d2 := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have hlt2 : r2 < d1 * d2 := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      rcases Prod.mk.inj heq with ⟨hm1, hm2⟩
      by_contra hne
      rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
      · have hd1_sub : d1 ∣ (r2 - r1) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hm1
        have hd2_sub : d2 ∣ (r2 - r1) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hm2
        have h12_sub : d1 * d2 ∣ (r2 - r1) := hcop.mul_dvd_of_dvd_of_dvd hd1_sub hd2_sub
        have hle : d1 * d2 ≤ r2 - r1 := Nat.le_of_dvd (by omega) h12_sub
        omega
      · exact hne rfl
      · have hd1_sub : d1 ∣ (r1 - r2) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hm1.symm
        have hd2_sub : d2 ∣ (r1 - r2) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hm2.symm
        have h12_sub : d1 * d2 ∣ (r1 - r2) := hcop.mul_dvd_of_dvd_of_dvd hd1_sub hd2_sub
        have hle : d1 * d2 ≤ r1 - r2 := Nat.le_of_dvd (by omega) h12_sub
        omega
  have h_le2 : (S1 ×ˢ S2).card ≤ S12.card := by
    apply Finset.card_le_card_of_injOn
      (fun ab => (Nat.chineseRemainder hcop ab.1 ab.2).val % (d1 * d2))
    · intro ab hab
      rcases ab with ⟨r1, r2⟩
      rcases Finset.mem_product.mp hab with ⟨hr1, hr2⟩
      rcases Finset.mem_filter.mp hr1 with ⟨hr1_rng, hb1⟩
      rcases Finset.mem_filter.mp hr2 with ⟨hr2_rng, hb2⟩
      have hr1_lt : r1 < d1 := Finset.mem_range.mp hr1_rng
      have hr2_lt : r2 < d2 := Finset.mem_range.mp hr2_rng
      set crt := Nat.chineseRemainder hcop r1 r2
      set r := crt.val % (d1 * d2)
      have hr_mod1 : r % d1 = r1 := by
        have h1 : r % d1 = crt.val % d1 := Nat.mod_mod_of_dvd crt.val (dvd_mul_right d1 d2)
        have h2 : crt.val % d1 = r1 % d1 := crt.prop.1
        rw [h1, h2, Nat.mod_eq_of_lt hr1_lt]
      have hr_mod2 : r % d2 = r2 := by
        have h1 : r % d2 = crt.val % d2 := Nat.mod_mod_of_dvd crt.val (dvd_mul_left d2 d1)
        have h2 : crt.val % d2 = r2 % d2 := crt.prop.2
        rw [h1, h2, Nat.mod_eq_of_lt hr2_lt]
      have hbad1 : badModPred m u d1 r := (badModPred_mod_iff hd1 r).mpr (hr_mod1.symm ▸ hb1)
      have hbad2 : badModPred m u d2 r := (badModPred_mod_iff hd2 r).mpr (hr_mod2.symm ▸ hb2)
      unfold badModPred at hbad1 hbad2
      set Xz : ℤ := (r : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (r : ℤ))
      have h_nat1 : d1 ∣ Xz.natAbs := Int.ofNat_dvd_left.mp hbad1
      have h_nat2 : d2 ∣ Xz.natAbs := Int.ofNat_dvd_left.mp hbad2
      have h_nat12 : d1 * d2 ∣ Xz.natAbs := hcop.mul_dvd_of_dvd_of_dvd h_nat1 h_nat2
      have hbad12 : badModPred m u (d1 * d2) r := Int.ofNat_dvd_left.mpr h_nat12
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd1 hd2)), hbad12⟩
    · intro ab1 hab1 ab2 hab2 heq
      rcases ab1 with ⟨a1, b1⟩
      rcases ab2 with ⟨a2, b2⟩
      dsimp at heq
      have ha1_lt : a1 < d1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab1).1).1
      have hb1_lt : b1 < d2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab1).2).1
      have ha2_lt : a2 < d1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab2).1).1
      have hb2_lt : b2 < d2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hab2).2).1
      have h_m1 : ((Nat.chineseRemainder hcop a1 b1).val % (d1 * d2)) % d1 = a1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d1 d2),
          (Nat.chineseRemainder hcop a1 b1).prop.1, Nat.mod_eq_of_lt ha1_lt]
      have h_m2 : ((Nat.chineseRemainder hcop a2 b2).val % (d1 * d2)) % d1 = a2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d1 d2),
          (Nat.chineseRemainder hcop a2 b2).prop.1, Nat.mod_eq_of_lt ha2_lt]
      have h_n1 : ((Nat.chineseRemainder hcop a1 b1).val % (d1 * d2)) % d2 = b1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d2 d1),
          (Nat.chineseRemainder hcop a1 b1).prop.2, Nat.mod_eq_of_lt hb1_lt]
      have h_n2 : ((Nat.chineseRemainder hcop a2 b2).val % (d1 * d2)) % d2 = b2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d2 d1),
          (Nat.chineseRemainder hcop a2 b2).prop.2, Nat.mod_eq_of_lt hb2_lt]
      have ha_eq : a1 = a2 := by rw [← h_m1, ← h_m2, heq]
      have hb_eq : b1 = b2 := by rw [← h_n1, ← h_n2, heq]
      rw [ha_eq, hb_eq]
  exact le_antisymm h_le1 h_le2

/-- Exact evaluation of `rhoMod m u p` on a prime `p` not dividing `u`. -/
theorem rhoMod_prime (m u : ℕ) {p : ℕ} (hp : p.Prime) (hnot_u : ¬ (p ∣ u)) :
    rhoMod m u p = rhoFactor m p := by
  have hcop_pu : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hnot_u
  unfold rhoMod rhoFactor
  by_cases hdvd_2m : p ∣ 2 * m
  · simp only [hdvd_2m, ↓reduceIte]
    have h_eq : (Finset.range p).filter (badModPred m u p) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_lt, hbad⟩
        unfold badModPred at hbad
        have h_nat : p ∣ ((r : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (r : ℤ))).natAbs :=
          Int.ofNat_dvd_left.mp hbad
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h_nat
        rcases hp.dvd_mul.mp h_nat with hpr | hp_diff
        · exact Nat.eq_zero_of_dvd_of_lt hpr hr_lt
        · have hz_diff : (p : ℤ) ∣ ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) :=
            Int.ofNat_dvd_left.mpr hp_diff
          have hz_2m : (p : ℤ) ∣ (2 * m : ℤ) := Int.ofNat_dvd.mpr hdvd_2m
          have hz_ur : (p : ℤ) ∣ (u : ℤ) * (r : ℤ) := by
            have h1 := dvd_sub hz_2m hz_diff
            have h_alg : (2 * m : ℤ) - ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) = (u : ℤ) * (r : ℤ) := by
              ring
            rwa [h_alg] at h1
          have h_ur_nat : p ∣ u * r := Int.ofNat_dvd.mp (by exact_mod_cast hz_ur)
          have hpr : p ∣ r := hcop_pu.dvd_of_dvd_mul_left h_ur_nat
          exact Nat.eq_zero_of_dvd_of_lt hpr hr_lt
      · rintro rfl
        exact ⟨hp.pos, by unfold badModPred; simp⟩
    rw [h_eq, Finset.card_singleton]
  · simp only [hdvd_2m, ↓reduceIte]
    -- Map f(r) = (u * r) % p is injective on range p, hence surjective onto range p
    set f : ℕ → ℕ := fun r => (u * r) % p
    have hf_inj : Set.InjOn f (Finset.range p) := by
      intro r1 hr1 r2 hr2 heq
      have h1 : r1 < p := Finset.mem_range.mp hr1
      have h2 : r2 < p := Finset.mem_range.mp hr2
      by_contra hne
      rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
      · have hd : p ∣ (u * r2 - u * r1) :=
          (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left u (le_of_lt hlt))).mp heq
        rw [← Nat.mul_sub_left_distrib] at hd
        have hpr : p ∣ (r2 - r1) := hcop_pu.dvd_of_dvd_mul_left hd
        have hle : p ≤ r2 - r1 := Nat.le_of_dvd (by omega) hpr
        omega
      · exact hne rfl
      · have hd : p ∣ (u * r1 - u * r2) :=
          (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left u (le_of_lt hgt))).mp heq.symm
        rw [← Nat.mul_sub_left_distrib] at hd
        have hpr : p ∣ (r1 - r2) := hcop_pu.dvd_of_dvd_mul_left hd
        have hle : p ≤ r1 - r2 := Nat.le_of_dvd (by omega) hpr
        omega
    have hf_sub : (Finset.range p).image f ⊆ Finset.range p := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hf_card : ((Finset.range p).image f).card = (Finset.range p).card :=
      Finset.card_image_of_injOn hf_inj
    have hf_img_eq : (Finset.range p).image f = Finset.range p :=
      Finset.eq_of_subset_of_card_le hf_sub (le_of_eq hf_card.symm)
    have h_target_mem : (2 * m) % p ∈ (Finset.range p).image f := by
      rw [hf_img_eq]
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    rcases Finset.mem_image.mp h_target_mem with ⟨r0, hr0_rng, hr0_eq⟩
    have hr0_lt : r0 < p := Finset.mem_range.mp hr0_rng
    have hr0_ne0 : r0 ≠ 0 := by
      intro h0
      have hf0 : f r0 = 0 := by
        dsimp [f]; rw [h0, mul_zero, Nat.zero_mod]
      rw [hf0] at hr0_eq
      exact hdvd_2m (Nat.dvd_of_mod_eq_zero hr0_eq.symm)
    -- Helper: (p : ℤ) ∣ (2m - u * r) ↔ (u * r) % p = (2 * m) % p
    have h_lin_iff : ∀ r : ℕ,
        (p : ℤ) ∣ ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) ↔ (u * r) % p = (2 * m) % p := by
      intro r
      have hA : (2 * m : ℤ) = (p : ℤ) * (((2 * m) / p : ℕ) : ℤ) + (((2 * m) % p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (2 * m) p).symm
      have hB : (u : ℤ) * (r : ℤ) = (p : ℤ) * (((u * r) / p : ℕ) : ℤ) + (((u * r) % p : ℕ) : ℤ) := by
        have h1 : ((u * r : ℕ) : ℤ) = (p : ℤ) * (((u * r) / p : ℕ) : ℤ) + (((u * r) % p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (u * r) p).symm
        push_cast at h1
        exact h1
      have hA_lt : (2 * m) % p < p := Nat.mod_lt _ hp.pos
      have hB_lt : (u * r) % p < p := Nat.mod_lt _ hp.pos
      constructor
      · intro hd
        have h_rem_dvd : (p : ℤ) ∣ ((((2 * m) % p : ℕ) : ℤ) - (((u * r) % p : ℕ) : ℤ)) := by
          have h_q : (p : ℤ) ∣ (p : ℤ) * ((((2 * m) / p : ℕ) : ℤ) - (((u * r) / p : ℕ) : ℤ)) :=
            dvd_mul_right _ _
          have h_sub := dvd_sub hd h_q
          have h_alg :
              ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) -
                (p : ℤ) * ((((2 * m) / p : ℕ) : ℤ) - (((u * r) / p : ℕ) : ℤ)) =
                ((((2 * m) % p : ℕ) : ℤ) - (((u * r) % p : ℕ) : ℤ)) := by
            rw [hA, hB]; ring
          rwa [h_alg] at h_sub
        have h_nat : p ∣ ((((2 * m) % p : ℕ) : ℤ) - (((u * r) % p : ℕ) : ℤ)).natAbs :=
          Int.ofNat_dvd_left.mp h_rem_dvd
        have h_lt_abs : ((((2 * m) % p : ℕ) : ℤ) - (((u * r) % p : ℕ) : ℤ)).natAbs < p := by
          omega
        have h_z : ((((2 * m) % p : ℕ) : ℤ) - (((u * r) % p : ℕ) : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt h_nat h_lt_abs
        omega
      · intro heq
        refine ⟨(((2 * m) / p : ℕ) : ℤ) - (((u * r) / p : ℕ) : ℤ), ?_⟩
        rw [hA, hB, heq]
        ring
    have h_set2 : (Finset.range p).filter (badModPred m u p) = {0, r0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_lt, hbad⟩
        unfold badModPred at hbad
        have h_nat : p ∣ ((r : ℤ) * ((2 * m : ℤ) - (u : ℤ) * (r : ℤ))).natAbs :=
          Int.ofNat_dvd_left.mp hbad
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h_nat
        rcases hp.dvd_mul.mp h_nat with hpr | hp_diff
        · exact Or.inl (Nat.eq_zero_of_dvd_of_lt hpr hr_lt)
        · have hz_diff : (p : ℤ) ∣ ((2 * m : ℤ) - (u : ℤ) * (r : ℤ)) :=
            Int.ofNat_dvd_left.mpr hp_diff
          have h_mod_eq : f r = (2 * m) % p := (h_lin_iff r).mp hz_diff
          have hr_eq_r0 : r = r0 :=
            hf_inj (Finset.mem_range.mpr hr_lt) hr0_rng (h_mod_eq.trans hr0_eq.symm)
          exact Or.inr hr_eq_r0
      · rintro (rfl | hr_eq)
        · exact ⟨hp.pos, by unfold badModPred; simp⟩
        · rw [hr_eq]
          refine ⟨hr0_lt, ?_⟩
          unfold badModPred
          exact dvd_mul_of_dvd_right ((h_lin_iff r0).mpr hr0_eq) (r0 : ℤ)
    rw [h_set2, Finset.card_pair hr0_ne0.symm]

/-- **Theorem 7B.3 (Exact Two-Form CRT Residue Count on Squarefree Moduli):**
For every squarefree `d ≥ 1` whose prime factors do not divide `u`, `rhoMod m u d = rho m d`. -/
theorem rhoMod_eq_rho_of_squarefree (m u : ℕ) :
    ∀ d : ℕ, 1 ≤ d → Squarefree d → (∀ p ∈ d.primeFactors, ¬ (p ∣ u)) →
      rhoMod m u d = rho m d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hsq h_not_u
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      unfold rhoMod
      have h_r1 : (Finset.range 1).filter (badModPred m u 1) = {0} := by
        ext r
        simp [badModPred]
      rw [h_r1, Finset.card_singleton, rho_one]
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd_eq1
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      set k := d / p
      have hpk : p * k = d := Nat.mul_div_cancel' hp_dvd
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · exfalso; rw [hk0, mul_zero] at hpk; omega
        · exact Nat.pos_of_ne_zero hk0
      have hk_lt : k < d := Nat.div_lt_self (by omega) hp.one_lt
      have hsq_k : Squarefree k := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpk]⟩
      have hnot_pk : ¬ (p ∣ k) := by
        intro hpk_dvd
        rcases hpk_dvd with ⟨t, ht⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by rw [← hpk, ht]; ring⟩))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot_pk
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hk_not_u : ∀ q ∈ k.primeFactors, ¬ (q ∣ u) := by
        intro q hq
        rcases Nat.mem_primeFactors.mp hq with ⟨hq_p, hq_k, _⟩
        exact h_not_u q (Nat.mem_primeFactors.mpr ⟨hq_p, hpk ▸ dvd_mul_of_dvd_right hq_k p, by omega⟩)
      rw [← hpk, rhoMod_mul_of_coprime m u hp.pos hk1 hcop,
        rho_mul_of_coprime m hp.ne_zero (Nat.ne_of_gt hk1) hcop,
        rhoMod_prime m u hp (h_not_u p hp_mem),
        ih k hk_lt hk1 hsq_k hk_not_u]
      unfold rho
      rw [hp.primeFactors, Finset.prod_singleton]

/-- Helper: `(a + (r + d - a % d) % d) % d = r` for `r < d` (`0 < d`). -/
theorem add_shift_mod_eq {a r d : ℕ} (hd : 0 < d) (hr : r < d) :
    (a + (r + d - a % d) % d) % d = r := by
  have ha_lt : a % d < d := Nat.mod_lt a hd
  calc (a + (r + d - a % d) % d) % d
      = (a % d + ((r + d - a % d) % d) % d) % d := Nat.add_mod _ _ _
    _ = ((a % d) % d + ((r + d - a % d) % d)) % d := by
          rw [Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]
    _ = (a % d + (r + d - a % d)) % d := (Nat.add_mod (a % d) (r + d - a % d) d).symm
    _ = (r + d) % d := by congr 1; omega
    _ = r % d := Nat.add_mod_right r d
    _ = r := Nat.mod_eq_of_lt hr

/-- Helper: Exact residue count on any complete block `[a, a + d)` (`0 < d`). -/
theorem card_Ico_add_period_badModPred (m u a : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Ico a (a + d)).filter (badModPred m u d)).card = rhoMod m u d := by
  unfold rhoMod
  set S_ico := (Finset.Ico a (a + d)).filter (badModPred m u d)
  set S_rng := (Finset.range d).filter (badModPred m u d)
  have h_le1 : S_ico.card ≤ S_rng.card := by
    apply Finset.card_le_card_of_injOn (fun v => v % d)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hbad⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt v hd),
        (badModPred_mod_iff hd v).mp hbad⟩
    · intro v1 hv1 v2 hv2 heq
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hv1).1 with ⟨ha1, hb1⟩
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hv2).1 with ⟨ha2, hb2⟩
      by_contra hne
      rcases lt_trichotomy v1 v2 with hlt | rfl | hgt
      · have hdvd : d ∣ (v2 - v1) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp heq
        have hle : d ≤ v2 - v1 := Nat.le_of_dvd (by omega) hdvd
        omega
      · exact hne rfl
      · have hdvd : d ∣ (v1 - v2) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp heq.symm
        have hle : d ≤ v1 - v2 := Nat.le_of_dvd (by omega) hdvd
        omega
  have h_le2 : S_rng.card ≤ S_ico.card := by
    apply Finset.card_le_card_of_injOn (fun r => a + (r + d - a % d) % d)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_rng, hbad⟩
      have hr_lt : r < d := Finset.mem_range.mp hr_rng
      have hsh_lt : (r + d - a % d) % d < d := Nat.mod_lt _ hd
      have h_mod : (a + (r + d - a % d) % d) % d = r := add_shift_mod_eq hd hr_lt
      have hbad_v : badModPred m u d (a + (r + d - a % d) % d) :=
        (badModPred_mod_iff hd (a + (r + d - a % d) % d)).mpr (h_mod.symm ▸ hbad)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right a _, Nat.add_lt_add_left hsh_lt a⟩, hbad_v⟩
    · intro r1 hr1 r2 hr2 heq
      dsimp at heq
      have hr1_lt : r1 < d := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have hr2_lt : r2 < d := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      have hm1 := add_shift_mod_eq (a := a) hd hr1_lt
      have hm2 := add_shift_mod_eq (a := a) hd hr2_lt
      rw [← hm1, ← hm2, heq]
  exact le_antisymm h_le1 h_le2

/-- Helper: On any interval `Ico a (a + L)` (`0 < d`), the periodic hit count differs from
`L * (rhoMod m u d / d)` by at most `rhoMod m u d`. -/
theorem card_Ico_badModPred_approx (m u : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ L a : ℕ,
      |(((Finset.Ico a (a + L)).filter (badModPred m u d)).card : ℝ) -
        (L : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ))| ≤ (rhoMod m u d : ℝ) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro a
    by_cases hLd : L < d
    · set c := ((Finset.Ico a (a + L)).filter (badModPred m u d)).card
      have hc_le : c ≤ rhoMod m u d := by
        unfold rhoMod
        apply Finset.card_le_card_of_injOn (fun v => v % d)
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, hbad⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt v hd),
            (badModPred_mod_iff hd v).mp hbad⟩
        · intro v1 hv1 v2 hv2 heq
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hv1).1 with ⟨ha1, hb1⟩
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hv2).1 with ⟨ha2, hb2⟩
          by_contra hne
          rcases lt_trichotomy v1 v2 with hlt | rfl | hgt
          · have hdvd : d ∣ (v2 - v1) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp heq
            have hle : d ≤ v2 - v1 := Nat.le_of_dvd (by omega) hdvd
            omega
          · exact hne rfl
          · have hdvd : d ∣ (v1 - v2) := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp heq.symm
            have hle : d ≤ v1 - v2 := Nat.le_of_dvd (by omega) hdvd
            omega
      have hc_r : (0 : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ (rhoMod m u d : ℝ) :=
        ⟨Nat.cast_nonneg c, by exact_mod_cast hc_le⟩
      have hLd_r : (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hLd)
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hmain_le : (L : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ)) ≤ (rhoMod m u d : ℝ) := by
        have h1 : (L : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos_r).mpr hLd_r
        have h_eq : (L : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ)) =
            ((L : ℝ) / (d : ℝ)) * (rhoMod m u d : ℝ) := by ring
        rw [h_eq]
        have hr_nn : (0 : ℝ) ≤ (rhoMod m u d : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmain_nn : (0 : ℝ) ≤ (L : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ)) := by positivity
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hd_le_L : d ≤ L := Nat.le_of_not_lt hLd
      have h_union :
          Finset.Ico a (a + L) =
            Finset.Ico a (a + d) ∪ Finset.Ico (a + d) ((a + d) + (L - d)) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      have h_disj :
          Disjoint (Finset.Ico a (a + d)) (Finset.Ico (a + d) ((a + d) + (L - d))) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_Ico.mp hv1).2
        have h2 := (Finset.mem_Ico.mp hv2).1
        omega
      have h_filt_union :
          (Finset.Ico a (a + L)).filter (badModPred m u d) =
            (Finset.Ico a (a + d)).filter (badModPred m u d) ∪
              (Finset.Ico (a + d) ((a + d) + (L - d))).filter (badModPred m u d) := by
        rw [h_union, Finset.filter_union]
      have h_filt_disj :
          Disjoint
            ((Finset.Ico a (a + d)).filter (badModPred m u d))
            ((Finset.Ico (a + d) ((a + d) + (L - d))).filter (badModPred m u d)) :=
        h_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h_card_split :
          ((Finset.Ico a (a + L)).filter (badModPred m u d)).card =
            rhoMod m u d +
              ((Finset.Ico (a + d) ((a + d) + (L - d))).filter (badModPred m u d)).card := by
        rw [h_filt_union, Finset.card_union_of_disjoint h_filt_disj,
          card_Ico_add_period_badModPred m u a hd]
      have hd_ne_r : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hL_sub : (L : ℝ) = (d : ℝ) + ((L - d : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hd_le_L]; ring
      have h_cancel :
          (((Finset.Ico a (a + L)).filter (badModPred m u d)).card : ℝ) -
              (L : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ)) =
            (((Finset.Ico (a + d) ((a + d) + (L - d))).filter (badModPred m u d)).card : ℝ) -
              ((L - d : ℕ) : ℝ) * ((rhoMod m u d : ℝ) / (d : ℝ)) := by
        rw [h_card_split, hL_sub]
        push_cast
        field_simp
        ring
      rw [h_cancel]
      exact ih (L - d) (by omega) (a + d)

/-- **Theorem 7B.4 (Two-Linear-Form Interval Sieve Count with Explicit Remainder `≤ ρ(d)`):**
For any interval `Finset.Icc a b` with `∀ v ∈ Icc a b, u * v ≤ 2 * m` and any squarefree `d ≥ 1`
whose prime factors do not divide `u`,
`|#{v ∈ Icc a b : d ∣ v * (2m - u * v)} - (Icc a b).card · gSieve m d| ≤ rho m d`. -/
theorem interval_two_form_count_approx
    (m u a b d : ℕ)
    (hd1 : 1 ≤ d) (hsq : Squarefree d)
    (h_not_u : ∀ p ∈ d.primeFactors, ¬ (p ∣ u))
    (h_in_range : ∀ v ∈ Finset.Icc a b, u * v ≤ 2 * m) :
    |(((Finset.Icc a b).filter (fun v => d ∣ v * (2 * m - u * v))).card : ℝ) -
      ((Finset.Icc a b).card : ℝ) * gSieve m d| ≤ (rho m d : ℝ) := by
  have h_filt_eq :
      (Finset.Icc a b).filter (fun v => d ∣ v * (2 * m - u * v)) =
        (Finset.Icc a b).filter (badModPred m u d) := by
    apply Finset.filter_congr
    intro v hv
    exact dvd_two_form_iff_badModPred (h_in_range v hv)
  rw [h_filt_eq]
  by_cases hab : a ≤ b
  · set L := b + 1 - a
    have h_ico : Finset.Icc a b = Finset.Ico a (a + L) := by
      ext v
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have h_card_L : (Finset.Ico a (a + L)).card = L := by simp
    rw [h_ico, h_card_L]
    unfold gSieve
    rw [← rhoMod_eq_rho_of_squarefree m u d hd1 hsq h_not_u]
    exact card_Ico_badModPred_approx m u (by omega : 0 < d) L a
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty]
    simp

end GoldbachAcademic.Ch7BTwoFormCRT

end
