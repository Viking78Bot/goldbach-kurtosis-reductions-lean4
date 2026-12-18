module

public import Mathlib
public import GoldbachKurtosisReductions.Ch7B_TwoFormCRT
public import GoldbachKurtosisReductions.Ch7C_SelbergDiagonalization

@[expose] public section

/-!
# Chapter 7D: Radical Grouping of Harmonic Squares and Elementary Lower Bound on `J(z)`

Bounds `J_selberg m z` from below without Mertens' theorem or PNT:
1. Elementary harmonic inequality `log(M + 1) ≤ ∑_{1 ≤ a ≤ M} 1/a`.
2. Grouping `(∑_{a ≤ M} 1/a)² = ∑_{a, b ≤ M} 1/(a b)` by radical `d = rad(a b) ≤ a b ≤ M² ≤ z`
   (`d ∈ sqfreeUpTo z`), bounding each radical fiber by `∏_{p ∣ d} (2p - 1)/(p - 1)²`.
3. Inductive local-factor replacement in the truncated sum `∑_{d ≤ z, sqfree}`:
   - `p ∤ 2m`: `(2p - 1)/(p - 1)² ≤ 2/(p - 2) = h(p)` (multiplier `1`);
   - `p ∣ 2m`: `1 + (2p - 1)/(p - 1)² = (p / (p - 1)) · (1 + h(p))` and `1 ≤ p / (p - 1)` on boundary
     terms `p · d' > z` (multiplier `p / (p - 1)`).
4. Exact totient-ratio product `(2m : ℝ) / φ(2m) = ∏_{p ∣ 2m} p / (p - 1)` (`1 ≤ m`), yielding:
   `J_selberg m z ≥ (φ(2m) / (2m)) · (log(M + 1))²`.
-/

namespace GoldbachAcademic.Ch7DRadicalHarmonicLowerBound

open GoldbachAcademic.Ch7BTwoFormCRT
open GoldbachAcademic.Ch7CSelbergDiagonalization

/-! ## Section 7D.1: Harmonic Lower Bound `log(M + 1) ≤ ∑_{1 ≤ a ≤ M} 1/a` -/

/-- Elementary logarithmic lower bound on the finite harmonic sum. -/
theorem log_succ_le_harmonic_sum (M : ℕ) :
    Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
  induction M with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty]
    simp
  | succ k ih =>
    have h_ins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [h_ins, Finset.sum_insert h_not]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hk2_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 2)
    have h_step :
        Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      have h_le := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have h_alg : ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rwa [h_alg] at h_le
    linarith

/-! ## Section 7D.2: Radical `rad(n)`, Prime-Power Extraction, and Totient Ratio Formula -/

/-- Radical of `n`: product of distinct prime factors of `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Product of any finite set of primes is `≥ 1`, squarefree, and has `primeFactors = S`. -/
theorem prod_primes_finset_props (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 ≤ (∏ p ∈ S, p) ∧ Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨le_rfl, squarefree_one, by simp⟩
  | @insert q T hq_not ih =>
    have hq_p : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_p : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rcases ih hT_p with ⟨h1_T, hsq_T, hpf_T⟩
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hq_p (hT_p p hp)).mpr (fun heq => hq_not (heq ▸ hp))
    rw [Finset.prod_insert hq_not]
    have hsq_ins : Squarefree (q * ∏ p ∈ T, p) :=
      (muSqfree_mul_of_coprime hq_p.ne_zero (by omega) hq_p.squarefree hsq_T hcop).1
    have hpf_ins : (q * ∏ p ∈ T, p).primeFactors = insert q T := by
      rw [primeFactors_mul_eq_union hq_p.ne_zero (by omega), hq_p.primeFactors, hpf_T]
      ext x
      simp [Finset.mem_insert]
    exact ⟨Nat.mul_pos hq_p.pos h1_T, hsq_ins, hpf_ins⟩

theorem rad_dvd_self {n : ℕ} (hn : 1 ≤ n) : rad n ∣ n := by
  unfold rad
  have h_sub : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ n) → (∏ p ∈ S, p) ∣ n := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert q T hq_not ih =>
      intro hST
      have hq := hST q (Finset.mem_insert_self q T)
      have hT : ∀ p ∈ T, p.Prime ∧ p ∣ n := fun p hp => hST p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes hq.1 (hT p hp).1).mpr (fun heq => hq_not (heq ▸ hp))
      rw [Finset.prod_insert hq_not]
      exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ih hT)
  apply h_sub
  intro p hp
  have _ := hn
  exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

theorem rad_props {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ rad n ∧ rad n ≤ n ∧ Squarefree (rad n) ∧ (rad n).primeFactors = n.primeFactors := by
  rcases prod_primes_finset_props n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) with ⟨h1, hsq, hpf⟩
  exact ⟨h1, Nat.le_of_dvd (by omega) (rad_dvd_self hn), hsq, hpf⟩

/-- Elementary extraction of the maximal power `p^e` dividing `n ≥ 1` (`e ≤ n`). -/
theorem extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e n' : ℕ, e ≤ n ∧ 1 ≤ n' ∧ ¬ (p ∣ n') ∧ n = p ^ e * n' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hpn : p ∣ n
    · set k := n / p
      have hpk : p * k = n := Nat.mul_div_cancel' hpn
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · exfalso; rw [hk0, mul_zero] at hpk; omega
        · exact Nat.pos_of_ne_zero hk0
      have hk_lt : k < n := Nat.div_lt_self (by omega) hp.one_lt
      rcases ih k hk_lt hk1 with ⟨e0, n', he0_le, hn'1, hnot_p, hk_eq⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hk_add1_le_n : k + 1 ≤ n := by nlinarith
      refine ⟨e0 + 1, n', by omega, hn'1, hnot_p, ?_⟩
      calc n = p * k := hpk.symm
        _ = p * (p ^ e0 * n') := by rw [hk_eq]
        _ = p ^ (e0 + 1) * n' := by rw [pow_succ']; ring
    · exact ⟨0, n, Nat.zero_le n, hn1, hpn, by simp⟩

/-- Uniqueness of `(e, n')` in `n = p^e * n'` with `¬ (p ∣ n')`. -/
theorem extract_prime_pow_unique {p e1 n1 e2 n2 : ℕ} (hp : p.Prime)
    (h1 : ¬ (p ∣ n1)) (h2 : ¬ (p ∣ n2)) (heq : p ^ e1 * n1 = p ^ e2 * n2) :
    e1 = e2 ∧ n1 = n2 := by
  have he_eq : e1 = e2 := by
    by_contra hne
    rcases lt_trichotomy e1 e2 with hlt | rfl | hgt
    · have h_split : e2 = e1 + (e2 - e1) := by omega
      rw [h_split, pow_add, mul_assoc] at heq
      have h_canc : n1 = p ^ (e2 - e1) * n2 :=
        Nat.mul_left_cancel (Nat.pow_pos hp.pos) heq
      have h_pos : 1 ≤ e2 - e1 := by omega
      have h_sub1 : e2 - e1 = 1 + (e2 - e1 - 1) := by omega
      rw [h_sub1, pow_add, pow_one, mul_assoc] at h_canc
      exact h1 ⟨p ^ (e2 - e1 - 1) * n2, h_canc⟩
    · exact hne rfl
    · have h_split : e1 = e2 + (e1 - e2) := by omega
      rw [h_split, pow_add, mul_assoc] at heq
      have h_canc : p ^ (e1 - e2) * n1 = n2 :=
        Nat.mul_left_cancel (Nat.pow_pos hp.pos) heq
      have h_sub1 : e1 - e2 = 1 + (e1 - e2 - 1) := by omega
      rw [h_sub1, pow_add, pow_one, mul_assoc] at h_canc
      exact h2 ⟨p ^ (e1 - e2 - 1) * n1, h_canc.symm⟩
  subst he_eq
  exact ⟨rfl, Nat.mul_left_cancel (Nat.pow_pos hp.pos) heq⟩

/-- **Theorem 7D.2 (Exact Totient Ratio Formula):**
For every `n ≥ 1`, `(n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)`. -/
theorem totient_ratio_eq_prod_primeFactors :
    ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / (Nat.totient n : ℝ) =
        ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hn_eq1 : n = 1
    · subst hn_eq1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_eq1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      rcases extract_prime_pow hp n hn1 with ⟨e, n', _, hn'1, hnot_p, hn_eq⟩
      have he_pos : 1 ≤ e := by
        by_cases he0 : e = 0
        · exfalso; rw [he0, pow_zero, one_mul] at hn_eq; exact hnot_p (hn_eq ▸ hp_dvd)
        · exact Nat.pos_of_ne_zero he0
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hn'_lt : n' < n := by
        rw [hn_eq]; nlinarith
      have hcop_pn' : Nat.Coprime p n' := hp.coprime_iff_not_dvd.mpr hnot_p
      have hcop_pen' : Nat.Coprime (p ^ e) n' := hcop_pn'.pow_left e
      have htot_eq : Nat.totient n = (p ^ (e - 1) * (p - 1)) * Nat.totient n' := by
        rw [hn_eq, Nat.totient_mul hcop_pen', Nat.totient_prime_pow hp he_pos]
      have hpf_pe : (p ^ e).primeFactors = {p} := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hq_pe, _⟩
          have hq_p : q ∣ p := hq.dvd_of_dvd_pow hq_pe
          rcases (Nat.dvd_prime hp).mp hq_p with h1 | heq
          · exact absurd h1 hq.ne_one
          · exact heq
        · rintro rfl
          exact ⟨hp, dvd_pow_self p (by omega), Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
      have hnot_mem : p ∉ n'.primeFactors := by
        intro hmem
        exact hnot_p (Nat.dvd_of_mem_primeFactors hmem)
      have hpf_n : n.primeFactors = insert p n'.primeFactors := by
        rw [hn_eq, primeFactors_mul_eq_union (Nat.ne_of_gt (Nat.pow_pos hp.pos)) (by omega), hpf_pe]
        ext q
        simp [Finset.mem_insert]
      rw [hpf_n, Finset.prod_insert hnot_mem, ← ih n' hn'_lt hn'1, htot_eq]
      have h_pe_split : p ^ e = p ^ (e - 1) * p := by
        have h1 : e = (e - 1) + 1 := by omega
        nth_rw 1 [h1]
        rw [pow_succ]
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hp_sub1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
      have htot_n'_pos : (0 : ℝ) < (Nat.totient n' : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < n'))
      have hpe1_pos : (0 : ℝ) < ((p ^ (e - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pow_pos hp.pos (n := e - 1))
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hn_cast : (n : ℝ) = ((p ^ (e - 1) : ℕ) : ℝ) * (p : ℝ) * (n' : ℝ) := by
        have h1 : n = p ^ (e - 1) * p * n' := by rw [← h_pe_split, ← hn_eq]
        rw [h1]; push_cast; ring
      rw [hn_cast]
      push_cast
      rw [hp_sub1_cast]
      have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have htot_ne : (Nat.totient n' : ℝ) ≠ 0 := ne_of_gt htot_n'_pos
      have hpe1_ne : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp

/-! ## Section 7D.3: Radical Fiber Bound `W_M(d) ≤ ∏_{p ∣ d} (2p - 1) / (p - 1)²` -/

/-- Local harmonic-square prime factor `A(p) = (2p - 1) / (p - 1)²`. -/
noncomputable def localA (p : ℕ) : ℝ :=
  (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2

/-- Sum of `1 / (a b)` over pairs `(a, b) ∈ [1, M]²` with `rad(a b) = d`. -/
noncomputable def radFiber (M d : ℕ) : ℝ :=
  ∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => rad (ab.1 * ab.2) = d),
    (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))

theorem localA_pos {p : ℕ} (hp : p.Prime) : 0 < localA p := by
  unfold localA
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : 0 < 2 * (p : ℝ) - 1 := by linarith
  have h2 : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact div_pos h1 h2

/-- Finite geometric-square tail bound: for prime `p ≥ 2`,
`∑_{(e1, e2) ∈ ([0, M]² \ {(0, 0)})} 1 / p^(e1 + e2) ≤ (2p - 1) / (p - 1)²`. -/
theorem prime_geometric_pair_sum_le_localA {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ ee ∈ (Finset.Icc 0 M ×ˢ Finset.Icc 0 M).erase (0, 0),
      (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2)) ≤ localA p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  -- First bound S_1 = ∑_{e = 0}^M (1 / p)^e ≤ p / (p - 1)
  have h_geom : ∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have h_tel :
        (1 - (1 : ℝ) / (p : ℝ)) * (∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e)) =
          1 - (1 : ℝ) / ((p : ℝ) ^ (M + 1)) := by
      induction M with
      | zero =>
        have h0 : Finset.Icc 0 0 = {0} := rfl
        rw [h0, Finset.sum_singleton]
        simp
      | succ k ih =>
        have h_ins : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h_not : k + 1 ∉ Finset.Icc 0 k := by simp only [Finset.mem_Icc]; omega
        rw [h_ins, Finset.sum_insert h_not, mul_add, ih]
        have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
        have hpk_ne : (p : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hp_ne
        have hpk2 : (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ (k + 1) * (p : ℝ) := pow_succ _ _
        rw [hpk2]
        field_simp
        ring
    have h_le1 : (1 - (1 : ℝ) / (p : ℝ)) * (∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e)) ≤ 1 := by
      rw [h_tel]
      have : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ (M + 1)) := by positivity
      linarith
    have h_factor_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      linarith
    have h_div : ∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) :=
      (le_div_iff₀ h_factor_pos).mpr (by rwa [mul_comm] at h_le1)
    have h_alg : (1 : ℝ) / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hsub_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp_sub_pos
      field_simp
    rwa [h_alg] at h_div
  -- Relate erased product sum to S_1^2 - 1
  set P_all := Finset.Icc 0 M ×ˢ Finset.Icc 0 M
  have h00_mem : ((0 : ℕ), (0 : ℕ)) ∈ P_all :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
  have h_erased :
      (∑ ee ∈ P_all.erase (0, 0), (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2))) + 1 =
        ∑ ee ∈ P_all, (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2)) := by
    have h_add := Finset.sum_erase_add P_all (fun ee : ℕ × ℕ => (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2))) h00_mem
    simpa using h_add
  have h_prod_sq :
      ∑ ee ∈ P_all, (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2)) =
        (∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e)) ^ 2 := by
    dsimp [P_all]
    rw [Finset.sum_product, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e2 _
    rw [pow_add]
    ring
  have hS_nn : 0 ≤ ∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h_sq_le :
      (∑ e ∈ Finset.Icc 0 M, (1 : ℝ) / ((p : ℝ) ^ e)) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ hS_nn h_geom 2
  have h_loc_eq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = localA p := by
    unfold localA
    have hsub_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp_sub_pos
    field_simp
    ring
  linarith

/-- **Theorem 7D.3 (Radical Fiber Upper Bound):**
For every `M : ℕ` and every squarefree `d ≥ 1`, `radFiber M d ≤ ∏ p ∈ d.primeFactors, localA p`. -/
theorem radFiber_le_prod_localA (M : ℕ) :
    ∀ d : ℕ, 1 ≤ d → Squarefree d →
      radFiber M d ≤ ∏ p ∈ d.primeFactors, localA p := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hsq
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hpf1 : (1 : ℕ).primeFactors = ∅ := by simp
      rw [hpf1, Finset.prod_empty]
      unfold radFiber
      -- Any (a, b) ∈ [1, M]² with rad(a * b) = 1 must satisfy a * b = 1, hence (a, b) = (1, 1)
      set F1 := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => rad (ab.1 * ab.2) = 1)
      have hF1_sub : F1 ⊆ {(1, 1)} := by
        intro ab hab
        rcases Finset.mem_filter.mp hab with ⟨hab_p, hrad1⟩
        rcases Finset.mem_product.mp hab_p with ⟨ha_icc, hb_icc⟩
        have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp ha_icc).1
        have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hb_icc).1
        have hab1 : 1 ≤ ab.1 * ab.2 := Nat.mul_pos ha1 hb1
        have hpf_ab : (ab.1 * ab.2).primeFactors = ∅ := by
          rw [← (rad_props hab1).2.2.2, hrad1]
          simp
        have hab_eq1 : ab.1 * ab.2 = 1 := by
          by_contra hne1
          set q := (ab.1 * ab.2).minFac
          have hq : q.Prime := Nat.minFac_prime hne1
          have hq_mem : q ∈ (ab.1 * ab.2).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq, Nat.minFac_dvd _, by omega⟩
          rw [hpf_ab] at hq_mem
          exact Finset.notMem_empty q hq_mem
        have ha_eq1 : ab.1 = 1 := by nlinarith
        have hb_eq1 : ab.2 = 1 := by nlinarith
        rw [Finset.mem_singleton]
        ext <;> [exact ha_eq1; exact hb_eq1]
      calc ∑ ab ∈ F1, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))
          ≤ ∑ ab ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hF1_sub (fun _ _ _ => by positivity)
        _ = 1 := by simp
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd_eq1
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      set d' := d / p
      have hpd' : p * d' = d := Nat.mul_div_cancel' hp_dvd
      have hd'1 : 1 ≤ d' := by
        by_cases hk0 : d' = 0
        · exfalso; rw [hk0, mul_zero] at hpd'; omega
        · exact Nat.pos_of_ne_zero hk0
      have hd'_lt : d' < d := Nat.div_lt_self (by omega) hp.one_lt
      have hsq_d' : Squarefree d' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpd']⟩
      have hnot_pd' : ¬ (p ∣ d') := by
        intro h_dvd
        rcases h_dvd with ⟨t, ht⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by rw [← hpd', ht]; ring⟩))
      have hnot_mem_d' : p ∉ d'.primeFactors := fun hm => hnot_pd' (Nat.dvd_of_mem_primeFactors hm)
      have hpf_d : d.primeFactors = insert p d'.primeFactors := by
        rw [← hpd', primeFactors_mul_eq_union hp.ne_zero (by omega), hp.primeFactors]
        ext q; simp [Finset.mem_insert]
      rw [hpf_d, Finset.prod_insert hnot_mem_d']
      -- Define choice functions expP, remP for x ≥ 1
      let expP : ℕ → ℕ := fun x =>
        if hx : 1 ≤ x then Classical.choose (extract_prime_pow hp x hx) else 0
      let remP : ℕ → ℕ := fun x =>
        if hx : 1 ≤ x then Classical.choose (Classical.choose_spec (extract_prime_pow hp x hx)) else 1
      have h_decomp_x : ∀ x : ℕ, 1 ≤ x →
          expP x ≤ x ∧ 1 ≤ remP x ∧ ¬ (p ∣ remP x) ∧ x = p ^ (expP x) * remP x := by
        intro x hx
        dsimp [expP, remP]
        simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec (Classical.choose_spec (extract_prime_pow hp x hx))
      set F_d := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => rad (ab.1 * ab.2) = d)
      set F_d' := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => rad (ab.1 * ab.2) = d')
      set E_set := (Finset.Icc 0 M ×ˢ Finset.Icc 0 M).erase (0, 0)
      let phi : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
        fun ab => ((expP ab.1, expP ab.2), (remP ab.1, remP ab.2))
      have h_maps : ∀ ab ∈ F_d, phi ab ∈ E_set ×ˢ F_d' := by
        intro ab hab
        rcases Finset.mem_filter.mp hab with ⟨hab_p, hrad_d⟩
        rcases Finset.mem_product.mp hab_p with ⟨ha_icc, hb_icc⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haM⟩
        rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, hbM⟩
        rcases h_decomp_x ab.1 ha1 with ⟨he1_le, ha'1, hnot_a', ha_eq⟩
        rcases h_decomp_x ab.2 hb1 with ⟨he2_le, hb'1, hnot_b', hb_eq⟩
        have ha'_le : remP ab.1 ≤ M := by
          have : remP ab.1 ≤ ab.1 := by
            conv_rhs => rw [ha_eq]
            exact Nat.le_mul_of_pos_left (remP ab.1) (Nat.pow_pos hp.pos)
          exact le_trans this haM
        have hb'_le : remP ab.2 ≤ M := by
          have : remP ab.2 ≤ ab.2 := by
            conv_rhs => rw [hb_eq]
            exact Nat.le_mul_of_pos_left (remP ab.2) (Nat.pow_pos hp.pos)
          exact le_trans this hbM
        have hee_ne00 : (expP ab.1, expP ab.2) ≠ (0, 0) := by
          intro h00
          rcases Prod.mk.inj h00 with ⟨he1_0, he2_0⟩
          have hp_rad : p ∣ ab.1 * ab.2 :=
            dvd_trans ⟨d', hpd'.symm⟩ (hrad_d ▸ rad_dvd_self (Nat.mul_pos ha1 hb1))
          have hab_eq : ab.1 * ab.2 = remP ab.1 * remP ab.2 := by
            calc ab.1 * ab.2 = (p ^ expP ab.1 * remP ab.1) * (p ^ expP ab.2 * remP ab.2) := by
                  rw [← ha_eq, ← hb_eq]
              _ = remP ab.1 * remP ab.2 := by rw [he1_0, he2_0]; simp
          rw [hab_eq] at hp_rad
          rcases hp.dvd_mul.mp hp_rad with h1 | h2
          · exact hnot_a' h1
          · exact hnot_b' h2
        -- Check rad (remP ab.1 * remP ab.2) = d'
        have h_rad_rem : rad (remP ab.1 * remP ab.2) = d' := by
          have h_ab_prod :
              ab.1 * ab.2 = p ^ (expP ab.1 + expP ab.2) * (remP ab.1 * remP ab.2) := by
            calc ab.1 * ab.2 = (p ^ expP ab.1 * remP ab.1) * (p ^ expP ab.2 * remP ab.2) := by
                  rw [← ha_eq, ← hb_eq]
              _ = p ^ (expP ab.1 + expP ab.2) * (remP ab.1 * remP ab.2) := by rw [pow_add]; ring
          have he_sum_pos : 1 ≤ expP ab.1 + expP ab.2 := by
            by_contra h0
            have : expP ab.1 = 0 ∧ expP ab.2 = 0 := by omega
            exact hee_ne00 (Prod.ext this.1 this.2)
          have hpf_pe : (p ^ (expP ab.1 + expP ab.2)).primeFactors = {p} := by
            ext q; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
            constructor
            · rintro ⟨hq, hq_pe, _⟩
              rcases (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_pe) with h1 | heq
              · exact absurd h1 hq.ne_one
              · exact heq
            · rintro rfl
              exact ⟨hp, dvd_pow_self p (by omega), Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
          have hnot_p_rem : ¬ (p ∣ remP ab.1 * remP ab.2) := by
            intro hd_rem
            rcases hp.dvd_mul.mp hd_rem with h1 | h2
            · exact hnot_a' h1
            · exact hnot_b' h2
          have hnot_mem_rem : p ∉ (remP ab.1 * remP ab.2).primeFactors :=
            fun hm => hnot_p_rem (Nat.dvd_of_mem_primeFactors hm)
          have hpf_ab_eq :
              (ab.1 * ab.2).primeFactors = insert p (remP ab.1 * remP ab.2).primeFactors := by
            rw [h_ab_prod, primeFactors_mul_eq_union
              (Nat.ne_of_gt (Nat.pow_pos hp.pos)) (Nat.ne_of_gt (Nat.mul_pos ha'1 hb'1)), hpf_pe]
            ext q; simp [Finset.mem_insert]
          have hpf_eq_d : (ab.1 * ab.2).primeFactors = d.primeFactors := by
            rw [← (rad_props (Nat.mul_pos ha1 hb1)).2.2.2, hrad_d]
          have h_ins_eq :
              insert p (remP ab.1 * remP ab.2).primeFactors = insert p d'.primeFactors := by
            rw [← hpf_ab_eq, hpf_eq_d, hpf_d]
          have hpf_rem_eq : (remP ab.1 * remP ab.2).primeFactors = d'.primeFactors := by
            have h1 : (insert p (remP ab.1 * remP ab.2).primeFactors).erase p =
                (insert p d'.primeFactors).erase p := by rw [h_ins_eq]
            rwa [Finset.erase_insert hnot_mem_rem, Finset.erase_insert hnot_mem_d'] at h1
          unfold rad
          rw [hpf_rem_eq]
          -- Show ∏ q ∈ d'.primeFactors, q = d' because d' ≥ 1 is squarefree!
          have hd'_rad : rad d' = d' := by
            -- rad d' ∣ d' and since Squarefree d', d' ∣ rad d'!
            have h_dvd1 : rad d' ∣ d' := rad_dvd_self hd'1
            -- Prove d' = rad d' via primeFactors equality on squarefree numbers:
            -- Actually simpler: every prime factor q of d' / rad d' would divide d' and hence rad d',
            -- forcing q^2 ∣ d', contradicting Squarefree d'!
            set q_rem := d' / rad d'
            have h_mul_q : rad d' * q_rem = d' := Nat.mul_div_cancel' h_dvd1
            have hq_eq1 : q_rem = 1 := by
              by_contra hne1
              by_cases hq0 : q_rem = 0
              · rw [hq0, mul_zero] at h_mul_q; omega
              · set r := q_rem.minFac
                have hr : r.Prime := Nat.minFac_prime hne1
                have hr_q : r ∣ q_rem := Nat.minFac_dvd q_rem
                have hr_d' : r ∣ d' := h_mul_q ▸ dvd_mul_of_dvd_right hr_q (rad d')
                have hr_mem : r ∈ (rad d').primeFactors := by
                  rw [(rad_props hd'1).2.2.2]
                  exact Nat.mem_primeFactors.mpr ⟨hr, hr_d', by omega⟩
                have hr_rad : r ∣ rad d' := Nat.dvd_of_mem_primeFactors hr_mem
                have hrr_d' : r * r ∣ d' := h_mul_q ▸ Nat.mul_dvd_mul hr_rad hr_q
                exact hr.ne_one (Nat.isUnit_iff.mp (hsq_d' r hrr_d'))
            rw [hq_eq1, mul_one] at h_mul_q
            exact h_mul_q
          exact hd'_rad
        dsimp [phi]
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨hee_ne00,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans he1_le haM⟩,
              Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans he2_le hbM⟩⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha'1, ha'_le⟩,
              Finset.mem_Icc.mpr ⟨hb'1, hb'_le⟩⟩, h_rad_rem⟩
      have h_phi_inj : Set.InjOn phi F_d := by
        intro ab1 hab1 ab2 hab2 heq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hab1).1 with ⟨ha1_i, hb1_i⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hab2).1 with ⟨ha2_i, hb2_i⟩
        have ha1_eq := (h_decomp_x ab1.1 (Finset.mem_Icc.mp ha1_i).1).2.2.2
        have hb1_eq := (h_decomp_x ab1.2 (Finset.mem_Icc.mp hb1_i).1).2.2.2
        have ha2_eq := (h_decomp_x ab2.1 (Finset.mem_Icc.mp ha2_i).1).2.2.2
        have hb2_eq := (h_decomp_x ab2.2 (Finset.mem_Icc.mp hb2_i).1).2.2.2
        dsimp [phi] at heq
        rcases Prod.mk.inj heq with ⟨hee, hrem⟩
        rcases Prod.mk.inj hee with ⟨he1, he2⟩
        rcases Prod.mk.inj hrem with ⟨hr1, hr2⟩
        ext
        · rw [ha1_eq, ha2_eq, he1, hr1]
        · rw [hb1_eq, hb2_eq, he2, hr2]
      have h_term_eq :
          ∀ ab ∈ F_d,
            (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
              ((1 : ℝ) / ((p : ℝ) ^ ((phi ab).1.1 + (phi ab).1.2))) *
                ((1 : ℝ) / (((phi ab).2.1 : ℝ) * ((phi ab).2.2 : ℝ))) := by
        intro ab hab
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hab).1 with ⟨ha_i, hb_i⟩
        have ha_eq := (h_decomp_x ab.1 (Finset.mem_Icc.mp ha_i).1).2.2.2
        have hb_eq := (h_decomp_x ab.2 (Finset.mem_Icc.mp hb_i).1).2.2.2
        dsimp [phi]
        conv_lhs => rw [ha_eq, hb_eq]
        push_cast
        rw [pow_add]
        ring
      have h_img_sub : F_d.image phi ⊆ E_set ×ˢ F_d' := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨ab, hab, rfl⟩
        exact h_maps ab hab
      have h_sum_phi :
          radFiber M d ≤
            (∑ ee ∈ E_set, (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2))) * radFiber M d' := by
        unfold radFiber
        change (∑ ab ∈ F_d, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))) ≤
          (∑ ee ∈ E_set, (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2))) *
            (∑ a'b' ∈ F_d', (1 : ℝ) / ((a'b'.1 : ℝ) * (a'b'.2 : ℝ)))
        rw [Finset.sum_congr rfl h_term_eq]
        rw [← Finset.sum_image (f := fun y : (ℕ × ℕ) × (ℕ × ℕ) =>
          ((1 : ℝ) / ((p : ℝ) ^ (y.1.1 + y.1.2))) * ((1 : ℝ) / ((y.2.1 : ℝ) * (y.2.2 : ℝ)))) h_phi_inj]
        calc ∑ y ∈ F_d.image phi,
              ((1 : ℝ) / ((p : ℝ) ^ (y.1.1 + y.1.2))) * ((1 : ℝ) / ((y.2.1 : ℝ) * (y.2.2 : ℝ)))
            ≤ ∑ y ∈ E_set ×ˢ F_d',
              ((1 : ℝ) / ((p : ℝ) ^ (y.1.1 + y.1.2))) * ((1 : ℝ) / ((y.2.1 : ℝ) * (y.2.2 : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun _ _ _ => by positivity)
          _ = (∑ ee ∈ E_set, (1 : ℝ) / ((p : ℝ) ^ (ee.1 + ee.2))) *
              (∑ a'b' ∈ F_d', (1 : ℝ) / ((a'b'.1 : ℝ) * (a'b'.2 : ℝ))) := by
              rw [Finset.sum_product, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro ee _
              rw [Finset.mul_sum]
      have h_e_bound := prime_geometric_pair_sum_le_localA hp M
      have h_d'_bound := ih d' hd'_lt hd'1 hsq_d'
      have h_rf_nn : 0 ≤ radFiber M d' := by
        unfold radFiber; exact Finset.sum_nonneg (fun _ _ => by positivity)
      have h_loc_nn : 0 ≤ localA p := le_of_lt (localA_pos hp)
      exact le_trans h_sum_phi (mul_le_mul h_e_bound h_d'_bound h_rf_nn h_loc_nn)

/-! ## Section 7D.4: Truncated Local Factor Replacement and Final Lower Bound on `J(z)` -/

/-- Hybrid multiplicative weight on squarefree `d`: uses `localA q` for `q ∈ S` and
`h(q)` (`rhoFactor m q / (q - rhoFactor m q)`) for `q ∉ S`. -/
noncomputable def hybridWeight (m : ℕ) (S : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors,
    (if q ∈ S then localA q else (rhoFactor m q : ℝ) / ((q : ℝ) - (rhoFactor m q : ℝ)))

theorem hybridWeight_nonneg (m : ℕ) (S : Finset ℕ) (d : ℕ) :
    0 ≤ hybridWeight m S d := by
  unfold hybridWeight
  apply Finset.prod_nonneg
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hqS : q ∈ S
  · simp only [hqS, ↓reduceIte]
    exact le_of_lt (localA_pos hqp)
  · simp only [hqS, ↓reduceIte]
    rcases rhoFactor_bounds (m := m) hqp with ⟨h1, _, hsub⟩
    have hnum : (0 : ℝ) ≤ (rhoFactor m q : ℝ) := Nat.cast_nonneg _
    have hden : (0 : ℝ) < (q : ℝ) - (rhoFactor m q : ℝ) := by linarith
    exact div_nonneg hnum (le_of_lt hden)

theorem hybridWeight_empty (m d : ℕ) :
    hybridWeight m ∅ d = hSieve m d := by
  unfold hybridWeight hSieve
  apply Finset.prod_congr rfl
  intro q _
  simp

/-- Local comparison at a single prime `p`:
- if `p ∤ 2m`, `localA p ≤ 2 / (p - 2)`;
- if `p ∣ 2m`, `1 + localA p = (p / (p - 1)) * (1 + 1 / (p - 1))` and `1 ≤ p / (p - 1)`. -/
theorem localA_vs_hFactor (m : ℕ) {p : ℕ} (hp : p.Prime) :
    (¬ (p ∣ 2 * m) → localA p ≤ (rhoFactor m p : ℝ) / ((p : ℝ) - (rhoFactor m p : ℝ))) ∧
    (p ∣ 2 * m →
      1 ≤ (p : ℝ) / ((p : ℝ) - 1) ∧
      1 + localA p =
        ((p : ℝ) / ((p : ℝ) - 1)) *
          (1 + (rhoFactor m p : ℝ) / ((p : ℝ) - (rhoFactor m p : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro hnot_dvd
    unfold localA rhoFactor
    simp only [hnot_dvd, ↓reduceIte]
    have hp_ne2 : p ≠ 2 := fun h2 => hnot_dvd (h2 ▸ dvd_mul_right 2 m)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by have := hp.two_le; omega
      exact_mod_cast this
    have h1 : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < (p : ℝ) - 2 := by linarith
    rw [Nat.cast_ofNat, div_le_div_iff₀ h1 h2]
    nlinarith
  · intro hdvd
    unfold localA rhoFactor
    simp only [hdvd, ↓reduceIte, Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsub_pos : 0 < (p : ℝ) - 1 := by linarith
    have hsub_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hsub_pos
    refine ⟨(one_le_div hsub_pos).mpr (by linarith), ?_⟩
    field_simp
    ring

/-- Inductive peeling of primes `S` in the truncated squarefree sum `∑_{d ∈ sqfreeUpTo z}`. -/
theorem sum_hybridWeight_le_prod_mul_J (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ z : ℕ,
      ∑ d ∈ sqfreeUpTo z, hybridWeight m S d ≤
        (∏ p ∈ S.filter (fun p => p ∣ 2 * m), ((p : ℝ) / ((p : ℝ) - 1))) *
          J_selberg m z := by
  induction S using Finset.induction_on with
  | empty =>
    intro z
    simp only [Finset.filter_empty, Finset.prod_empty, one_mul, J_selberg]
    apply Finset.sum_le_sum
    intro d _
    rw [hybridWeight_empty m d]
  | @insert p T hp_not ih =>
    have hp_p : p.Prime := hS p (Finset.mem_insert_self p T)
    have hT_p : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ih_T := ih hT_p
    intro z
    -- Relate ∑_{d ∈ sqfreeUpTo z} hybridWeight m (insert p T) d to ∑_{d ∈ sqfreeUpTo z} hybridWeight m T d
    set D_no := (sqfreeUpTo z).filter (fun d => ¬ (p ∣ d))
    set D_yes := (sqfreeUpTo z).filter (fun d => p ∣ d)
    set D_base := (sqfreeUpTo (z / p)).filter (fun d' => ¬ (p ∣ d'))
    have h_part_sq :
        ∀ f : ℕ → ℝ,
          ∑ d ∈ sqfreeUpTo z, f d = (∑ d ∈ D_no, f d) + (∑ d ∈ D_yes, f d) := by
      intro f
      exact (Finset.sum_filter_add_sum_filter_not (sqfreeUpTo z) (fun d => p ∣ d) f).symm.trans
        (add_comm _ _)
    have h_yes_img : D_yes = D_base.image (p * ·) := by
      ext d
      simp only [D_yes, D_base, sqfreeUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hd1, hdz⟩, hsq_d⟩, hpd⟩
        rcases hpd with ⟨d', rfl⟩
        have hd'1 : 1 ≤ d' := by
          by_cases h0 : d' = 0
          · exfalso; rw [h0, mul_zero] at hd1; omega
          · exact Nat.pos_of_ne_zero h0
        have hd'_div : d' ≤ z / p :=
          (Nat.le_div_iff_mul_le hp_p.pos).mpr (by rw [mul_comm]; exact hdz)
        have hnot_pd' : ¬ (p ∣ d') := by
          intro h_dvd
          rcases h_dvd with ⟨t, ht⟩
          exact hp_p.ne_one (Nat.isUnit_iff.mp (hsq_d p ⟨t, by rw [ht]; ring⟩))
        exact ⟨d', ⟨⟨⟨hd'1, hd'_div⟩, hsq_d.squarefree_of_dvd (dvd_mul_left d' p)⟩, hnot_pd'⟩, rfl⟩
      · rintro ⟨d', ⟨⟨⟨hd'1, hd'_div⟩, hsq_d'⟩, hnot_pd'⟩, rfl⟩
        have hpd'_le : p * d' ≤ z := by
          have h1 : d' * p ≤ z := (Nat.le_div_iff_mul_le hp_p.pos).mp hd'_div
          rwa [mul_comm] at h1
        have hcop_pd' : Nat.Coprime p d' := hp_p.coprime_iff_not_dvd.mpr hnot_pd'
        have hsq_pd' : Squarefree (p * d') :=
          (muSqfree_mul_of_coprime hp_p.ne_zero (by omega) hp_p.squarefree hsq_d' hcop_pd').1
        exact ⟨⟨⟨Nat.mul_pos hp_p.pos hd'1, hpd'_le⟩, hsq_pd'⟩, dvd_mul_right p d'⟩
    have h_base_sub : D_base ⊆ D_no := by
      intro d' hd'
      rcases Finset.mem_filter.mp hd' with ⟨hd'_sq, hnot_pd'⟩
      rcases Finset.mem_filter.mp hd'_sq with ⟨hd'_icc, hsq_d'⟩
      rcases Finset.mem_Icc.mp hd'_icc with ⟨hd'1, hd'_div⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'1, le_trans hd'_div (Nat.div_le_self z p)⟩,
          hsq_d'⟩, hnot_pd'⟩
    -- On d' ∈ D_no (so p ∉ d'.primeFactors), hybridWeight m (insert p T) d' = hybridWeight m T d'
    have h_on_no : ∀ d' ∈ D_no, hybridWeight m (insert p T) d' = hybridWeight m T d' := by
      intro d' hd'
      have hnot_pd' : ¬ (p ∣ d') := (Finset.mem_filter.mp hd').2
      unfold hybridWeight
      apply Finset.prod_congr rfl
      intro q hq
      have hqp_ne : q ≠ p := fun heq => hnot_pd' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
      simp [Finset.mem_insert, hqp_ne]
    -- On d' ∈ D_base, hybridWeight m S' (p * d') = factor(p) * hybridWeight m T d'
    have h_on_mul_ins :
        ∀ d' ∈ D_base, hybridWeight m (insert p T) (p * d') = localA p * hybridWeight m T d' := by
      intro d' hd'
      rcases Finset.mem_filter.mp hd' with ⟨hd'_sq, hnot_pd'⟩
      have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd'_sq).1).1
      have hnot_mem : p ∉ d'.primeFactors := fun hm => hnot_pd' (Nat.dvd_of_mem_primeFactors hm)
      have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
        rw [primeFactors_mul_eq_union hp_p.ne_zero (by omega), hp_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      unfold hybridWeight
      rw [hpf, Finset.prod_insert hnot_mem]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hqp_ne : q ≠ p := fun heq => hnot_mem (heq ▸ hq)
      simp [Finset.mem_insert, hqp_ne]
    have h_on_mul_T :
        ∀ d' ∈ D_base,
          hybridWeight m T (p * d') =
            ((rhoFactor m p : ℝ) / ((p : ℝ) - (rhoFactor m p : ℝ))) * hybridWeight m T d' := by
      intro d' hd'
      rcases Finset.mem_filter.mp hd' with ⟨hd'_sq, hnot_pd'⟩
      have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd'_sq).1).1
      have hnot_mem : p ∉ d'.primeFactors := fun hm => hnot_pd' (Nat.dvd_of_mem_primeFactors hm)
      have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
        rw [primeFactors_mul_eq_union hp_p.ne_zero (by omega), hp_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      unfold hybridWeight
      rw [hpf, Finset.prod_insert hnot_mem]
      simp only [hp_not, ↓reduceIte]
    -- Expand both sums using D_no = (D_no \ D_base) ∪ D_base
    have h_expand_S :
        ∀ S_cur : Finset ℕ,
          ∑ d ∈ sqfreeUpTo z, hybridWeight m S_cur d =
            (∑ d' ∈ D_no \ D_base, hybridWeight m S_cur d') +
            (∑ d' ∈ D_base, (hybridWeight m S_cur d' + hybridWeight m S_cur (p * d'))) := by
      intro S_cur
      rw [h_part_sq, h_yes_img,
        Finset.sum_image (fun x _ y _ h => Nat.mul_left_cancel hp_p.pos h),
        ← Finset.sum_sdiff h_base_sub, add_assoc, ← Finset.sum_add_distrib]
    rcases localA_vs_hFactor m hp_p with ⟨h_ndvd_case, h_dvd_case⟩
    by_cases hp_dvd_2m : p ∣ 2 * m
    · rcases h_dvd_case hp_dvd_2m with ⟨hratio_ge1, h_one_add⟩
      have h_filt_ins :
          (insert p T).filter (fun q => q ∣ 2 * m) =
            insert p (T.filter (fun q => q ∣ 2 * m)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqT, hqd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hqT, hqd⟩
        · rintro (rfl | ⟨hqT, hqd⟩)
          · exact ⟨Or.inl rfl, hp_dvd_2m⟩
          · exact ⟨Or.inr hqT, hqd⟩
      have hp_not_filt : p ∉ T.filter (fun q => q ∣ 2 * m) :=
        fun hm => hp_not (Finset.mem_filter.mp hm).1
      rw [h_filt_ins, Finset.prod_insert hp_not_filt]
      have h_step_p :
          ∑ d ∈ sqfreeUpTo z, hybridWeight m (insert p T) d ≤
            ((p : ℝ) / ((p : ℝ) - 1)) * ∑ d ∈ sqfreeUpTo z, hybridWeight m T d := by
        rw [h_expand_S (insert p T), h_expand_S T, mul_add, Finset.mul_sum, Finset.mul_sum]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro d' hd'
          have hd'_no : d' ∈ D_no := (Finset.mem_sdiff.mp hd').1
          rw [h_on_no d' hd'_no]
          have hnn := hybridWeight_nonneg m T d'
          nlinarith
        · apply Finset.sum_le_sum
          intro d' hd'
          rw [h_on_no d' (h_base_sub hd'), h_on_mul_ins d' hd', h_on_mul_T d' hd']
          have h_alg :
              hybridWeight m T d' + localA p * hybridWeight m T d' =
                (1 + localA p) * hybridWeight m T d' := by ring
          rw [h_alg, h_one_add]
          ring_nf
          exact le_rfl
      have h_ratio_nn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := le_trans zero_le_one hratio_ge1
      have h_ih_mul := mul_le_mul_of_nonneg_left (ih_T z) h_ratio_nn
      rw [← mul_assoc] at h_ih_mul
      exact le_trans h_step_p h_ih_mul
    · have h_le_h := h_ndvd_case hp_dvd_2m
      have h_filt_ins :
          (insert p T).filter (fun q => q ∣ 2 * m) = T.filter (fun q => q ∣ 2 * m) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqT, hqd⟩
          · exact absurd hqd hp_dvd_2m
          · exact ⟨hqT, hqd⟩
        · rintro ⟨hqT, hqd⟩
          exact ⟨Or.inr hqT, hqd⟩
      rw [h_filt_ins]
      have h_step_p :
          ∑ d ∈ sqfreeUpTo z, hybridWeight m (insert p T) d ≤
            ∑ d ∈ sqfreeUpTo z, hybridWeight m T d := by
        rw [h_expand_S (insert p T), h_expand_S T]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro d' hd'
          rw [h_on_no d' (Finset.mem_sdiff.mp hd').1]
        · apply Finset.sum_le_sum
          intro d' hd'
          rw [h_on_no d' (h_base_sub hd'), h_on_mul_ins d' hd', h_on_mul_T d' hd']
          have hnn := hybridWeight_nonneg m T d'
          nlinarith
      exact le_trans h_step_p (ih_T z)

/-- **Theorem 7D.4 (Elementary Radical-Harmonic Lower Bound on `J_selberg`):**
For `1 ≤ m`, `1 ≤ M`, and `M * M ≤ z`:
1. `(∑_{1 ≤ a ≤ M} 1/a)² ≤ ((2m : ℝ) / φ(2m)) · J_selberg m z`;
2. `((φ(2m) : ℝ) / (2m : ℝ)) · (log(M + 1))² ≤ J_selberg m z`. -/
theorem J_selberg_lower_bound_of_radical_harmonic
    (m M z : ℕ) (hm1 : 1 ≤ m) (hM1 : 1 ≤ M) (hMz : M * M ≤ z) :
    ((∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * J_selberg m z) ∧
    (((Nat.totient (2 * m) : ℝ) / (2 * m : ℝ)) * (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 ≤
      J_selberg m z) := by
  have hz1 : 1 ≤ z := le_trans (Nat.mul_pos hM1 hM1) hMz
  -- 1. Partition (∑_{a=1}^M 1/a)^2 = ∑_{d ∈ sqfreeUpTo z} radFiber M d
  set P_M := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  have h_sq_prod :
      (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 =
        ∑ ab ∈ P_M, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    dsimp [P_M]
    rw [Finset.sum_product, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h_maps_rad : ∀ ab ∈ P_M, rad (ab.1 * ab.2) ∈ sqfreeUpTo z := by
    intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha_i, hb_i⟩
    rcases Finset.mem_Icc.mp ha_i with ⟨ha1, haM⟩
    rcases Finset.mem_Icc.mp hb_i with ⟨hb1, hbM⟩
    have hab1 : 1 ≤ ab.1 * ab.2 := Nat.mul_pos ha1 hb1
    have hab_z : ab.1 * ab.2 ≤ z := le_trans (Nat.mul_le_mul haM hbM) hMz
    rcases rad_props hab1 with ⟨hr1, hr_le, hsq_r, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, le_trans hr_le hab_z⟩, hsq_r⟩
  have h_fiber_part :
      ∑ ab ∈ P_M, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
        ∑ d ∈ sqfreeUpTo z, radFiber M d := by
    unfold radFiber
    exact (Finset.sum_fiberwise_of_maps_to h_maps_rad
      (fun ab : ℕ × ℕ => (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)))).symm
  -- 2. Bound ∑_{d ∈ sqfreeUpTo z} radFiber M d ≤ ∑_{d ∈ sqfreeUpTo z} hybridWeight m S_z d
  set S_z := (Finset.Icc 1 z).filter Nat.Prime
  have h_rf_le_hyb :
      ∑ d ∈ sqfreeUpTo z, radFiber M d ≤ ∑ d ∈ sqfreeUpTo z, hybridWeight m S_z d := by
    apply Finset.sum_le_sum
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hsq_d⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdz⟩
    have h_eq_A : (∏ p ∈ d.primeFactors, localA p) = hybridWeight m S_z d := by
      unfold hybridWeight
      apply Finset.prod_congr rfl
      intro p hp
      have hp_p : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hp_Sz : p ∈ S_z :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (by norm_num) hp_p.two_le,
          le_trans hp_le_d hdz⟩, hp_p⟩
      simp [hp_Sz]
    rw [← h_eq_A]
    exact radFiber_le_prod_localA M d hd1 hsq_d
  -- 3. Apply sum_hybridWeight_le_prod_mul_J and subset of (2m).primeFactors
  have hSz_p : ∀ p ∈ S_z, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have h_peel := sum_hybridWeight_le_prod_mul_J m S_z hSz_p z
  have h_sub_2m : S_z.filter (fun p => p ∣ 2 * m) ⊆ (2 * m).primeFactors := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_Sz, hp_dvd⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp_Sz).2, hp_dvd, by omega⟩
  have h_prod_le_tot :
      (∏ p ∈ S_z.filter (fun p => p ∣ 2 * m), ((p : ℝ) / ((p : ℝ) - 1))) ≤
        (2 * m : ℝ) / (Nat.totient (2 * m) : ℝ) := by
    have h_tot_eq := totient_ratio_eq_prod_primeFactors (2 * m) (by omega)
    have h2m_cast : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
    rw [h2m_cast] at h_tot_eq
    rw [h_tot_eq, ← Finset.prod_sdiff h_sub_2m]
    have h_one_le_prod_real :
        ∀ U : Finset ℕ, (∀ p ∈ U, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1)) →
          (1 : ℝ) ≤ ∏ p ∈ U, ((p : ℝ) / ((p : ℝ) - 1)) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | @insert q V hq ih =>
        intro hUV
        rw [Finset.prod_insert hq]
        have h1 := hUV q (Finset.mem_insert_self q V)
        have h2 := ih (fun p hp => hUV p (Finset.mem_insert_of_mem hp))
        nlinarith
    have h_rem_ge1 :
        (1 : ℝ) ≤ ∏ p ∈ (2 * m).primeFactors \ S_z.filter (fun p => p ∣ 2 * m),
          ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply h_one_le_prod_real
      intro p hp
      have hp_p : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hsub : 0 < (p : ℝ) - 1 := by linarith
      exact (one_le_div hsub).mpr (by linarith)
    have h_sub_nn :
        (0 : ℝ) ≤ ∏ p ∈ S_z.filter (fun p => p ∣ 2 * m), ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp_p : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
      have hsub : 0 < (p : ℝ) - 1 := by linarith
      exact div_nonneg (by linarith) (le_of_lt hsub)
    nlinarith
  have hJ_nn : 0 ≤ J_selberg m z := le_trans zero_le_one (J_selberg_ge_one hz1)
  have h_part1 :
      (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
        ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * J_selberg m z := by
    calc (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2
        = ∑ d ∈ sqfreeUpTo z, radFiber M d := by rw [h_sq_prod, h_fiber_part]
      _ ≤ ∑ d ∈ sqfreeUpTo z, hybridWeight m S_z d := h_rf_le_hyb
      _ ≤ (∏ p ∈ S_z.filter (fun p => p ∣ 2 * m), ((p : ℝ) / ((p : ℝ) - 1))) * J_selberg m z := h_peel
      _ ≤ ((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * J_selberg m z :=
          mul_le_mul_of_nonneg_right h_prod_le_tot hJ_nn
  refine ⟨h_part1, ?_⟩
  have h_log_le := log_succ_le_harmonic_sum M
  have h_log_nn : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1)))
  have h_sq_log :
      (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 ≤ (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ h_log_nn h_log_le 2
  have h_tot_pos : (0 : ℝ) < (Nat.totient (2 * m) : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 2 * m))
  have h_2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have h_comb := le_trans h_sq_log h_part1
  have h_mul := mul_le_mul_of_nonneg_left h_comb (div_nonneg (le_of_lt h_tot_pos) (le_of_lt h_2m_pos))
  have h_canc :
      ((Nat.totient (2 * m) : ℝ) / (2 * m : ℝ)) *
        (((2 * m : ℝ) / (Nat.totient (2 * m) : ℝ)) * J_selberg m z) = J_selberg m z := by
    field_simp
  rwa [h_canc] at h_mul

end GoldbachAcademic.Ch7DRadicalHarmonicLowerBound

end
