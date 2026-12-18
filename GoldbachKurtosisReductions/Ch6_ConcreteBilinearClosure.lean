module

public import Mathlib
public import GoldbachKurtosisReductions.Ch1_EratosthenesRoughnessAndSemiprimeStructure
public import GoldbachKurtosisReductions.Ch3_BilinearSieveDualityAndSpectralCoercivity
public import GoldbachKurtosisReductions.Ch5_HardyLittlewoodKurtosisAndGlobalGoldbachSynthesis
public import GoldbachKurtosisReductions.MainResults

@[expose] public section

/-!
# Chapter 6: Parameter-Free Concrete Bilinear Semiprime Closure and One-Sided Deficit

Addresses the external mathematical review of commit `fd96b78` (`PR #10683`):
1. Eliminates all free envelope functions (`R_HL`, `η_wide`, `η_sw`, `K_kurt`) by defining
   concrete `Finset` counters `G m H`, `W_prime m H`, and `F m H` on `ℕ` at the cube-root roughness
   scale `2 * m < (H + 1) ^ 3` (`H = ⌊(2m)^{1/3}⌋`).
2. **Task 6.1 (`composite_rough_shifts_card_eq_F` & `concrete_rough_partition_identity`):**
   Establishes the exact bijection between composite `H`-rough prime shifts `q` and ordered rough
   semiprime pairs `(u, v)` (`H < u ≤ v`, prime squares `u = v` counted once), yielding the exact
   parameter-free arithmetic partition `G m H = W_prime m H + F m H`.
3. **Task 6.2 (`goldbach_of_bilinear_gap`):**
   Proves directly that `F m H < G m H` (for `2 ≤ m` and `2 * m < (H + 1) ^ 3`) implies
   `∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m` with zero free parameters.
4. **Task 6.3 Target Bridge (`goldbach_of_strict_bilinear_gap_hypothesis`):**
   Proves unconditional existence of the integer cube-root window `H ^ 3 ≤ 2 * m < (H + 1) ^ 3` and
   shows that closing the single concrete arithmetic inequality `F m H < G m H` for `51 ≤ m` yields
   the exact parameter-free signature `∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q`.
5. **Structural Lemmas for Joint `G - F` Estimation:**
   Proves that every `(u, v) ∈ roughSemiprimePairs m H` satisfies `u * u ≤ 2 * m - 2` (smaller
   divisor `u` strictly inside the `√N` Bombieri–Vinogradov range), connects large-divisor
   injectivity (`rough_factor_injectivity_on_bounded_span`) directly to pairs in `F m H`, and
   verifies the concrete `(1 - log 2)` Buchstab excess sufficiency criterion on `(G m H : ℝ) - (F m H : ℝ)`.
6. **One-Sided Deficit (`oneSidedDeficit`):**
   Replaces the two-sided fourth moment `η(m)⁴` (which suffers a `≫ X / log⁴ X` systematic offset
   under main-term vs `Li` normalization) by `D(m) = max(0, 1 - 2 R_gb(m) / R_HL(m))`, proving zero
   penalty whenever `2 R_gb(m) ≥ R_HL(m)` and unit detection `D(m) = 1` at `R_gb(m) = 0`.
-/

namespace GoldbachAcademic.Ch6ConcreteBilinearClosure

open GoldbachAcademic.Ch1EratosthenesRoughness
open GoldbachAcademic.Ch3BilinearSieveDuality
open GoldbachAcademic.Ch5GlobalKurtosisSynthesis
open GoldbachKurtosisReductions

/-! ## Section 6.0: Concrete Parameter-Free Arithmetic Counters -/

/-- Prime shifts `q ∈ [2, 2m - 2]` whose complementary partner `2m - q` is `H`-rough
(`H < (2m - q).minFac`). -/
def roughPrimeShifts (m H : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2 * m - 2)).filter fun q =>
    q.Prime ∧ H < (2 * m - q).minFac

/-- Subset of `roughPrimeShifts m H` where `2m - q` is itself prime (`p + q = 2m` with `p > H`). -/
def primeRoughShifts (m H : ℕ) : Finset ℕ :=
  (roughPrimeShifts m H).filter fun q => (2 * m - q).Prime

/-- Subset of `roughPrimeShifts m H` where `2m - q` is composite. -/
def compositeRoughShifts (m H : ℕ) : Finset ℕ :=
  (roughPrimeShifts m H).filter fun q => ¬ (2 * m - q).Prime

/-- Ordered prime pairs `(u, v)` with `H < u ≤ v`, `u * v ≤ 2m - 2`, and `2m - u * v` prime.
Prime squares `u = v` appear once because `u ≤ v` is an ordered pair condition on `ℕ × ℕ`. -/
def roughSemiprimePairs (m H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (H + 1) (2 * m)) ×ˢ
   (Finset.Icc (H + 1) (2 * m))).filter fun uv =>
    uv.1.Prime ∧ uv.2.Prime ∧
    uv.1 ≤ uv.2 ∧
    uv.1 * uv.2 ≤ 2 * m - 2 ∧
    (2 * m - uv.1 * uv.2).Prime

/-- Total concrete count `G(m, H)` of `H`-rough prime shifts. -/
def G (m H : ℕ) : ℕ :=
  (roughPrimeShifts m H).card

/-- Concrete count `W_prime(m, H)` of prime partners among `H`-rough prime shifts. -/
def W_prime (m H : ℕ) : ℕ :=
  (primeRoughShifts m H).card

/-- Concrete bilinear count `F(m, H)` of `H`-rough semiprime representations `2m - u * v = q`. -/
def F (m H : ℕ) : ℕ :=
  (roughSemiprimePairs m H).card

/-! ## Section 6.1: Exact Semiprime Bijection and Partition `G = W_prime + F` -/

/-- For primes `u ≤ v`, `u * v` is composite and its least prime factor is `u`. -/
theorem minFac_mul_primes_of_le {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≤ v) :
    (u * v).minFac = u ∧ ¬ (u * v).Prime := by
  have hu2 : 2 ≤ u := hu.two_le
  have hv2 : 2 ≤ v := hv.two_le
  have hne1 : u * v ≠ 1 := by nlinarith
  have hnot_prime : ¬ (u * v).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right u v) with h1 | h2
    · omega
    · nlinarith
  set p := (u * v).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hp_dvd : p ∣ u * v := Nat.minFac_dvd (u * v)
  have hp_le_u : p ≤ u := Nat.minFac_le_of_dvd hu2 (dvd_mul_right u v)
  have hu_le_p : u ≤ p := by
    rcases hp.dvd_mul.mp hp_dvd with hpu | hpv
    · rcases (Nat.dvd_prime hu).mp hpu with h1 | h2
      · exact absurd h1 hp.ne_one
      · omega
    · rcases (Nat.dvd_prime hv).mp hpv with h1 | h2
      · exact absurd h1 hp.ne_one
      · omega
  exact ⟨by omega, hnot_prime⟩

/-- Forward bijection map `q ↦ ((2m - q).minFac, (2m - q) / (2m - q).minFac)`. -/
def shiftToSemiprimePair (m q : ℕ) : ℕ × ℕ :=
  ((2 * m - q).minFac, (2 * m - q) / (2 * m - q).minFac)

/-- Inverse bijection map `(u, v) ↦ 2m - u * v`. -/
def semiprimePairToShift (m : ℕ) (uv : ℕ × ℕ) : ℕ :=
  2 * m - uv.1 * uv.2

/-- Every composite `H`-rough prime shift `q` below `(H + 1)³` maps into `roughSemiprimePairs m H`. -/
theorem shiftToSemiprimePair_mem
    {m H q : ℕ} (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3)
    (hq : q ∈ compositeRoughShifts m H) :
    shiftToSemiprimePair m q ∈ roughSemiprimePairs m H := by
  rcases Finset.mem_filter.mp hq with ⟨hq_rough, hnot_prime⟩
  rcases Finset.mem_filter.mp hq_rough with ⟨hq_icc, hq_prime, hH_min⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨hq_lo, hq_hi⟩
  set n := 2 * m - q
  have hn2 : 2 ≤ n := by omega
  have hn_hi : n ≤ 2 * m - 2 := by omega
  set u := n.minFac
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ n := Nat.minFac_dvd n
  set v := n / u
  have huv_eq : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hv_ne1 : v ≠ 1 := by
    intro hv1
    have hnu : n = u := by
      calc n = u * v := huv_eq.symm
        _ = u * 1 := by rw [hv1]
        _ = u := mul_one u
    rw [hnu] at hnot_prime
    exact hnot_prime hu
  have hv2 : 2 ≤ v := by
    by_cases hv0 : v = 0
    · exfalso; rw [hv0, mul_zero] at huv_eq; omega
    · exact (Nat.two_le_iff v).mpr ⟨hv0, hv_ne1⟩
  set w := v.minFac
  have hw : w.Prime := Nat.minFac_prime (by omega)
  have hw_dvd_v : w ∣ v := Nat.minFac_dvd v
  have hw_dvd_n : w ∣ n := by
    rw [← huv_eq]
    exact dvd_mul_of_dvd_right hw_dvd_v u
  have hu_le_w : u ≤ w := Nat.minFac_le_of_dvd hw.two_le hw_dvd_n
  have hw_le_v : w ≤ v := Nat.minFac_le (by omega)
  have hu_le_v : u ≤ v := le_trans hu_le_w hw_le_v
  have hv_prime : v.Prime := by
    rcases hw_dvd_v with ⟨z, hz⟩
    by_cases hz1 : z = 1
    · subst hz1; rw [hz, mul_one]; exact hw
    · exfalso
      have hz2 : 2 ≤ z := by
        by_cases hz0 : z = 0
        · subst hz0; rw [mul_zero] at hz; omega
        · omega
      set t := z.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega)
      have ht_dvd_z : t ∣ z := Nat.minFac_dvd z
      have ht_dvd_n : t ∣ n := by
        rw [← huv_eq, hz]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht_dvd_z w) u
      have hu_le_t : u ≤ t := Nat.minFac_le_of_dvd ht.two_le ht_dvd_n
      have ht_le_z : t ≤ z := Nat.minFac_le (by omega)
      have hH1_u : H + 1 ≤ u := by omega
      have hH1_w : H + 1 ≤ w := le_trans hH1_u hu_le_w
      have hH1_z : H + 1 ≤ z := le_trans (le_trans hH1_u hu_le_t) ht_le_z
      have h_wz : (H + 1) * (H + 1) ≤ w * z := Nat.mul_le_mul hH1_w hH1_z
      have h_uwz : (H + 1) * ((H + 1) * (H + 1)) ≤ u * (w * z) := Nat.mul_le_mul hH1_u h_wz
      have h_c : (H + 1) ^ 3 = (H + 1) * ((H + 1) * (H + 1)) := by ring
      have hn_eq : n = u * (w * z) := by rw [← huv_eq, hz]
      omega
  have hu_lo : H + 1 ≤ u := by omega
  have hu_hi : u ≤ 2 * m := by
    have : u ≤ n := Nat.minFac_le (by omega)
    omega
  have hv_lo : H + 1 ≤ v := le_trans hu_lo hu_le_v
  have hv_hi : v ≤ 2 * m := by
    have hu2' : 2 ≤ u := hu.two_le
    have : v ≤ u * v := by nlinarith
    omega
  have h_sub_q : 2 * m - u * v = q := by omega
  dsimp [shiftToSemiprimePair, roughSemiprimePairs]
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩, hu, hv_prime, hu_le_v, ?_, ?_⟩
  · change u * v ≤ 2 * m - 2
    rw [huv_eq]
    exact hn_hi
  · change (2 * m - u * v).Prime
    rw [h_sub_q]
    exact hq_prime

/-- Every ordered rough semiprime pair `(u, v) ∈ roughSemiprimePairs m H` maps into `compositeRoughShifts m H`. -/
theorem semiprimePairToShift_mem
    {m H : ℕ} {uv : ℕ × ℕ} (huv : uv ∈ roughSemiprimePairs m H) :
    semiprimePairToShift m uv ∈ compositeRoughShifts m H := by
  rcases Finset.mem_filter.mp huv with ⟨h_prod, hu, hv, hu_le_v, huv_hi, hq_prime⟩
  rcases Finset.mem_product.mp h_prod with ⟨hu_icc, _⟩
  rcases Finset.mem_Icc.mp hu_icc with ⟨hu_lo, _⟩
  set q := 2 * m - uv.1 * uv.2
  have hq2 : 2 ≤ q := hq_prime.two_le
  have huv4 : 4 ≤ uv.1 * uv.2 := by nlinarith [hu.two_le, hv.two_le]
  have hq_hi : q ≤ 2 * m - 2 := by omega
  have h_partner : 2 * m - q = uv.1 * uv.2 := by omega
  rcases minFac_mul_primes_of_le hu hv hu_le_v with ⟨hmin, hnot_p⟩
  dsimp [semiprimePairToShift, compositeRoughShifts, roughPrimeShifts]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨⟨hq2, hq_hi⟩, hq_prime, ?_⟩, ?_⟩
  · change H < (2 * m - q).minFac
    rw [h_partner, hmin]
    omega
  · change ¬ (2 * m - q).Prime
    rw [h_partner]
    exact hnot_p

/-- Left inverse of the concrete shift–semiprime bijection on `compositeRoughShifts m H`. -/
theorem semiprimePairToShift_left_inv
    {m H q : ℕ} (hq : q ∈ compositeRoughShifts m H) :
    semiprimePairToShift m (shiftToSemiprimePair m q) = q := by
  rcases Finset.mem_filter.mp hq with ⟨hq_rough, _⟩
  rcases Finset.mem_filter.mp hq_rough with ⟨hq_icc, _, _⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨_, hq_hi⟩
  dsimp [semiprimePairToShift, shiftToSemiprimePair]
  have hdvd : (2 * m - q).minFac ∣ (2 * m - q) := Nat.minFac_dvd (2 * m - q)
  rw [Nat.mul_div_cancel' hdvd]
  omega

/-- Right inverse of the concrete shift–semiprime bijection on `roughSemiprimePairs m H`. -/
theorem shiftToSemiprimePair_right_inv
    {m H : ℕ} {uv : ℕ × ℕ} (huv : uv ∈ roughSemiprimePairs m H) :
    shiftToSemiprimePair m (semiprimePairToShift m uv) = uv := by
  rcases Finset.mem_filter.mp huv with ⟨_, hu, hv, hu_le_v, huv_hi, _⟩
  have h_partner : 2 * m - (2 * m - uv.1 * uv.2) = uv.1 * uv.2 := by omega
  rcases minFac_mul_primes_of_le hu hv hu_le_v with ⟨hmin, _⟩
  rcases uv with ⟨u, v⟩
  dsimp [shiftToSemiprimePair, semiprimePairToShift] at *
  ext
  · rw [h_partner, hmin]
  · rw [h_partner, hmin]
    exact Nat.mul_div_right v hu.pos

/-- **Theorem 6.1a (Exact Composite–Semiprime Bijection):**
Below `(H + 1)³`, the composite `H`-rough prime shifts are in exact 1-to-1 correspondence with
`roughSemiprimePairs m H` (prime squares `u = v` counted once). -/
theorem composite_rough_shifts_card_eq_F
    (m H : ℕ) (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    (compositeRoughShifts m H).card = F m H := by
  unfold F
  have h_le1 : (compositeRoughShifts m H).card ≤ (roughSemiprimePairs m H).card := by
    apply Finset.card_le_card_of_injOn (shiftToSemiprimePair m)
    · intro q hq
      exact shiftToSemiprimePair_mem hm hcube hq
    · intro q1 hq1 q2 hq2 heq
      have h1 := semiprimePairToShift_left_inv hq1
      have h2 := semiprimePairToShift_left_inv hq2
      rw [← h1, ← h2, heq]
  have h_le2 : (roughSemiprimePairs m H).card ≤ (compositeRoughShifts m H).card := by
    apply Finset.card_le_card_of_injOn (semiprimePairToShift m)
    · intro uv huv
      exact semiprimePairToShift_mem huv
    · intro uv1 huv1 uv2 huv2 heq
      have h1 := shiftToSemiprimePair_right_inv huv1
      have h2 := shiftToSemiprimePair_right_inv huv2
      rw [← h1, ← h2, heq]
  exact le_antisymm h_le1 h_le2

/-- **Theorem 6.1b (Concrete Arithmetic Partition Identity):**
For `2 ≤ m` and `2 * m < (H + 1) ^ 3`, `G m H = W_prime m H + F m H`. -/
theorem concrete_rough_partition_identity
    (m H : ℕ) (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    G m H = W_prime m H + F m H := by
  unfold G W_prime
  have h_split :
      (roughPrimeShifts m H).card =
        (primeRoughShifts m H).card + (compositeRoughShifts m H).card := by
    unfold primeRoughShifts compositeRoughShifts
    exact (Finset.card_filter_add_card_filter_not
      (s := roughPrimeShifts m H) (p := fun q => (2 * m - q).Prime)).symm
  rw [h_split, composite_rough_shifts_card_eq_F m H hm hcube]

/-! ## Section 6.2: Parameter-Free Goldbach Closure from `F m H < G m H` -/

/-- **Theorem 6.2 (Parameter-Free Bilinear Gap Closure):**
If `F m H < G m H` at any roughness scale satisfying `2 * m < (H + 1) ^ 3` (`2 ≤ m`), then `2 * m`
is the sum of two primes `p + q = 2 * m` (with `H < p`). Zero free parameters appear. -/
theorem goldbach_of_bilinear_gap
    (m H : ℕ)
    (hm : 2 ≤ m)
    (hcube : 2 * m < (H + 1) ^ 3)
    (hgap : F m H < G m H) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      p + q = 2 * m := by
  have h_part := concrete_rough_partition_identity m H hm hcube
  have hW_pos : 0 < W_prime m H := by omega
  unfold W_prime at hW_pos
  rcases Finset.card_pos.mp hW_pos with ⟨q, hq⟩
  rcases Finset.mem_filter.mp hq with ⟨hq_rough, hp_prime⟩
  rcases Finset.mem_filter.mp hq_rough with ⟨hq_icc, hq_prime, _⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨_, hq_hi⟩
  exact ⟨2 * m - q, q, hp_prime, hq_prime, by omega⟩

/-! ## Section 6.3: Unconditional Integer Cube-Root Window & Target Signature Bridge -/

/-- Every natural number `N` lies in a unique integer cube-root interval `H ^ 3 ≤ N < (H + 1) ^ 3`. -/
theorem exists_cube_root_window (N : ℕ) :
    ∃ H : ℕ, H ^ 3 ≤ N ∧ N < (H + 1) ^ 3 := by
  induction N with
  | zero =>
    exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨H, hlo, hhi⟩
    by_cases hlt : n + 1 < (H + 1) ^ 3
    · exact ⟨H, by omega, hlt⟩
    · have heq : n + 1 = (H + 1) ^ 3 := by omega
      refine ⟨H + 1, by omega, ?_⟩
      rw [heq]
      have h_step : (H + 1) ^ 3 < (H + 1 + 1) ^ 3 := by
        calc (H + 1) ^ 3 < (H + 1) ^ 3 + (3 * (H + 1) ^ 2 + 3 * (H + 1) + 1) := by nlinarith
          _ = (H + 1 + 1) ^ 3 := by ring
      exact h_step

/-- Explicit fast verification of `2 ≤ m ≤ 50` (`4 ≤ 2m ≤ 100`) without deep `decide` trees. -/
theorem goldbach_small_even_prefix (m : ℕ) (hm2 : 2 ≤ m) (hm50 : m ≤ 50) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m := by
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

/-- **Theorem 6.3 (Exact Bridge from `strict_bilinear_gap` to Global `formal-conjectures` Goldbach):**
Isolates the entire remaining mathematical problem to the single parameter-free arithmetic
inequality `F m H < G m H` on `51 ≤ m` with `H ^ 3 ≤ 2 * m < (H + 1) ^ 3`. -/
theorem goldbach_of_strict_bilinear_gap_hypothesis
    (h_strict_gap : ∀ m H : ℕ, 51 ≤ m → H ^ 3 ≤ 2 * m → 2 * m < (H + 1) ^ 3 → F m H < G m H) :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q := by
  have h_even : ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m := by
    intro m hm2
    by_cases h50 : m ≤ 50
    · exact goldbach_small_even_prefix m hm2 h50
    · rcases exists_cube_root_window (2 * m) with ⟨H, hlo, hhi⟩
      exact goldbach_of_bilinear_gap m H hm2 hhi (h_strict_gap m H (by omega) hlo hhi)
  exact deepmind_formal_conjectures_binary_goldbach_signature_bridge.mp h_even

/-! ## Section 6.4: Structural Properties Supporting Joint `G - F` Estimation -/

/-- **Theorem 6.4a (Bombieri–Vinogradov Range of Smaller Semiprime Factor):**
Every pair `(u, v) ∈ roughSemiprimePairs m H` satisfies `H < u` and `u * u ≤ 2 * m - 2`; that is,
the smaller prime factor `u` always lies strictly below `√(2m - 2)`. -/
theorem rough_semiprime_smaller_factor_sq_le
    {m H : ℕ} {uv : ℕ × ℕ} (huv : uv ∈ roughSemiprimePairs m H) :
    H < uv.1 ∧ uv.1 * uv.1 ≤ 2 * m - 2 := by
  rcases Finset.mem_filter.mp huv with ⟨h_prod, _, _, hu_le_v, huv_hi, _⟩
  rcases Finset.mem_product.mp h_prod with ⟨hu_icc, _⟩
  rcases Finset.mem_Icc.mp hu_icc with ⟨hu_lo, _⟩
  have h_sq : uv.1 * uv.1 ≤ uv.1 * uv.2 := Nat.mul_le_mul_left uv.1 hu_le_v
  exact ⟨by omega, le_trans h_sq huv_hi⟩

/-- **Theorem 6.4b (Large-Divisor Disjointness Across Close Semiprime Representations):**
For any two pairs `uv1, uv2 ∈ roughSemiprimePairs m H` whose shifted primes
`q1 = 2m - uv1.1 * uv1.2` and `q2 = 2m - uv2.1 * uv2.2` satisfy `0 < q2 - q1 ≤ H` (`q1 < q2`),
none of the four prime factors `{uv1.1, uv1.2}` and `{uv2.1, uv2.2}` can coincide. -/
theorem rough_semiprime_close_shifts_disjoint_factors
    {m H : ℕ} {uv1 uv2 : ℕ × ℕ}
    (h1 : uv1 ∈ roughSemiprimePairs m H) (h2 : uv2 ∈ roughSemiprimePairs m H)
    (hlt : semiprimePairToShift m uv1 < semiprimePairToShift m uv2)
    (hspan : semiprimePairToShift m uv2 - semiprimePairToShift m uv1 ≤ H) :
    uv1.1 ≠ uv2.1 ∧ uv1.1 ≠ uv2.2 ∧ uv1.2 ≠ uv2.1 ∧ uv1.2 ≠ uv2.2 := by
  rcases Finset.mem_filter.mp h1 with ⟨hp1, _, _, _, hhi1, _⟩
  rcases Finset.mem_filter.mp h2 with ⟨hp2, _, _, _, hhi2, _⟩
  rcases Finset.mem_product.mp hp1 with ⟨hu1_icc, hv1_icc⟩
  rcases Finset.mem_product.mp hp2 with ⟨hu2_icc, hv2_icc⟩
  have hu1_gt : H < uv1.1 := by have := (Finset.mem_Icc.mp hu1_icc).1; omega
  have hv1_gt : H < uv1.2 := by have := (Finset.mem_Icc.mp hv1_icc).1; omega
  set q1 := semiprimePairToShift m uv1
  set q2 := semiprimePairToShift m uv2
  have hq2_le : q2 ≤ 2 * m := by dsimp [q2, semiprimePairToShift]; omega
  have hsub1 : 2 * m - q1 = uv1.1 * uv1.2 := by dsimp [q1, semiprimePairToShift]; omega
  have hsub2 : 2 * m - q2 = uv2.1 * uv2.2 := by dsimp [q2, semiprimePairToShift]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    apply rough_factor_injectivity_on_bounded_span (2 * m) q1 q2 H uv1.1 hlt hq2_le hspan hu1_gt
    · rw [hsub1]; exact dvd_mul_right uv1.1 uv1.2
    · rw [hsub2, ← heq]; exact dvd_mul_right uv1.1 uv2.2
  · intro heq
    apply rough_factor_injectivity_on_bounded_span (2 * m) q1 q2 H uv1.1 hlt hq2_le hspan hu1_gt
    · rw [hsub1]; exact dvd_mul_right uv1.1 uv1.2
    · rw [hsub2, ← heq]; exact dvd_mul_left uv1.1 uv2.1
  · intro heq
    apply rough_factor_injectivity_on_bounded_span (2 * m) q1 q2 H uv1.2 hlt hq2_le hspan hv1_gt
    · rw [hsub1]; exact dvd_mul_left uv1.2 uv1.1
    · rw [hsub2, ← heq]; exact dvd_mul_right uv1.2 uv2.2
  · intro heq
    apply rough_factor_injectivity_on_bounded_span (2 * m) q1 q2 H uv1.2 hlt hq2_le hspan hv1_gt
    · rw [hsub1]; exact dvd_mul_left uv1.2 uv1.1
    · rw [hsub2, ← heq]; exact dvd_mul_left uv1.2 uv2.1

/-- **Theorem 6.4c (Concrete `(1 - log 2)` Buchstab Margin Sufficiency on `G` and `F`):**
If concrete `G m H` and `F m H` satisfy `(1 + log 2 - ε₁) · HL ≤ G m H` and
`F m H ≤ (2 log 2 + ε₂) · HL` with `0 < HL` and `ε₁ + ε₂ < 1 - log 2` (`2 ≤ m`, `2m < (H + 1)³`),
then `F m H < G m H` and `2m` is a Goldbach sum `p + q = 2m`. -/
theorem goldbach_of_concrete_buchstab_margin
    (m H : ℕ) (HL ε1 ε2 : ℝ)
    (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) (hHL : 0 < HL)
    (hG : (1 + Real.log 2 - ε1) * HL ≤ (G m H : ℝ))
    (hF : (F m H : ℝ) ≤ (2 * Real.log 2 + ε2) * HL)
    (h_err : ε1 + ε2 < 1 - Real.log 2) :
    F m H < G m H ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m := by
  have h_diff_pos : 0 < ((1 + Real.log 2 - ε1) - (2 * Real.log 2 + ε2)) * HL := by
    have h_margin : 0 < (1 + Real.log 2 - ε1) - (2 * Real.log 2 + ε2) := by linarith
    exact mul_pos h_margin hHL
  have h_real_lt : (F m H : ℝ) < (G m H : ℝ) := by linarith
  have hgap : F m H < G m H := by exact_mod_cast h_real_lt
  exact ⟨hgap, goldbach_of_bilinear_gap m H hm hcube hgap⟩

/-- Truncated bilinear counter restricting the smaller prime factor `u` explicitly to
`H + 1 ≤ u ≤ Nat.sqrt (2 * m - 2)`. -/
def sqrtCollarSemiprimePairs (m H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (H + 1) (Nat.sqrt (2 * m - 2))) ×ˢ
   (Finset.Icc (H + 1) (2 * m))).filter fun uv =>
    uv.1.Prime ∧ uv.2.Prime ∧
    uv.1 ≤ uv.2 ∧
    uv.1 * uv.2 ≤ 2 * m - 2 ∧
    (2 * m - uv.1 * uv.2).Prime

/-- **Theorem 6.4d (Exact Square-Root Outer Support Identity for `F`):**
`roughSemiprimePairs m H` coincides identically with `sqrtCollarSemiprimePairs m H` (with zero
truncation error). Note that classical Bombieri–Vinogradov reaches `√N / (log N)^B`, so the
remaining boundary strip `√N / (log N)^B < u ≤ ⌊√(2m - 2)⌋` (`F_edge`) is isolated in Chapter 7. -/
theorem roughSemiprimePairs_eq_sqrtCollar (m H : ℕ) :
    roughSemiprimePairs m H = sqrtCollarSemiprimePairs m H ∧
      F m H = (sqrtCollarSemiprimePairs m H).card := by
  have h_eq : roughSemiprimePairs m H = sqrtCollarSemiprimePairs m H := by
    ext uv
    constructor
    · intro huv
      rcases rough_semiprime_smaller_factor_sq_le huv with ⟨_, hu_sq⟩
      have hu_sqrt : uv.1 ≤ Nat.sqrt (2 * m - 2) := Nat.le_sqrt.mpr hu_sq
      rcases Finset.mem_filter.mp huv with ⟨hprod, hrest⟩
      rcases Finset.mem_product.mp hprod with ⟨hu_icc, hv_icc⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu_lo, _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_lo, hu_sqrt⟩, hv_icc⟩, hrest⟩
    · intro huv
      rcases Finset.mem_filter.mp huv with ⟨hprod, hrest⟩
      rcases Finset.mem_product.mp hprod with ⟨hu_icc, hv_icc⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu_lo, hu_sqrt⟩
      have hu_hi : uv.1 ≤ 2 * m :=
        le_trans hu_sqrt (le_trans (Nat.sqrt_le_self (2 * m - 2)) (by omega))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_lo, hu_hi⟩, hv_icc⟩, hrest⟩
  exact ⟨h_eq, by unfold F; rw [h_eq]⟩

/-- Helper: When `H ≤ S`, the primes in `[H + 1, S]` have exact cardinality `π(S) - π(H)`. -/
theorem card_primes_Icc_succ_eq_sub (H S : ℕ) (hHS : H ≤ S) :
    ((Finset.Icc (H + 1) S).filter Nat.Prime).card =
      ((Finset.Icc 1 S).filter Nat.Prime).card -
        ((Finset.Icc 1 H).filter Nat.Prime).card := by
  set A := (Finset.Icc 1 S).filter Nat.Prime
  have h_part : A.card = (A.filter (fun p => p ≤ H)).card + (A.filter (fun p => ¬ (p ≤ H))).card :=
    (Finset.card_filter_add_card_filter_not (s := A) (p := fun p => p ≤ H)).symm
  have h_left : A.filter (fun p => p ≤ H) = (Finset.Icc 1 H).filter Nat.Prime := by
    ext p
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨h1, _⟩, hp⟩, hle⟩ => ⟨⟨h1, hle⟩, hp⟩,
      fun ⟨⟨h1, hle⟩, hp⟩ => ⟨⟨⟨h1, le_trans hle hHS⟩, hp⟩, hle⟩⟩
  have h_right : A.filter (fun p => ¬ (p ≤ H)) = (Finset.Icc (H + 1) S).filter Nat.Prime := by
    ext p
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨_, hS⟩, hp⟩, hgt⟩ => ⟨⟨by omega, hS⟩, hp⟩,
      fun ⟨⟨hgt, hS⟩, hp⟩ => ⟨⟨⟨by omega, hS⟩, hp⟩, by omega⟩⟩
  rw [h_left, h_right] at h_part
  omega

/-- **Theorem 6.4e (Short-Window Semiprime Concentration Bound via `π(⌊√(2m - 2)⌋) - π(H)`):**
On ANY shift interval `[a, a + H]` of width `H` (`2 ≤ m`, `2 * m < (H + 1) ^ 3`), the map
`q ↦ (2m - q).minFac` injects composite `H`-rough shifts into primes in `(H, ⌊√(2m - 2)⌋]`, forcing
`|(compositeRoughShifts m H) ∩ [a, a + H]| ≤ π(⌊√(2m - 2)⌋) - π(H)`. -/
theorem short_window_composite_shifts_le_prime_counting_diff
    (m H a : ℕ) (hm : 2 ≤ m) (hcube : 2 * m < (H + 1) ^ 3) :
    ((compositeRoughShifts m H).filter (fun q => a ≤ q ∧ q ≤ a + H)).card ≤
      ((Finset.Icc (H + 1) (Nat.sqrt (2 * m - 2))).filter Nat.Prime).card ∧
    (H ≤ Nat.sqrt (2 * m - 2) →
      ((compositeRoughShifts m H).filter (fun q => a ≤ q ∧ q ≤ a + H)).card ≤
        ((Finset.Icc 1 (Nat.sqrt (2 * m - 2))).filter Nat.Prime).card -
          ((Finset.Icc 1 H).filter Nat.Prime).card) := by
  have h_inj :
      ((compositeRoughShifts m H).filter (fun q => a ≤ q ∧ q ≤ a + H)).card ≤
        ((Finset.Icc (H + 1) (Nat.sqrt (2 * m - 2))).filter Nat.Prime).card := by
    apply Finset.card_le_card_of_injOn (fun q => (shiftToSemiprimePair m q).1)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_comp, _⟩
      have huv := shiftToSemiprimePair_mem hm hcube hq_comp
      rcases rough_semiprime_smaller_factor_sq_le huv with ⟨hu_gt, hu_sq⟩
      have hu_prime : (shiftToSemiprimePair m q).1.Prime := (Finset.mem_filter.mp huv).2.1
      have hu_sqrt : (shiftToSemiprimePair m q).1 ≤ Nat.sqrt (2 * m - 2) := Nat.le_sqrt.mpr hu_sq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hu_gt, hu_sqrt⟩, hu_prime⟩
    · intro q1 hq1 q2 hq2 heq
      rcases Finset.mem_filter.mp hq1 with ⟨hq1_comp, ha1, hb1⟩
      rcases Finset.mem_filter.mp hq2 with ⟨hq2_comp, ha2, hb2⟩
      by_contra hne
      have huv1 := shiftToSemiprimePair_mem hm hcube hq1_comp
      have huv2 := shiftToSemiprimePair_mem hm hcube hq2_comp
      have hinv1 := semiprimePairToShift_left_inv hq1_comp
      have hinv2 := semiprimePairToShift_left_inv hq2_comp
      rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
      · have hlt' : semiprimePairToShift m (shiftToSemiprimePair m q1) <
            semiprimePairToShift m (shiftToSemiprimePair m q2) := by rw [hinv1, hinv2]; exact hlt
        have hspan' : semiprimePairToShift m (shiftToSemiprimePair m q2) -
            semiprimePairToShift m (shiftToSemiprimePair m q1) ≤ H := by rw [hinv1, hinv2]; omega
        exact (rough_semiprime_close_shifts_disjoint_factors huv1 huv2 hlt' hspan').1 heq
      · exact hne rfl
      · have hgt' : semiprimePairToShift m (shiftToSemiprimePair m q2) <
            semiprimePairToShift m (shiftToSemiprimePair m q1) := by rw [hinv1, hinv2]; exact hgt
        have hspan' : semiprimePairToShift m (shiftToSemiprimePair m q1) -
            semiprimePairToShift m (shiftToSemiprimePair m q2) ≤ H := by rw [hinv1, hinv2]; omega
        exact (rough_semiprime_close_shifts_disjoint_factors huv2 huv1 hgt' hspan').1 heq.symm
  refine ⟨h_inj, fun hHS => ?_⟩
  rw [← card_primes_Icc_succ_eq_sub H (Nat.sqrt (2 * m - 2)) hHS]
  exact h_inj

/-! ## Section 6.5: One-Sided Deficit `D(m)` Eliminating the Two-Sided `M₄` `Li`-Offset Obstruction -/

/-- **Definition 6.5 (One-Sided Goldbach Deficit):**
`D(m) = max(0, 1 - 2 R_gb(m) / R_HL(m))`. Any representation count exceeding `(1/2) R_HL(m)`
(including any positive `1 / log X` logarithmic-integral offset) yields identically `D(m) = 0`. -/
noncomputable def oneSidedDeficit (R_gb : ℕ → ℕ) (R_HL : ℕ → ℝ) (m : ℕ) : ℝ :=
  max 0 (1 - 2 * (R_gb m : ℝ) / R_HL m)

/-- Basic properties of `oneSidedDeficit`: unit detection at `R_gb(m) = 0`, exact vanishing whenever
`R_HL(m) ≤ 2 R_gb(m)`, boundedness in `[0, 1]`, and strict positivity criterion `D(m) < 1 ⟹ 0 < R_gb(m)`. -/
theorem oneSidedDeficit_properties
    (R_gb : ℕ → ℕ) (R_HL : ℕ → ℝ) (m : ℕ) (hHL : 0 < R_HL m) :
    (R_gb m = 0 → oneSidedDeficit R_gb R_HL m = 1) ∧
    (R_HL m ≤ 2 * (R_gb m : ℝ) → oneSidedDeficit R_gb R_HL m = 0) ∧
    (0 ≤ oneSidedDeficit R_gb R_HL m ∧ oneSidedDeficit R_gb R_HL m ≤ 1) ∧
    (oneSidedDeficit R_gb R_HL m < 1 → 0 < R_gb m) := by
  unfold oneSidedDeficit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    rw [hz, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact max_eq_right (by norm_num)
  · intro h_half
    have h_div : 1 ≤ 2 * (R_gb m : ℝ) / R_HL m := (le_div_iff₀ hHL).mpr (by linarith)
    exact max_eq_left (by linarith)
  · refine ⟨le_max_left 0 _, max_le (by norm_num) ?_⟩
    have h_nonneg : 0 ≤ 2 * (R_gb m : ℝ) / R_HL m := by positivity
    linarith
  · intro h_lt1
    by_contra h_not_pos
    have hz : R_gb m = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero, zero_div, sub_zero, max_eq_right (by norm_num)] at h_lt1
    linarith

/-- **Theorem 6.5b (One-Sided Deficit Octave Closure):**
If `∑ m ∈ Oct, D(m)^k < 1` for any exponent `k ≥ 1` (`k : ℕ`, `1 ≤ k`), where `R_gb` is the concrete
Goldbach representation counter and `0 < R_HL m` on `Oct` (`∀ m ∈ Oct, 2 ≤ m`), then every `m ∈ Oct`
has a Binary Goldbach representation `p + q = 2 * m`, immune to positive main-term / `Li` offsets. -/
theorem goldbach_octave_closure_of_oneSidedDeficit_moment
    (Oct : Finset ℕ) (R_HL : ℕ → ℝ) (k : ℕ)
    (hk : 1 ≤ k)
    (hOct : ∀ m ∈ Oct, 2 ≤ m)
    (hHL : ∀ m ∈ Oct, 0 < R_HL m) :
    let R_gb : ℕ → ℕ := fun m =>
      ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
    (∑ m ∈ Oct, (oneSidedDeficit R_gb R_HL m) ^ k < 1) →
      ∀ m ∈ Oct, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m := by
  dsimp only
  set R_gb : ℕ → ℕ := fun m =>
    ((Finset.Icc 2 (2 * m - 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card
  intro h_sum m hm
  by_contra h_no_rep
  have hz : R_gb m = 0 := by
    by_contra h_nz
    have h_pos : 0 < R_gb m := Nat.pos_of_ne_zero h_nz
    exact h_no_rep ((concrete_goldbach_count_pos_iff m (hOct m hm)).mp h_pos)
  have hD1 : oneSidedDeficit R_gb R_HL m = 1 :=
    (oneSidedDeficit_properties R_gb R_HL m (hHL m hm)).1 hz
  have h_single : (oneSidedDeficit R_gb R_HL m) ^ k ≤ ∑ x ∈ Oct, (oneSidedDeficit R_gb R_HL x) ^ k :=
    Finset.single_le_sum (f := fun x => (oneSidedDeficit R_gb R_HL x) ^ k)
      (fun x hx => pow_nonneg (oneSidedDeficit_properties R_gb R_HL x (hHL x hx)).2.2.1.1 k) hm
  rw [hD1, one_pow] at h_single
  have _ := hk
  linarith

end GoldbachAcademic.Ch6ConcreteBilinearClosure

end
