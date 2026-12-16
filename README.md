# Truncated Eratosthenes Pre-Sieves, Bilinear Role-Reversal Duality, and Hardy–Littlewood `L⁴` Kurtosis Reductions for Binary Goldbach

Self-contained Lean 4 (`v4.36.0` module system) and Mathlib formalization proving **45 `0-sorry` theorems** across five chapters (`GoldbachKurtosisReductions/Ch1..Ch5`) and seven unified flagship results (`Challenge.lean` / `GoldbachKurtosisReductions/MainResults.lean`), verified via `lake comparator` across Lean's kernel, `NanoDa`, and `con-ron` for submission to the [Palomar Registry](https://submit.palomar-registry.org/).

## Mathematical Summary & Scope

Every public statement in `Challenge.lean` is written directly over standard Mathlib primitives (`Nat.Prime`, `Prime`, `Even`, `Finset.Icc`, `Finset.filter`, `Real.log`, `Real.exp`, `Real.cos`, `Real.sin`) with **zero custom definitions** (`"definition_names": []` in `comparator.json`):

1. **Fourth-Root Zero-Parity Window & Semiprime Factor Rigidity (`fourth_root_zero_parity_window_and_semiprime_rigidity`, unconditional):**
   - Inside `(B, B²)` (`2 ≤ B`, `B² < 2n`), existence of a Binary Goldbach pair `p + q = 2n` is unconditionally equivalent (`↔`) to existence of a `B`-rough integer `q` whose reflection `2n - q` is prime (eliminating the Selberg parity barrier on the short variable `q`).
   - At any hypothetical Goldbach counterexample `2n`, `n` is composite, every prime `P ∈ (2n - B², 2n - B)` forces a small prime factor `r ≤ B` dividing `2n - P`, and whenever `2n < (H + 1)³`, every `H`-rough shift `2n - q` (`q` prime, `q + 2 ≤ 2n`) is strictly an `Ω = 2` rough semiprime `2n - q = u * v` (`u, v > H`), subject to strict divisor injectivity across intervals of width `≤ H`.
2. **Modulo-6 Semiprime Polarization & Neighbor Factor Destruction (`semiprime_mod_six_polarization_and_neighbor_factor_disjointness`, unconditional):**
   - For rough semiprimes `u * v` (`u, v > 3` prime), `(u * v) % 6 = 1` forces `u % 6 = v % 6` and `3 ∣ (u * v + 2)`, `3 ∣ (u * v - 4)`, whereas `(u * v) % 6 = 5` forces `u % 6 ≠ v % 6` and `3 ∣ (u * v - 2)`, `3 ∣ (u * v + 4)`. Moreover, every bounded shift `0 < h < min(u, v)` simultaneously destroys divisibility by both `u` and `v` at `u * v ± h`.
3. **Jurkat–Richert `2 ln 2` Cube-Root Parity Kiss & Bilinear Role-Reversal Duality (`buchstab_bilinear_role_reversal_duality_and_jurkat_richert_kiss`, unconditional):**
   - At `θ = 1` (`s = 3`), the Jurkat–Richert (1965) linear-sieve lower bound `(3 / e^γ)(2 e^γ ln 2 / 3) HL = (2 ln 2) HL` touches the 1D semiprime upper bound with zero gap, whereas true Buchstab excess `(1 + ln 2) HL - (2 ln 2) HL = (1 - ln 2) HL` is strictly positive.
   - Across `0 < α < θ < 1`, the unsigned 1D roughness-variation margin `ln((θ - α)/(1 - α))` is strictly negative, while reversing upper-sieve roles from `p = 2N - u v` (`I_A = 2 / (θ t (1 - t))`) onto `v = (2N - p) / u` (`I_B = 2 / (t (θ - t))`) yields `I_B - I_A = 2(1 - θ) / [θ(θ - t)(1 - t)] > 0`.
4. **Wide Farey Major-Arc Disjointness & De la Vallée Poussin Recoil (`disjoint_wide_farey_arcs_and_de_la_vallee_poussin_recoil`, unconditional):**
   - Distinct reduced fractions `a₁/q₁ ≠ a₂/q₂` (`1 ≤ q₁, q₂ ≤ Q₀`) under `2 Q₀ < H` satisfy `1/(q₁ H) + 1/(q₂ H) < |a₁/q₁ - a₂/q₂|`, pinching unabsorbed Dirichlet conductors into `Q₀ < q < H`, while `3 + 4 cos θ + cos(2θ) = 2(1 + cos θ)² ≥ 0` and `3 - 4 cos(2θ) + cos(4θ) = 8 sin⁴ θ ≥ 0` force `cos(2θ) ≥ 1 - 4ε + 2ε²` whenever `cos θ ≤ -1 + ε`.
5. **Concrete Goldbach Counter Equivalence & Cauchy–Schwarz `L⁴` Kurtosis Monolith (`concrete_goldbach_counter_and_kurtosis_monolith_criterion`, unconditional):**
   - Defines `R_gb(m) = #{p ∈ [2, 2m - 2] : p and 2m - p prime}` directly via `Finset.Icc` and `Nat.Prime`, proves `0 < R_gb(m) ↔ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2m` (`m ≥ 2`), proves exact unit deviation `η(m) = -1` (`η² = η⁴ = 1`) on `E_zero = {m ∈ Oct : R_gb(m) = 0}`, proves the Chebyshev–Parseval `L²`/`L⁴` exceptional-set bounds and Cauchy–Schwarz kurtosis floor `M₂² ≤ |Oct| · M₄`, and proves that `K_kurt · M₂² < |Oct|` forces `E_zero = ∅` and concrete Goldbach representations for every `m ∈ Oct`.
6. **Kernel Prefix Certificate & Algebraic Minor-Arc Envelope Decay (`verified_finite_prefix_and_exponential_envelope_decay`, unconditional):**
   - Verifies Binary Goldbach inside Lean's kernel for `4 ≤ 2m ≤ 100` (`2 ≤ m ≤ 50`), proves exact linear-scale `X / X = 1` cancellation in the Montgomery–Vaughan (1975) minor-arc `L²` envelope, and proves the limit-free sub-unit bound `A₀ L² exp(-κ y / L²) < 4 A₀ L⁶ / (κ² y²) ≤ 1` and strict monotonic decay past inflection.
7. **Conditional Four-Pillar Global Closure (`conditional_four_pillar_closure_of_formal_conjectures_goldbach`, conditional implication):**
   - Deduces the exact `google-deepmind/formal-conjectures` statement `∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q` from a finite prefix verification below `N₀` together with a per-octave disjunctive sub-unit moment bound across four analytic channels.
   - **Explicit limitation:** Theorems 1.1–1.6 (and all 38 supporting theorems in `Ch1..Ch5`) are proved unconditionally with zero custom axioms. Theorem 1.7 takes the per-octave sub-unit dispersion disjunction explicitly as a theorem hypothesis; this repository does not claim an unconditional resolution of Binary Goldbach without discharging one of those analytic moment hypotheses in Lean.

## Repository Architecture

- `Challenge.lean`: Auditable 7-theorem statement surface (`0` custom definitions).
- `Solution.lean` & `GoldbachKurtosisReductions.lean`: Root export modules (`0 sorry`).
- `GoldbachKurtosisReductions/Ch1_EratosthenesRoughnessAndSemiprimeStructure.lean` (`8` theorems)
- `GoldbachKurtosisReductions/Ch2_PrimorialTotientFibresAndModularPolarization.lean` (`8` theorems)
- `GoldbachKurtosisReductions/Ch3_BilinearSieveDualityAndSpectralCoercivity.lean` (`7` theorems)
- `GoldbachKurtosisReductions/Ch4_MajorArcPinchTrigonometricRecoilAndWienerProjection.lean` (`7` theorems)
- `GoldbachKurtosisReductions/Ch5_HardyLittlewoodKurtosisAndGlobalGoldbachSynthesis.lean` (`8` theorems)
- `GoldbachKurtosisReductions/MainResults.lean` (`7` flagship unified proofs + concrete `R_gb` equivalence)

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (`LICENSE`).
