module

public import GoldbachKurtosisReductions.Ch1_EratosthenesRoughnessAndSemiprimeStructure
public import GoldbachKurtosisReductions.Ch2_PrimorialTotientFibresAndModularPolarization
public import GoldbachKurtosisReductions.Ch3_BilinearSieveDualityAndSpectralCoercivity
public import GoldbachKurtosisReductions.Ch4_MajorArcPinchTrigonometricRecoilAndWienerProjection
public import GoldbachKurtosisReductions.Ch5_HardyLittlewoodKurtosisAndGlobalGoldbachSynthesis
public import GoldbachKurtosisReductions.MainResults
public import GoldbachKurtosisReductions.Ch6_ConcreteBilinearClosure
public import GoldbachKurtosisReductions.Ch7_EdgeSemiprimeNegligibility
public import GoldbachKurtosisReductions.Ch7A_DyadicPrimeReciprocal
public import GoldbachKurtosisReductions.Ch7B_TwoFormCRT
public import GoldbachKurtosisReductions.Ch7C_SelbergDiagonalization
public import GoldbachKurtosisReductions.Ch7D_RadicalHarmonicLowerBound
public import GoldbachKurtosisReductions.Ch7E_UnconditionalEdgeClosure
public import GoldbachKurtosisReductions.Ch8_TwoSidedLiouvillePolarization
public import GoldbachKurtosisReductions.Ch9_CentralWindowDebtAndRepayment

@[expose] public section

/-!
# Goldbach Kurtosis Reductions — Root Module

Exports Chapters 1–9 (`103+` theorems) and `13` standalone `Challenge.lean` / `comparator.json`
flagship theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), including
the unconditional analytical bound `F_edge ≤ 2 + 12288 B · S(2m) · (2m log log(2m)) / log³(2m)`,
two-sided Liouville polarization `∑_{a ∈ R_H(2m)} (-1)^{Ω(a)} = N₂₂ - N₁₁ = S₂ - S₁`, and
central-window local debt erasure (`t → ⌊√m⌋`) & mesoscopic repayment closure.
-/

end
