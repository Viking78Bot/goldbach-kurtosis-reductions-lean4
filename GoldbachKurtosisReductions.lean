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

@[expose] public section

/-!
# Goldbach Kurtosis Reductions — Root Module

Exports Chapters 1–7E (`90+` theorems) and `11` standalone `Challenge.lean` / `comparator.json`
flagship theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), including
the unconditional analytical bound `F_edge ≤ 2 + 12288 B · S(2m) · (2m log log(2m)) / log³(2m)`.
-/

end
