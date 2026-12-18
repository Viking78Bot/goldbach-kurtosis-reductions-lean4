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
public import GoldbachKurtosisReductions.Ch10_SingleParabolaAndGaussianCircleDebt
public import GoldbachKurtosisReductions.Ch11_CircleWorldInflationAndThreeLayerCake

@[expose] public section

/-!
# Goldbach Kurtosis Reductions — Root Module

Exports Chapters 1–11 (`115+` theorems) and `15` standalone `Challenge.lean` / `comparator.json`
flagship theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), including
unconditional `F_edge = o(HL)`, two-sided Liouville polarization, central-window debt erasure,
single-parabola `a = J² - x²` / Gaussian-circle `x² + y² = 2(J² - m)` local debt compression, and
quantifier-inverted circle-world inflation `S = S₀ ∪ S₊` with the fractal `2J` prime mirror.
-/

end
