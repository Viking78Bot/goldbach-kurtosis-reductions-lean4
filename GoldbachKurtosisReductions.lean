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
public import GoldbachKurtosisReductions.Ch12_GrandBackSubstitutionAndViseCollapse
public import GoldbachKurtosisReductions.Ch13_UniversalSemiprimeBijectionAndRemainderMoments

@[expose] public section

/-!
# Goldbach Kurtosis Reductions — Root Module

Exports Chapters 1–13 (`125+` theorems) and `17` standalone `Challenge.lean` / `comparator.json`
flagship theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), including
unconditional `F_edge = o(HL)`, two-sided Liouville polarization, central-window debt erasure,
single-parabola / Gaussian-circle local debt compression, quantifier-inverted circle-world inflation
`S = S₀ ∪ S₊`, grand upward back-substitution into Theorem 1.7, and the universal multi-center
semiprime bijection `4n = U² - V²` with double-bridge `P = G - F = T - 2B + C` and offset-free `U*`
fourth-moment (`M₄ < 1`) / one-sided deficit closure.
-/

end
