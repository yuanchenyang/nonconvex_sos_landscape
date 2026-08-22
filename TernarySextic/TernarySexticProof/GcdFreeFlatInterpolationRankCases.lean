import TernarySextic.TernarySexticProof.CommonFactorNormalForm
import TernarySextic.TernarySexticProof.GcdFreeRankCases
import TernarySextic.TernarySexticProof.FlatApolarPresentation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! A rankwise interface immediately above the remaining local syzygy
calculations.  Each rank branch supplies a flat Lefschetz form together with
exact interpolation data over its finite apolar algebra.  This file converts
that package into the public graded presentation and resolution interfaces. -/

/-- Flat interpolation data for one possible residual catalecticant rank. -/
def HasGcdFreeRankFlatInterpolationTheorem (rank : ℕ) : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    B.IsSymm →
    IsPositiveDefinite B →
    IsSOSSextic p →
    IsAdmissiblePoint u →
    IsSOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = rank →
    ∃ ell : Form 1,
      ∃ hflat : IsFlatLefschetzForm (residualFunctional B p u) ell,
        Nonempty (FlatSyzygyInterpolationData B p u ell hflat)

/-- Exact flat interpolation gives the projectively safe presentation used by
the analytic negative-SOS-summand argument. -/
theorem gcdFreeRankPresentation_of_flatInterpolation
    {rank : ℕ}
    (hflatData : HasGcdFreeRankFlatInterpolationTheorem rank) :
    HasGcdFreeRankPresentationTheorem rank := by
  intro B p u hsymm hpos hp hu hsocp hli hgcdFree hrank
  obtain ⟨ell, hflat, D⟩ :=
    hflatData B p u hsymm hpos hp hu hsocp hli hgcdFree hrank
  exact D.elim fun data ↦
    ⟨data.toGradedApolarInterpolationPresentation⟩

/-- Rankwise flat interpolation therefore closes the corresponding residual
rank branch. -/
theorem gcdFreeRankResolution_of_flatInterpolation
    {rank : ℕ}
    (hflatData : HasGcdFreeRankFlatInterpolationTheorem rank) :
    HasGcdFreeRankResolutionTheorem rank :=
  gcdFreeRankResolution_of_gradedPresentation
    (gcdFreeRankPresentation_of_flatInterpolation hflatData)

/-- Once the five local flat-interpolation calculations are supplied, no
further algebra remains in the public theorem: the existing structural case
split also handles dependent factors and the common-factor branch. -/
theorem ternarySextic_rankFive_no_spurious_socp_of_flatInterpolation_rank_cases
    (h1 : HasGcdFreeRankFlatInterpolationTheorem 1)
    (h2 : HasGcdFreeRankFlatInterpolationTheorem 2)
    (h3 : HasGcdFreeRankFlatInterpolationTheorem 3)
    (h4 : HasGcdFreeRankFlatInterpolationTheorem 4)
    (h5 : HasGcdFreeRankFlatInterpolationTheorem 5) :
    TernarySexticRankFiveNoSpuriousSOCP :=
  ternarySextic_rankFive_no_spurious_socp_of_commonFactor_and_rank_cases
    commonFactorResolution
    (gcdFreeRankResolution_of_flatInterpolation h1)
    (gcdFreeRankResolution_of_flatInterpolation h2)
    (gcdFreeRankResolution_of_flatInterpolation h3)
    (gcdFreeRankResolution_of_flatInterpolation h4)
    (gcdFreeRankResolution_of_flatInterpolation h5)

end TernarySextic
