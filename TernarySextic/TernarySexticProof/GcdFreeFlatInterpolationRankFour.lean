import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationCoprimeEndpoint
import TernarySextic.TernarySexticProof.FlatLefschetz44Common
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases
import TernarySextic.TernarySexticProof.GcdFreeHilbertRankCases
import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowGotzmannFiveAssembly

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The rank-four gcd-free branch, split by whether the canonical quadratic
apolar pair has a common linear factor.  The coprime half is the completed
complete-intersection calculation; the common-factor half is the `(2,2,3)`
Hilbert--Burch branch, exposed here as an explicit interface. -/

/-- Interpolation data in the common-factor `(2,2,3)` flat `(4,4)` branch. -/
def HasCommonFactor44FlatInterpolation : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    IsAdmissiblePoint u →
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    ∀ (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4),
      apolarHilbertValue (residualFunctional B p u) 3 3 = 4 →
      QuadraticPairHasCommonLinearFactor
        (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2) →
      ∃ ell : Form 1,
        ∃ hflat : IsFlatLefschetzForm (residualFunctional B p u) ell,
          Nonempty (FlatSyzygyInterpolationData B p u ell hflat)

/-- The rank-four interpolation theorem follows from the coprime endpoint
and the common-factor interface. -/
theorem gcdFreeRankFlatInterpolation_four_of_commonFactor44
    (hcommon : HasCommonFactor44FlatInterpolation) :
    HasGcdFreeRankFlatInterpolationTheorem 4 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :=
    residual_apolarHilbertValue_two_four_le_three_three
      hu hsocp.1 hli hgcdFree
  obtain ⟨h2, h3⟩ := residual_flat_hilbert_pair_44_of_rank_four
    hu hsocp.1 hli hgcdFree hrank hmono
  by_cases hpair : QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
  · exact hcommon B p u hu hsocp.1 hli hgcdFree h2 h3 hpair
  · exact exists_flatSyzygyInterpolationData_of_coprime44Hilbert
      hu hsocp.1 hli h2 h3 hpair

end TernarySextic
