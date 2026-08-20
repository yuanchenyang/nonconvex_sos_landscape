import TernarySextic.TernarySexticProof.FlatLefschetz55InterpolationResidues
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases
import TernarySextic.TernarySexticProof.GcdFreeFlatLefschetzRankCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The completed local `(5,5)` interpolation calculation, packaged as a
rankwise theorem.  The only input left explicit here is the global middle
Hilbert monotonicity statement proved by the small-growth branch. -/

/-- Middle Hilbert monotonicity for sextic apolar functionals. -/
def HasApolarMiddleHilbertMonotonicity : Prop :=
  ∀ lambda : ApolarFunctional,
    apolarHilbertValue lambda 2 4 ≤ apolarHilbertValue lambda 3 3

/-- The flat `(5,5)` residue calculation supplies the complete rank-five
interpolation theorem as soon as middle Hilbert monotonicity is available. -/
theorem gcdFreeRankFlatInterpolation_five_of_middleHilbertMonotonicity
    (hmono : HasApolarMiddleHilbertMonotonicity) :
    HasGcdFreeRankFlatInterpolationTheorem 5 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hpair := residual_flat_hilbert_pair_55_of_rank_five
    hu hsocp.1 hli hgcdFree hrank (hmono (residualFunctional B p u))
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_five
      hu hsocp.1 hli hgcdFree hrank
        (hmono (residualFunctional B p u))
  refine ⟨ell, hflat, ⟨?_⟩⟩
  exact flatSyzygyInterpolationData_of_flat55
    hu hsocp.1 hli hpair.1 hpair.2 ell hflat

end TernarySextic
