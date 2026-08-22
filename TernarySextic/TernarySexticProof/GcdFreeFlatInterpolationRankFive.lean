import TernarySextic.TernarySexticProof.FlatLefschetz55InterpolationResidues
import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankCases
import TernarySextic.TernarySexticProof.GcdFreeFlatLefschetzRankCases
import TernarySextic.TernarySexticProof.SmallApolarGrowthMonotonicity

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The completed local `(5,5)` interpolation calculation, packaged as a
rankwise theorem.  The only input left explicit here is the five-dimensional
cubic Gotzmann equality statement, which supplies middle Hilbert
monotonicity in the gcd-free branch. -/

/-- The flat `(5,5)` residue calculation supplies the complete rank-five
interpolation theorem as soon as the five-dimensional Gotzmann equality is
available. -/
theorem gcdFreeRankFlatInterpolation_five_of_gotzmannFive
    (hfive : HasFiveDimensionalCubicGotzmannEquality) :
    HasGcdFreeRankFlatInterpolationTheorem 5 := by
  intro B p u _hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  have hmono :=
    residual_apolarHilbertValue_two_four_le_three_three_of_gcdFree hfive
      hu hsocp.1 hli hgcdFree
  have hpair := residual_flat_hilbert_pair_55_of_rank_five
    hu hsocp.1 hli hgcdFree hrank hmono
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_five
      hu hsocp.1 hli hgcdFree hrank hmono
  refine ⟨ell, hflat, ⟨?_⟩⟩
  exact flatSyzygyInterpolationData_of_flat55
    hu hsocp.1 hli hpair.1 hpair.2 ell hflat

end TernarySextic
