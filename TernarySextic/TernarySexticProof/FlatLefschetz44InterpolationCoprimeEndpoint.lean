import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationSharpBounds
import TernarySextic.TernarySexticProof.FlatLefschetz44
import TernarySextic.TernarySexticProof.Catalecticant

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The canonical endpoint of the coprime flat `(4,4)` interpolation
calculation.  This file deliberately makes the coprimality hypothesis
explicit: the complementary common-factor `(2,2,3)` branch has a different
Hilbert--Burch presentation. -/

/-- At a first-order critical point, every factor cubic belongs to the
cubic range of the canonical coprime quadratic pair in the `(4,4)` Hilbert
branch. -/
theorem admissiblePointCubics_mem_canonicalQuadraticPairRange_44
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 4)
    (hcoprime : ¬ QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)) :
    ∀ i : Fin 5, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap
        (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)) := by
  intro i
  change admissiblePointCubics u hu i ∈
    LinearMap.range (quadricPairLinearCombination
      (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2))
  rw [range_quadricPairLinearCombination_eq_apolarKernel_44
    (residualFunctional B p u) h2 h3 hcoprime,
    mem_leftApolarKernel_iff_mem_catalecticantKernel]
  exact spanU_le_catalecticantKernel hu hfocp
    (Submodule.subset_span ⟨i, rfl⟩)

/-- A chosen flat Lefschetz form in the canonical coprime `(4,4)` Hilbert
branch carries the complete exact syzygy-interpolation package. -/
def flatSyzygyInterpolationData_of_coprime44Hilbert
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (huLI : LinearIndependent ℝ u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 4)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hcoprime : ¬ QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_coprime44ApolarQuadraticPair
    hu huLI ell hflat
    (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)
    (degreeTwoApolarQuadrics44_linearIndependent
      (residualFunctional B p u) h2)
    hcoprime
    (degreeTwoApolarQuadrics44_mem (residualFunctional B p u) h2)
    (admissiblePointCubics_mem_canonicalQuadraticPairRange_44
      hu hfocp h2 h3 hcoprime)

/-- The canonical coprime `(4,4)` Hilbert branch admits a flat Lefschetz
form together with exact interpolation data. -/
theorem exists_flatSyzygyInterpolationData_of_coprime44Hilbert
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (huLI : LinearIndependent ℝ u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 4)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 4)
    (hcoprime : ¬ QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 (residualFunctional B p u) h2)) :
    ∃ ell : Form 1,
      ∃ hflat : IsFlatLefschetzForm (residualFunctional B p u) ell,
        Nonempty (FlatSyzygyInterpolationData B p u ell hflat) := by
  obtain ⟨ell, hflat⟩ := exists_flatLefschetzForm_44
    (residualFunctional B p u) h2 h3 hcoprime
  exact ⟨ell, hflat,
    ⟨flatSyzygyInterpolationData_of_coprime44Hilbert
      hu hfocp huLI h2 h3 ell hflat hcoprime⟩⟩

end TernarySextic
