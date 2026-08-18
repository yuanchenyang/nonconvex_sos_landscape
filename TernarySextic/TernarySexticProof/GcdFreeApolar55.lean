import TernarySextic.TernarySexticProof.FlatLefschetz55
import TernarySextic.TernarySexticProof.CommonFactor
import TernarySextic.TernarySexticProof.Catalecticant

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-- A common projective factor of the middle apolar kernel would factor all
five coordinates at a first-order critical point. -/
theorem factorCubicsHaveCommonLinearFactor_of_cubicApolarKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hcommon : CubicApolarKernelHasCommonLinearFactor
      (residualFunctional B p u)) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨ell, hell, hkernel⟩ := hcommon
  have hellVal : ell.1 ≠ 0 := by
    intro hz
    exact hell (Subtype.ext hz)
  choose h hh using fun i : Fin 5 ↦
    hkernel (⟨u i, hu i⟩ : Form 3)
      ((mem_leftApolarKernel_iff_mem_catalecticantKernel).mpr
        (spanU_le_catalecticantKernel hu hfocp
          (Submodule.subset_span ⟨i, rfl⟩)))
  refine ⟨ell, h, hellVal, ?_⟩
  intro i
  exact congrArg Subtype.val (hh i)

/-- The factor-gcd-free hypothesis used by the structural split implies the
projective gcd-free hypothesis required by the flat `(5,5)` branch. -/
theorem no_cubicApolarKernelCommonFactor_of_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    ¬ CubicApolarKernelHasCommonLinearFactor
      (residualFunctional B p u) := by
  intro hcommon
  exact hgcdFree
    (factorCubicsHaveCommonLinearFactor_of_cubicApolarKernel
      hu hfocp hcommon)

end TernarySextic
