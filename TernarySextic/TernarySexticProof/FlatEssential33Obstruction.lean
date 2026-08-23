import TernarySextic.TernarySexticProof.FlatCubicSyzygyGlobalLifting
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # The finite obstruction in the essential flat `(3,3)` branch

The flat coefficient space has real dimension `5 * 3 = 15`.  The target of
the coefficient obstruction is the degree-six quotient by products of the
five factor cubics with the cubic apolar kernel.  A fourteen-dimensional
product therefore forces a nonzero honest exact cubic-syzygy class. -/

/-- Coordinatewise flat restriction has fifteen-dimensional range in a
flat algebra of Hilbert value three. -/
theorem finrank_range_flatRhoThreeVector_eq_fifteen_of_hilbert_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.finrank ℝ (LinearMap.range (flatRhoThreeVector hflat)) = 15 := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  have hrange : LinearMap.range (flatRhoThreeVector hflat) = ⊤ :=
    LinearMap.range_eq_top.mpr (flatRhoThreeVector_surjective hflat)
  rw [hrange, finrank_top, Module.finrank_pi_fintype,
    finrank_flatOperatorAlgebra hflat, h2]
  norm_num

/-- A fourteen-dimensional `U · I₃` product already forces one exact
cubic syzygy whose flat coefficient vector is nonzero. -/
theorem exists_nonzero_flatCubicSyzygyClass_of_hilbert_three_product_ge_fourteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hproduct : 14 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      c ∈ flatCubicSyzygyClassSpace hflat u hu ∧ c ≠ 0 := by
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
    Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let E := flatRhoThreeVector hflat
  have hErange : Module.finrank ℝ (LinearMap.range E) = 15 := by
    simpa [E] using
      finrank_range_flatRhoThreeVector_eq_fifteen_of_hilbert_three hflat h2
  have hquot : Module.finrank ℝ
      (Form 6 ⧸ (LinearMap.ker E).map T) ≤ 14 := by
    have hmap : (LinearMap.ker E).map T =
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat)) := by
      simpa [T, E] using map_rankOneCoefficientKernel_eq_product
        hflat u hu
    rw [hmap]
    change Module.finrank ℝ
      (Form (3 + 3) ⧸
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat))) ≤ 14
    have hdim :=
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))).finrank_quotient_add_finrank
    rw [finrank_form_six] at hdim
    omega
  have hlt : Module.finrank ℝ
      (Form 6 ⧸ (LinearMap.ker E).map T) <
      Module.finrank ℝ (LinearMap.range E) := by
    rw [hErange]
    omega
  obtain ⟨f, hfT, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_obstruction_finrank_lt T E hlt
  refine ⟨E f, ?_, hfE⟩
  exact ⟨f, LinearMap.mem_ker.mpr hfT, rfl⟩

end TernarySextic
