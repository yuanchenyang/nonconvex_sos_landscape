import TernarySextic.TernarySexticProof.FlatLefschetz44CommonPrimitive
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurch33

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! Coordinate saturation for the primitive common-factor `(2,2,3)`
Hilbert--Burch matrix. -/

/-- The two explicit homogeneous columns, bundled as a `Fin 2` family. -/
def flat44CommonHomogeneousColumns
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    Fin 2 → Fin 3 → HomogeneousPolynomial :=
  ![flat44CommonHomogeneousFirstColumn D,
    flat44CommonHomogeneousSecondColumn D R]

/-- The explicit mixed Hilbert--Burch columns give all syzygies of the
tagged generator vector. -/
theorem flat44Common_hilbertBurch_exact
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    HilbertBurchSyzygyExact (flat44CommonHomogeneousGenerators D)
      (flat44CommonHomogeneousColumns D R) := by
  let u := flat44CommonHomogeneousFirstColumn D
  let v := flat44CommonHomogeneousSecondColumn D R
  have hcross : koszulCross3 u v =
      flat44CommonHomogeneousGenerators D := by
    exact flat44Common_cross_eq_generators D R
  have hmNe : koszulCross3 u v ≠ 0 := by
    intro hzero
    have hq0 := congrFun (hcross.symm.trans hzero) (0 : Fin 3)
    apply LinearIndependent.ne_zero (0 : Fin 2)
      (degreeTwoApolarQuadrics44_linearIndependent lambda h2)
    apply homogenizeForm_injective 2
    simpa [flat44CommonHomogeneousGenerators] using hq0
  have hmPrimitive : IsPrimitiveVector (koszulCross3 u v) := by
    rw [hcross]
    exact flat44CommonHomogeneousGenerators_isPrimitive D hnoCommon
  have hExact :=
    hilbertBurchSyzygyExact_of_primitive_cross hmNe hmPrimitive
  rw [hcross] at hExact
  simpa [flat44CommonHomogeneousColumns, u, v] using hExact

/-- The explicit column-combination map is injective. -/
theorem flat44Common_hilbertBurch_columnInjective
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    Function.Injective
      (hilbertBurchColumnCombination
        (flat44CommonHomogeneousColumns D R)) := by
  let u := flat44CommonHomogeneousFirstColumn D
  let v := flat44CommonHomogeneousSecondColumn D R
  have hcross : koszulCross3 u v =
      flat44CommonHomogeneousGenerators D :=
    flat44Common_cross_eq_generators D R
  have hmNe : koszulCross3 u v ≠ 0 := by
    intro hzero
    have hq0 := congrFun (hcross.symm.trans hzero) (0 : Fin 3)
    apply LinearIndependent.ne_zero (0 : Fin 2)
      (degreeTwoApolarQuadrics44_linearIndependent lambda h2)
    apply homogenizeForm_injective 2
    simpa [flat44CommonHomogeneousGenerators] using hq0
  simpa [flat44CommonHomogeneousColumns, u, v] using
    (hilbertBurchColumnCombination_injective_of_cross_ne_zero hmNe)

/-- The primitive common-factor Hilbert--Burch ideal has a projectively
regular homogeneous linear form. -/
theorem exists_flat44Common_homogeneous_regular_form
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ∃ ell : homogeneousLinearSystem,
      IsSMulRegular
        (HomogeneousPolynomial ⧸
          homogeneousHilbertBurchIdeal
            (flat44CommonHomogeneousGenerators D)) ell.1 := by
  have hcolumns : HilbertBurchColumnsAreSyzygies
      (flat44CommonHomogeneousGenerators D)
      (flat44CommonHomogeneousColumns D R) := by
    let u := flat44CommonHomogeneousFirstColumn D
    let v := flat44CommonHomogeneousSecondColumn D R
    have hcross : koszulCross3 u v =
        flat44CommonHomogeneousGenerators D :=
      flat44Common_cross_eq_generators D R
    rw [← hcross]
    simpa [flat44CommonHomogeneousColumns, u, v] using
      (cross_columns_are_syzygies u v)
  exact exists_homogeneousHilbertBurch_regular_linear_form hcolumns
    (flat44Common_hilbertBurch_exact D R hnoCommon)
    (flat44Common_hilbertBurch_columnInjective D R)

end TernarySextic
