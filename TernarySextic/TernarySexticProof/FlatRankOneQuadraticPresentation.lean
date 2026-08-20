import TernarySextic.TernarySexticProof.FlatRankOnePointIdeal
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationCore
import TernarySextic.TernarySexticProof.Catalecticant

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # A two-row quadratic presentation in the rank-one branch

First-order criticality puts every factor cubic in the rank-one point ideal.
The preceding file identifies that ideal with the cubic multiples of two
independent linear equations.  Here we choose quadratic coefficients for
all five factors simultaneously and record the resulting sufficient
two-row relation map.  A cubic vector in its kernel is automatically an
honest syzygy of the original five factor cubics. -/

/-- Quadratic coefficients of all five factor cubics with respect to the two
linear generators of the rank-one point ideal. -/
structure RankOneFactorQuadraticPresentation
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) where
  pointBasis : RankOneLinearKernelBasis hflat
  coefficient : Fin 5 → Fin 2 → Form 2
  factor_eq : ∀ i : Fin 5,
    admissiblePointCubics u hu i =
      formMul (pointBasis.linear 0 : Form 1) (coefficient i 0) +
        formMul (pointBasis.linear 1 : Form 1) (coefficient i 1)

/-- First-order criticality supplies the simultaneous quadratic
presentation of the five factors. -/
theorem exists_rankOneFactorQuadraticPresentation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1) :
    Nonempty (RankOneFactorQuadraticPresentation hflat u hu) := by
  obtain ⟨D⟩ := exists_rankOneLinearKernelBasis hflat h2
  have hzero : ∀ i : Fin 5,
      flatRhoThree hflat (admissiblePointCubics u hu i) = 0 := by
    intro i
    apply (flatRhoThree_eq_zero_iff hflat _).2
    exact (mem_leftApolarKernel_iff_mem_catalecticantKernel
      (B := B) (p := p) (u := u)
      (q := admissiblePointCubics u hu i)).2
        (spanU_le_catalecticantKernel hu hfocp
          (Submodule.subset_span ⟨i, rfl⟩))
  choose q hq using fun i : Fin 5 ↦
    exists_rankOne_pointIdeal_quadratic_coefficients
      h2 D (admissiblePointCubics u hu i) (hzero i)
  exact ⟨⟨D, q, hq⟩⟩

/-- The two quadratic-row product equations attached to a rank-one factor
presentation. -/
def rankOneQuadraticRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (D : RankOneFactorQuadraticPresentation hflat u hu) :
    (Fin 5 → Form 3) →ₗ[ℝ] (Fin 2 → Form 5) where
  toFun c j := ∑ i : Fin 5, formMul (D.coefficient i j) (c i)
  map_add' := by
    intro c d
    funext j
    simp [Finset.sum_add_distrib, formMul_add_right]
  map_smul' := by
    intro r c
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, formMul_smul_right,
      Finset.smul_sum]

@[simp] theorem rankOneQuadraticRelationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (D : RankOneFactorQuadraticPresentation hflat u hu)
    (c : Fin 5 → Form 3) (j : Fin 2) :
    rankOneQuadraticRelationMap D c j =
      ∑ i : Fin 5, formMul (D.coefficient i j) (c i) := rfl

/-- A simultaneous relation of the two quadratic rows is an exact relation
of the original factor cubics. -/
theorem indexedFormMulMap_eq_zero_of_rankOneQuadraticRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (D : RankOneFactorQuadraticPresentation hflat u hu)
    (c : Fin 5 → Form 3)
    (hc : rankOneQuadraticRelationMap D c = 0) :
    indexedFormMulMap (admissiblePointCubics u hu) c = 0 := by
  have hrow : ∀ j : Fin 2,
      ∑ i : Fin 5, formMul (D.coefficient i j) (c i) = 0 := by
    intro j
    exact congrFun hc j
  rw [indexedFormMulMap_apply]
  calc
    (∑ i : Fin 5, formMul (admissiblePointCubics u hu i) (c i)) =
        ∑ i : Fin 5,
          formMul
            (formMul (D.pointBasis.linear 0 : Form 1)
                (D.coefficient i 0) +
              formMul (D.pointBasis.linear 1 : Form 1)
                (D.coefficient i 1))
            (c i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [D.factor_eq i]
    _ = formMul (D.pointBasis.linear 0 : Form 1)
          (∑ i : Fin 5, formMul (D.coefficient i 0) (c i)) +
        formMul (D.pointBasis.linear 1 : Form 1)
          (∑ i : Fin 5, formMul (D.coefficient i 1) (c i)) := by
      have hsplit :
          (∑ i : Fin 5,
              formMul
                (formMul (D.pointBasis.linear 0 : Form 1)
                    (D.coefficient i 0) +
                  formMul (D.pointBasis.linear 1 : Form 1)
                    (D.coefficient i 1))
                (c i)) =
            ∑ i : Fin 5,
              (formMul
                  (formMul (D.pointBasis.linear 0 : Form 1)
                    (D.coefficient i 0)) (c i) +
                formMul
                  (formMul (D.pointBasis.linear 1 : Form 1)
                    (D.coefficient i 1)) (c i)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact formMul_add_left _ _ _
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · calc
          (∑ i : Fin 5,
              formMul
                (formMul (D.pointBasis.linear 0 : Form 1)
                  (D.coefficient i 0)) (c i)) =
              ∑ i : Fin 5,
                formMul (D.pointBasis.linear 0 : Form 1)
                  (formMul (D.coefficient i 0) (c i)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            apply Subtype.ext
            simp [formMul, mul_assoc]
          _ = formMul (D.pointBasis.linear 0 : Form 1)
                (∑ i : Fin 5,
                  formMul (D.coefficient i 0) (c i)) := by
            change (∑ i : Fin 5,
              formMulLeft (b := 5)
                (D.pointBasis.linear 0 : Form 1)
                (formMul (D.coefficient i 0) (c i))) =
              formMulLeft (b := 5)
                (D.pointBasis.linear 0 : Form 1)
                (∑ i : Fin 5,
                  formMul (D.coefficient i 0) (c i))
            rw [map_sum]
      · calc
          (∑ i : Fin 5,
              formMul
                (formMul (D.pointBasis.linear 1 : Form 1)
                  (D.coefficient i 1)) (c i)) =
              ∑ i : Fin 5,
                formMul (D.pointBasis.linear 1 : Form 1)
                  (formMul (D.coefficient i 1) (c i)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            apply Subtype.ext
            simp [formMul, mul_assoc]
          _ = formMul (D.pointBasis.linear 1 : Form 1)
                (∑ i : Fin 5,
                  formMul (D.coefficient i 1) (c i)) := by
            change (∑ i : Fin 5,
              formMulLeft (b := 5)
                (D.pointBasis.linear 1 : Form 1)
                (formMul (D.coefficient i 1) (c i))) =
              formMulLeft (b := 5)
                (D.pointBasis.linear 1 : Form 1)
                (∑ i : Fin 5,
                  formMul (D.coefficient i 1) (c i))
            rw [map_sum]
    _ = 0 := by rw [hrow 0, hrow 1, formMul_zero_right,
      formMul_zero_right, add_zero]

/-- The evaluated image of the two-row quadratic kernel embeds in the exact
cubic-syzygy class space. -/
theorem map_ker_rankOneQuadraticRelationMap_le_flatCubicSyzygyClassSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    {u : RankFiveVec} {hu : IsAdmissiblePoint u}
    (D : RankOneFactorQuadraticPresentation hflat u hu) :
    (LinearMap.ker (rankOneQuadraticRelationMap D)).map
        (flatRhoThreeVector hflat) ≤
      flatCubicSyzygyClassSpace hflat u hu := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c,
    LinearMap.mem_ker.mpr
      (indexedFormMulMap_eq_zero_of_rankOneQuadraticRelation D c
        (LinearMap.mem_ker.mp hc)),
    rfl⟩

/-- A nonzero evaluated two-row relation closes the rank-one interpolation
branch. -/
theorem nonempty_flatSyzygyInterpolationData_of_rankOneQuadraticRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (D : RankOneFactorQuadraticPresentation hflat u hu)
    (c : Fin 5 → Form 3)
    (hc : rankOneQuadraticRelationMap D c = 0)
    (hcEval : flatRhoThreeVector hflat c ≠ 0) :
    Nonempty (FlatSyzygyInterpolationData B p u ell hflat) := by
  apply Nonempty.intro
  apply flatSyzygyInterpolationData_of_rankOne_nonzeroCubicSyzygyClass
    hu ell hflat h2 (flatRhoThreeVector hflat c)
  · apply map_ker_rankOneQuadraticRelationMap_le_flatCubicSyzygyClassSpace
      D
    exact ⟨c, LinearMap.mem_ker.mpr hc, rfl⟩
  · exact hcEval

end TernarySextic
