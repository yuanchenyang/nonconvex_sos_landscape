import TernarySextic.TernarySexticProof.BinaryFlatSaturatedMinorRelations

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Universal realization from lower-degree exact syzygies

Dividing a common factor from a cubic-coefficient relation creates room in
the coefficient degree.  That room is precisely what is needed to realize
flat-algebra multiples without leaving cubic degree:

* a quadratic relation can be multiplied by a linear representative;
* a linear relation can be multiplied by the always-available quadratic
  representative supplied by `flatRhoTwo_surjective`.

The first construction therefore needs surjectivity of `flatRhoOne`; the
second is unconditional.  These statements are independent of how the
lower-degree syzygy was obtained. -/

/-- Coordinatewise degree-two flat classes. -/
def flatRhoTwoVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    (Fin 5 → Form 2) →ₗ[ℝ]
      (Fin 5 → FlatOperatorAlgebra hflat) where
  toFun s i := flatRhoTwo hflat (s i)
  map_add' := by
    intro s t
    funext i
    exact map_add (flatRhoTwo hflat) (s i) (t i)
  map_smul' := by
    intro r s
    funext i
    exact map_smul (flatRhoTwo hflat) r (s i)

/-- If every flat-algebra element has a linear representative, the flat
classes of an exact quadratic-coefficient syzygy belong to the universal
cubic-syzygy module. -/
theorem flatRhoTwoVector_mem_universal_of_quadraticSyzygy_of_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 2)
    (hs : s ∈ LinearMap.ker
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    (hrho : Function.Surjective (flatRhoOne hflat)) :
    flatRhoTwoVector hflat s ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  obtain ⟨x, hx⟩ := hrho r
  let f : Fin 5 → Form 3 := formMulCoefficientVector s x
  have hf : f ∈ LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) := by
    exact formMulCoefficientVector_mem_kernel
      (admissiblePointCubics u hu) s x hs
  refine ⟨f, hf, ?_⟩
  funext i
  change flatRhoThree hflat (formMul (s i) x) =
    r * flatRhoTwo hflat (s i)
  rw [flatRhoThree_formMul, hx]
  exact (instCommRingFlatOperatorAlgebra hflat).mul_comm _ _

/-- Restoring a quadratic relation with the flat form gives the same
universal class. -/
theorem flatRhoThreeVector_restoreQuadratic_mem_universal_of_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 2)
    (hs : s ∈ LinearMap.ker
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    (hrho : Function.Surjective (flatRhoOne hflat)) :
    flatRhoThreeVector hflat (restoreQuadraticCoefficientVector ell s) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  have htwo :=
    flatRhoTwoVector_mem_universal_of_quadraticSyzygy_of_surjective
      hu hflat s hs hrho
  have heq :
      flatRhoThreeVector hflat (restoreQuadraticCoefficientVector ell s) =
        flatRhoTwoVector hflat s := by
    funext i
    exact flatRhoThree_restoreQuadraticCoefficientVector hflat s i
  rw [heq]
  exact htwo

/-- The flat classes of every exact linear-coefficient syzygy are
universally realizable, because every flat-algebra multiplier has a
quadratic representative. -/
theorem flatRhoOneVector_mem_universal_of_linearSyzygy
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 1)
    (hs : s ∈ LinearMap.ker
      (indexedFormMulMap (b := 1) (admissiblePointCubics u hu))) :
    flatRhoOneVector hflat s ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  obtain ⟨q, hq⟩ := flatRhoTwo_surjective hflat r
  let f : Fin 5 → Form 3 := formMulCoefficientVector s q
  have hf : f ∈ LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) := by
    exact formMulCoefficientVector_mem_kernel
      (admissiblePointCubics u hu) s q hs
  refine ⟨f, hf, ?_⟩
  funext i
  change flatRhoThree hflat (formMul (s i) q) =
    r * flatRhoOne hflat (s i)
  have hcomm : formMul (s i) q = formMul q (s i) := by
    apply Subtype.ext
    exact formMul_comm (s i) q
  rw [hcomm, flatRhoThree_formMul, hq]

/-- Restoring a linear relation with two copies of the flat form gives the
same universal class. -/
theorem flatRhoThreeVector_restoreLinear_mem_universal
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 1)
    (hs : s ∈ LinearMap.ker
      (indexedFormMulMap (b := 1) (admissiblePointCubics u hu))) :
    flatRhoThreeVector hflat (restoreLinearCoefficientVector ell s) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  have hone := flatRhoOneVector_mem_universal_of_linearSyzygy
    hu hflat s hs
  have heq :
      flatRhoThreeVector hflat (restoreLinearCoefficientVector ell s) =
        flatRhoOneVector hflat s := by
    funext i
    exact flatRhoThree_restoreLinearCoefficientVector hflat s i
  rw [heq]
  exact hone

end TernarySextic
