import TernarySextic.TernarySexticProof.BinaryFlat33AdaptedUniversalPersistenceProof
import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # Fixed-degree interpolation for the binary `(3,3)` branch

The local binary cofactor construction produces a vector `sigma * z` in the
kernel of the two-row cofactor matrix.  To obtain the universal class used by
the Hessian argument, it is enough to lift its products by degree-one forms.
This file records that exact target as a real subspace and converts its lifting
problem into a degree-six correction inclusion.

The final all-cofactor-relations predicate is deliberately only a sufficient
condition.  Its proof obligation is a concrete equality of finite-dimensional
degree-six images; no unformalized regularity assertion is used below.
-/

/-- Multiply a fixed flat coefficient vector by the restriction of a linear
form. -/
def binaryFlat33LinearMultipleMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    Form 1 →ₗ[ℝ] (Fin 5 → FlatOperatorAlgebra hflat) where
  toFun x i := flatRhoOne hflat x * d i
  map_add' := by
    intro x y
    funext i
    simp only [map_add, Pi.add_apply, add_mul]
  map_smul' := by
    intro r x
    funext i
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact Algebra.smul_mul_assoc r (flatRhoOne hflat x) (d i)

@[simp] theorem binaryFlat33LinearMultipleMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) (x : Form 1) (i : Fin 5) :
    binaryFlat33LinearMultipleMap hflat d x i =
      flatRhoOne hflat x * d i := rfl

/-- The exact three-dimensional-or-smaller selected target needed by
`binaryFlat33_adaptedUniversalClass_of_linearLifts`. -/
def binaryFlat33LinearMultipleTargetSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  LinearMap.range (binaryFlat33LinearMultipleMap hflat d)

/-- The real vector space underlying all exact binary cofactor relations over
the flat operator algebra. -/
def binaryFlat33CofactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  (LinearMap.ker (flat33CofactorRelationMap a c)).restrictScalars ℝ

/-- A visible local cofactor relation becomes exact after multiplying by a
maximal-socle scalar, and all of its linear-form multiples remain exact. -/
theorem binaryFlat33_linearMultipleTargetSpace_le_cofactorRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (z : Fin 5 → FlatOperatorAlgebra hflat)
    (hz : IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z) :
    binaryFlat33LinearMultipleTargetSpace hflat (leftMulVector sigma z) ≤
      binaryFlat33CofactorRelationSpace a c := by
  rintro d ⟨x, rfl⟩
  have hsigmaZ : sigma • z ∈
      LinearMap.ker (flat33CofactorRelationMap a c) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (flat33CofactorRelationMap a c) m.asIdeal sigma hsigmaSocle z hz.1
  have hx := (LinearMap.ker (flat33CofactorRelationMap a c)).smul_mem
    (flatRhoOne hflat x) hsigmaZ
  simpa only [binaryFlat33LinearMultipleMap_apply, Pi.smul_apply,
    smul_eq_mul, leftMulVector] using hx

/-- Selected degree-six correction condition for one socle-supported
cofactor vector.  It asks only that products of cubic lifts of its
linear-multiple target can be cancelled by cubic coefficients vanishing on
the flat scheme. -/
def HasBinaryFlat33SelectedLinearDegreeSixCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) : Prop :=
  ((binaryFlat33LinearMultipleTargetSpace hflat d).comap
      (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ≤
    (LinearMap.ker (flatRhoThreeVector hflat)).map
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))

/-- The selected correction inclusion is exactly the assertion that every
linear multiple has an honest cubic-coefficient syzygy lift. -/
theorem binaryFlat33_selectedLinearCorrection_iff_target_le_classSpace
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat) :
    HasBinaryFlat33SelectedLinearDegreeSixCorrection hu ell hflat d ↔
      binaryFlat33LinearMultipleTargetSpace hflat d ≤
        flatCubicSyzygyClassSpace hflat u hu := by
  let E := flatRhoThreeVector hflat
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let U := binaryFlat33LinearMultipleTargetSpace hflat d
  have hE : Function.Surjective E := flatRhoThreeVector_surjective hflat
  change (U.comap E).map T ≤ (LinearMap.ker E).map T ↔
    U ≤ (LinearMap.ker T).map E
  exact (submodule_le_map_ker_iff_comap_map_le_kernel_map E hE T U).symm

/-- Pointwise honest lifts in the form expected by the adapted universal
class theorem. -/
theorem exists_binaryFlat33_linearLift_of_selectedCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hcorrect : HasBinaryFlat33SelectedLinearDegreeSixCorrection
      hu ell hflat d) (x : Form 1) :
    ∃ v : Fin 5 → Form 3,
      v ∈ LinearMap.ker
          (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
        flatRhoThreeVector hflat v = fun i ↦
          flatRhoOne hflat x * d i := by
  have htarget :=
    (binaryFlat33_selectedLinearCorrection_iff_target_le_classSpace
      hu ell hflat d).mp hcorrect
  have hx : binaryFlat33LinearMultipleMap hflat d x ∈
      binaryFlat33LinearMultipleTargetSpace hflat d := ⟨x, rfl⟩
  obtain ⟨v, hv, hvRho⟩ := htarget hx
  exact ⟨v, hv, hvRho⟩

/-- All-relation degree-six correction.  This is a convenient uniform
sufficient condition, stronger than the selected condition above. -/
def HasBinaryFlat33CofactorDegreeSixRelationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ((binaryFlat33CofactorRelationSpace (hflat := hflat) a c).comap
      (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ≤
    (LinearMap.ker (flatRhoThreeVector hflat)).map
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))

/-- The uniform cofactor correction restricts to the exact selected target
produced by actual binary flat local data. -/
theorem binaryFlat33_selectedLinearCorrection_of_cofactorRelationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (z : Fin 5 → FlatOperatorAlgebra hflat)
    (hz : IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z)
    (hcorrect : HasBinaryFlat33CofactorDegreeSixRelationCorrection
      hu ell hflat a c) :
    HasBinaryFlat33SelectedLinearDegreeSixCorrection
      hu ell hflat (leftMulVector sigma z) := by
  intro q hq
  apply hcorrect
  rcases hq with ⟨v, hv, rfl⟩
  exact ⟨v,
    binaryFlat33_linearMultipleTargetSpace_le_cofactorRelationSpace
      hflat a c m sigma hsigmaSocle z hz hv, rfl⟩

/-- The concrete binary degree-six correction supplies precisely the
`hlinear` family and hence the adapted universal class. -/
theorem binaryFlat33_adaptedUniversalClass_of_cofactorRelationCorrection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hcorrect : HasBinaryFlat33CofactorDegreeSixRelationCorrection
      hu ell hflat a c) :
    HasBinaryFlat33SocleAdaptedUniversalClass hu ell hflat a c := by
  apply binaryFlat33_adaptedUniversalClass_of_linearLifts
    hu ell hflat a c
  intro m sigma _hsigma hsigmaSocle
  let z := binaryFlat33SelectedLocalCofactorRelation hflat a c m
  have hz : IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z :=
    binaryFlat33SelectedLocalCofactorRelation_visible hflat a c m
  refine ⟨z, hz, ?_⟩
  intro x
  exact exists_binaryFlat33_linearLift_of_selectedCorrection
    hu ell hflat (leftMulVector sigma z)
      (binaryFlat33_selectedLinearCorrection_of_cofactorRelationCorrection
        hu ell hflat a c m sigma hsigmaSocle z hz hcorrect) x

/-- The stronger all-cofactor correction reduces to one equality of
finite-dimensional degree-six images.  This is the smallest uniform
remaining equality exposed by this module. -/
theorem binaryFlat33_cofactorRelationCorrection_iff_finrank_eq
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) :
    HasBinaryFlat33CofactorDegreeSixRelationCorrection hu ell hflat a c ↔
      Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))) =
        Module.finrank ℝ
          (((binaryFlat33CofactorRelationSpace (hflat := hflat) a c).comap
            (flatRhoThreeVector hflat)).map
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))) := by
  let E := flatRhoThreeVector hflat
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  let U := binaryFlat33CofactorRelationSpace (hflat := hflat) a c
  have hker : LinearMap.ker E ≤ U.comap E := by
    intro v hv
    change E v ∈ U
    rw [LinearMap.mem_ker.mp hv]
    exact U.zero_mem
  have hle : (LinearMap.ker E).map T ≤ (U.comap E).map T :=
    Submodule.map_mono hker
  constructor
  · intro hcorrect
    have heq : (LinearMap.ker E).map T = (U.comap E).map T :=
      le_antisymm hle hcorrect
    rw [heq]
  · intro hdim
    have heq : (LinearMap.ker E).map T = (U.comap E).map T :=
      Submodule.eq_of_le_of_finrank_eq hle hdim
    exact heq.symm.le

end TernarySextic
