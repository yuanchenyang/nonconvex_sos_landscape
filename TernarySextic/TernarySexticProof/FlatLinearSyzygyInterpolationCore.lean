import TernarySextic.TernarySexticProof.FlatApolarPresentation
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationInstances
import TernarySextic.TernarySexticProof.MaximalIdealSelectors
import TernarySextic.TernarySexticProof.QuadraticPairLocalRelations
import TernarySextic.TernarySexticProof.RangeFiberLifting
import Mathlib.RingTheory.Artinian.Module

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The ring-linear two-row relation map attached to a five-tuple of
quadratic-pair cofactors in a flat apolar algebra.  This file isolates the
two exactness statements still needed in the `(4,4)` interpolation branch:

* relations in every residue fiber lift to exact relations over the finite
  algebra;
* algebra-valued exact cofactor relations are realized by degree-three
  polynomial syzygies of the five factor cubics.

Given an honest nonisotropic relation in every residue fiber, selector
support, global gluing, and construction of the projective interpolation
presentation are proved here without any further hypothesis. -/

/-- The two-row cofactor matrix over the flat operator algebra. -/
def flatCofactorRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[FlatOperatorAlgebra hflat]
      (Fin 2 → FlatOperatorAlgebra hflat) where
  toFun c j := ∑ i : Fin 5, c i * flatRhoOne hflat (a i j)
  map_add' := by
    intro c d
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext j
    change (∑ i : Fin 5, (r * c i) * flatRhoOne hflat (a i j)) =
      r * ∑ i : Fin 5, c i * flatRhoOne hflat (a i j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

@[simp] theorem flatCofactorRelationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (c : Fin 5 → FlatOperatorAlgebra hflat) (j : Fin 2) :
    flatCofactorRelationMap a c j =
      ∑ i : Fin 5, c i * flatRhoOne hflat (a i j) := rfl

/-- The canonical quotient function.  Writing it with the additive quotient
constructor avoids reconstructing a two-sided-ideal instance from the
opaque flatness proof. -/
def flatMaximalResidueQuotientMk
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    FlatOperatorAlgebra hflat →+
      FlatOperatorAlgebra hflat ⧸ m.asIdeal where
  toFun x := Submodule.Quotient.mk x
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The degree-one flat quotient map followed by reduction at a maximal
ideal.  We keep this as a function because the subsequent two-row relation
map only uses its values; this avoids asking typeclass search to reconstruct
the real-algebra structure of a quotient from an opaque flatness proof. -/
def maximalResidueFlatRhoOne
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Form 1 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
  fun x ↦ flatMaximalResidueQuotientMk hflat m (flatRhoOne hflat x)

/-- The two cofactor rows reduced in a maximal residue field. -/
def maximalResidueCofactorMatrix
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 5 → Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
  fun i j ↦ maximalResidueFlatRhoOne m (a i j)

/-- The full two-row relation space after reduction at a maximal ideal. -/
def flatCofactorResidueRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  exact LinearMap.ker
    (twoRowRelationMap (maximalResidueCofactorMatrix a m))

/-- Reducing the global cofactor map coordinatewise gives the residue-field
cofactor map. -/
theorem twoRowRelationMap_maximalResidueVector
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (c : Fin 5 → FlatOperatorAlgebra hflat) (j : Fin 2) :
    (∑ i : Fin 5, maximalResidueVector m c i *
      maximalResidueCofactorMatrix a m i j) =
      flatMaximalResidueQuotientMk hflat m
        (flatCofactorRelationMap a c j) := by
  simp only [maximalResidueCofactorMatrix,
    maximalResidueFlatRhoOne, maximalResidueVector,
    flatCofactorRelationMap_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rfl

/-- An exact global cofactor relation remains a relation in every residue
fiber. -/
theorem maximalResidueVector_mem_flatCofactorResidueRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : flatCofactorRelationMap a c = 0) :
    maximalResidueVector m c ∈
      flatCofactorResidueRelationSpace a m := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  rw [flatCofactorResidueRelationSpace, LinearMap.mem_ker]
  funext j
  change (∑ i : Fin 5, maximalResidueVector m c i *
    maximalResidueCofactorMatrix a m i j) = 0
  rw [twoRowRelationMap_maximalResidueVector]
  rw [congrFun hc j]
  simp

/-- Coordinatewise surjectivity of reduction to a residue field. -/
theorem exists_maximalResidueVector_eq
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (d : Fin 5 → R ⧸ m.asIdeal) :
    ∃ e : Fin 5 → R, maximalResidueVector m e = d := by
  choose e he using fun i : Fin 5 ↦ Ideal.Quotient.mk_surjective (d i)
  refine ⟨e, funext fun i ↦ ?_⟩
  exact he i

/-- Exact base change for the kernel of the two-row cofactor map: every
residue-field relation has a global exact relation with the same residue.
This is precisely the possible `Tor` obstruction in the `(4,4)` branch. -/
def HasFlatCofactorRangeFiberExactness
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
    d ∈ flatCofactorResidueRelationSpace a m →
      ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
        flatCofactorRelationMap a e = 0 ∧
          maximalResidueVector m e = d

/-- Every maximal residue fiber contains a cofactor relation on which the
coordinate sum of squares is nonzero.  Keeping this local geometric
condition explicit avoids conflating it with the independent kernel base
change condition above. -/
def HasNonisotropicFlatCofactorResidues
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ flatCofactorResidueRelationSpace a m ∧
        coefficientSumSq d ≠ 0

/-- Under range-fiber exactness, every relation over a residue field has an
exact global lift with the prescribed residue vector. -/
theorem exists_exact_flatCofactorRelation_same_residue
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (hfiber : HasFlatCofactorRangeFiberExactness (hflat := hflat) a)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
    (hd : d ∈ flatCofactorResidueRelationSpace a m) :
    ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
      flatCofactorRelationMap a e = 0 ∧
        maximalResidueVector m e = d := by
  exact hfiber m d hd

/-- Range-fiber exactness plus nonisotropic relations in every residue fiber
produces an exact global cofactor relation with unit coordinate sum of
squares. -/
theorem exists_flatCofactorRelation_with_inverse
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (hfiber : HasFlatCofactorRangeFiberExactness (hflat := hflat) a)
    (hlocal : HasNonisotropicFlatCofactorResidues (hflat := hflat) a) :
    ∃ c : Fin 5 → FlatOperatorAlgebra hflat,
      ∃ zInv : FlatOperatorAlgebra hflat,
        flatCofactorRelationMap a c = 0 ∧
          zInv * coefficientSumSq c = 1 := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI artinianR : IsArtinianRing (FlatOperatorAlgebra hflat) :=
    IsArtinianRing.of_finite ℝ (FlatOperatorAlgebra hflat)
  letI finiteMaximalIdeals : Finite
      {I : Ideal (FlatOperatorAlgebra hflat) // I.IsMaximal} :=
    (@IsArtinianRing.setOf_isMaximal_finite
      (FlatOperatorAlgebra hflat) commRingR.toCommSemiring
      artinianR).to_subtype
  letI finiteMaximalSpectrum :
      Finite (MaximalSpectrum (FlatOperatorAlgebra hflat)) :=
    @Finite.of_equiv
      (MaximalSpectrum (FlatOperatorAlgebra hflat))
      {I : Ideal (FlatOperatorAlgebra hflat) // I.IsMaximal}
      finiteMaximalIdeals
      (@MaximalSpectrum.equivSubtype
        (FlatOperatorAlgebra hflat) commRingR.toCommSemiring).symm
  let S := LinearMap.ker (flatCofactorRelationMap (hflat := hflat) a)
  let W := flatCofactorResidueRelationSpace (hflat := hflat) a
  have hraw : ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      d ∈ W m →
        ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
          e ∈ S ∧ maximalResidueVector m e = d := by
    intro m d hd
    obtain ⟨e, he, heResidue⟩ :=
      exists_exact_flatCofactorRelation_same_residue a hfiber m d hd
    exact ⟨e, he, heResidue⟩
  have hlift := selector_supported_lifts_of_raw_lifts
    (R := FlatOperatorAlgebra hflat) S W hraw
  obtain ⟨c, zInv, hcS, hz⟩ :=
    @exists_mem_submodule_with_inverse_of_local_nonisotropic_relation_spaces
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat) algebraR finiteR
      S W hlocal hlift
  exact ⟨c, zInv, hcS, hz⟩

/-- Exact algebra-valued cofactor relations are realized, after arbitrary
multiplication in the flat algebra, by degree-three polynomial syzygies of
the five factor cubics.  This is the second and final algebraic exactness
obligation separated by this file. -/
def HasFlatCofactorSyzygyRealization
    (B : DotForm) (p : Poly) (u : RankFiveVec)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 2 → Form 1) : Prop :=
  ∀ c : Fin 5 → FlatOperatorAlgebra hflat,
    flatCofactorRelationMap a c = 0 →
      ∀ r : FlatOperatorAlgebra hflat,
        ∃ v : RankFiveVec, ∃ hv : IsAdmissibleDirection v,
          A u v = 0 ∧
            ∀ i : Fin 5,
              flatRhoThree hflat (directionCubic v hv i) = c i * r

/-- The complete generic `(4,4)` assembly: the two exactness obligations
produce the flat projective interpolation data consumed by the SOCP
argument. -/
def flatSyzygyInterpolationData_of_cofactor_exactness
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    {ell : Form 1}
    {hflat : IsFlatLefschetzForm (residualFunctional B p u) ell}
    (a : Fin 5 → Fin 2 → Form 1)
    (hfiber : HasFlatCofactorRangeFiberExactness (hflat := hflat) a)
    (hlocal : HasNonisotropicFlatCofactorResidues (hflat := hflat) a)
    (hrealize : HasFlatCofactorSyzygyRealization B p u ell hflat a) :
    FlatSyzygyInterpolationData B p u ell hflat := by
  have hex := exists_flatCofactorRelation_with_inverse a hfiber hlocal
  let c := Classical.choose hex
  have hexInv := Classical.choose_spec hex
  let zInv := Classical.choose hexInv
  have hcz := Classical.choose_spec hexInv
  exact
    { c := c
      zInv := zInv
      zInv_mul_sum_sq := hcz.2
      interpolate := fun r ↦ hrealize c hcz.1 r }

end TernarySextic
