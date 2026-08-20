import TernarySextic.TernarySexticProof.FlatApolarPresentation
import TernarySextic.TernarySexticProof.FlatLinearSyzygyInterpolationInstances
import TernarySextic.TernarySexticProof.MaximalIdealSelectors
import TernarySextic.TernarySexticProof.ProductSpaces
import Mathlib.RingTheory.Artinian.Module

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The largest flat-algebra submodule realized by degree-three polynomial
syzygies.

The kernel of a cofactor matrix need not commute with passage to a residue
field, and even an algebra-valued cofactor relation need not be represented by
a degree-three polynomial syzygy.  The submodule below records exactly the
stronger property needed for interpolation: every algebra multiple is the
flat class of an exact degree-three polynomial syzygy. -/

/-- Tag the coordinates of an admissible factor tuple as cubic forms. -/
def admissiblePointCubics (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    Fin 5 → Form 3 :=
  fun i ↦ ⟨u i, hu i⟩

/-- Apply the degree-three flat quotient map coordinatewise. -/
def flatRhoThreeVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    (Fin 5 → Form 3) →ₗ[ℝ]
      (Fin 5 → FlatOperatorAlgebra hflat) where
  toFun v i := flatRhoThree hflat (v i)
  map_add' := by
    intro v w
    funext i
    simp
  map_smul' := by
    intro r v
    funext i
    simp

/-- Flat coefficient vectors represented by exact degree-three polynomial
syzygies of the five factor cubics.  This is initially only a real vector
space; it need not itself be closed under the flat-algebra action. -/
def flatCubicSyzygyClassSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  (LinearMap.ker
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))).map
    (flatRhoThreeVector hflat)

/-- The largest flat-algebra submodule all of whose algebra multiples are
represented by exact cubic-coefficient polynomial syzygies. -/
def universalFlatCubicSyzygySubmodule
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    Submodule (FlatOperatorAlgebra hflat)
      (Fin 5 → FlatOperatorAlgebra hflat) where
  carrier := {c | ∀ r : FlatOperatorAlgebra hflat,
    (fun i ↦ r * c i) ∈
      flatCubicSyzygyClassSpace hflat u hu}
  zero_mem' := by
    intro r
    simpa only [Pi.zero_apply, mul_zero] using
      (flatCubicSyzygyClassSpace hflat u hu).zero_mem
  add_mem' := by
    intro c d hc hd r
    have hadd :=
      (flatCubicSyzygyClassSpace hflat u hu).add_mem (hc r) (hd r)
    simpa [mul_add] using hadd
  smul_mem' := by
    intro r c hc s
    have hmul := hc (s * r)
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hmul

/-- Membership in the universal submodule gives the exact interpolation
syzygy for every algebra multiplier. -/
theorem exists_cubicSyzygy_of_mem_universalFlatCubicSyzygySubmodule
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c : Fin 5 → FlatOperatorAlgebra hflat)
    (hc : c ∈ universalFlatCubicSyzygySubmodule hflat u hu)
    (r : FlatOperatorAlgebra hflat) :
    ∃ v : RankFiveVec, ∃ hv : IsAdmissibleDirection v,
      A u v = 0 ∧
        ∀ i : Fin 5,
          flatRhoThree hflat (directionCubic v hv i) = c i * r := by
  have hrc : (fun i ↦ r * c i) ∈
      flatCubicSyzygyClassSpace hflat u hu := hc r
  obtain ⟨f, hfKernel, hfRho⟩ := hrc
  let v : RankFiveVec := fun i ↦ (f i).1
  have hv : IsAdmissibleDirection v := by
    intro i
    exact (f i).2
  refine ⟨v, hv, ?_, ?_⟩
  · change indexedFormMulMap (admissiblePointCubics u hu) f = 0 at hfKernel
    have hval := congrArg Subtype.val hfKernel
    simpa [A, indexedFormMulMap, admissiblePointCubics, v, formMul] using hval
  · intro i
    have hi := congrFun hfRho i
    change flatRhoThree hflat (f i) = c i * r
    simpa [flatRhoThreeVector, mul_comm] using hi

/-! The residue span of an arbitrary exact submodule. -/

/-- Span over a residue field of coordinatewise reductions of members of a
global submodule. -/
def residueSpanOfSubmodule
    {R : Type*} [CommRing R]
    (S : Submodule R (Fin 5 → R))
    (m : MaximalSpectrum R) :
    Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal) :=
  Submodule.span (R ⧸ m.asIdeal)
    (Set.range fun c : S ↦ maximalResidueVector m (c : Fin 5 → R))

/-- Every member of the residue span has a global lift in the original
submodule. -/
theorem exists_mem_submodule_same_residue_of_mem_residueSpan
    {R : Type*} [CommRing R]
    (S : Submodule R (Fin 5 → R))
    (m : MaximalSpectrum R)
    (d : Fin 5 → R ⧸ m.asIdeal)
    (hd : d ∈ residueSpanOfSubmodule S m) :
    ∃ e : Fin 5 → R, e ∈ S ∧ maximalResidueVector m e = d := by
  induction hd using Submodule.span_induction with
  | mem d hdRange =>
      obtain ⟨c, rfl⟩ := hdRange
      exact ⟨c, c.2, rfl⟩
  | zero =>
      exact ⟨0, S.zero_mem, rfl⟩
  | add d e _hd _he hdLift heLift =>
      obtain ⟨dLift, hdS, hdResidue⟩ := hdLift
      obtain ⟨eLift, heS, heResidue⟩ := heLift
      refine ⟨dLift + eLift, S.add_mem hdS heS, ?_⟩
      funext i
      change Ideal.Quotient.mk m.asIdeal (dLift i + eLift i) = (d + e) i
      rw [map_add, Pi.add_apply]
      exact congrArg₂ (fun x y ↦ x + y)
        (by simpa [maximalResidueVector] using congrFun hdResidue i)
        (by simpa [maximalResidueVector] using congrFun heResidue i)
  | smul r d _hd hdLift =>
      obtain ⟨rLift, hrLift⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨dLift, hdS, hdResidue⟩ := hdLift
      refine ⟨rLift • dLift, S.smul_mem rLift hdS, ?_⟩
      funext i
      change Ideal.Quotient.mk m.asIdeal (rLift * dLift i) = (r • d) i
      rw [map_mul, hrLift, Pi.smul_apply, smul_eq_mul]
      exact congrArg (fun x ↦ r * x)
        (by simpa [maximalResidueVector] using congrFun hdResidue i)

/-- Local nonisotropy of the honest residue spans of the universal
degree-three syzygy submodule. -/
def HasNonisotropicUniversalFlatCubicSyzygyResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧
        coefficientSumSq d ≠ 0

/-- Honest local nonisotropy of the universal cubic-syzygy module is exactly
enough to construct all flat interpolation data.  Both exact polynomial
syzygies and closure under arbitrary flat-algebra multipliers are built into
the defining submodule. -/
def flatSyzygyInterpolationData_of_universalResidues
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hlocal : HasNonisotropicUniversalFlatCubicSyzygyResidues
      hu ell hflat) :
    FlatSyzygyInterpolationData B p u ell hflat := by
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
  let S := universalFlatCubicSyzygySubmodule hflat u hu
  let W := residueSpanOfSubmodule S
  have hraw : ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      d ∈ W m →
        ∃ e : Fin 5 → FlatOperatorAlgebra hflat,
          e ∈ S ∧ maximalResidueVector m e = d := by
    intro m d hd
    exact exists_mem_submodule_same_residue_of_mem_residueSpan S m d hd
  have hlift := selector_supported_lifts_of_raw_lifts S W hraw
  have hex :=
    @exists_mem_submodule_with_inverse_of_local_nonisotropic_relation_spaces
      (FlatOperatorAlgebra hflat) commRingR algebraR finiteR
      S W hlocal hlift
  let c := Classical.choose hex
  have hexInv := Classical.choose_spec hex
  let zInv := Classical.choose hexInv
  have hcz := Classical.choose_spec hexInv
  exact
    { c := c
      zInv := zInv
      zInv_mul_sum_sq := hcz.2
      interpolate := fun r ↦
        exists_cubicSyzygy_of_mem_universalFlatCubicSyzygySubmodule
          hu ell hflat c hcz.1 r }

end TernarySextic
