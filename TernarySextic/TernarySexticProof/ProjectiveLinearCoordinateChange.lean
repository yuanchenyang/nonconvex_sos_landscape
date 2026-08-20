import TernarySextic.TernarySexticProof.ProjectiveLinearCoordinates
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Projective change of tagged linear coordinates

The symmetric algebra of `Form 1` is the polynomial ring in any chosen
linear basis.  Comparing the coordinate isomorphisms belonging to two bases
therefore gives an honest polynomial-algebra automorphism.  This avoids any
matrix inversion or affine-chart division in later rank-one arguments. -/

/-- Homogenization in tagged degree one, as a linear map. -/
def homogenizeFormLinearOne : Form 1 →ₗ[ℝ] HomPoly where
  toFun := homogenizeForm
  map_add' := homogenizeForm_add
  map_smul' := by
    intro r f
    rw [homogenizeForm_smul, MvPolynomial.smul_eq_C_mul]
    simp only [RingHom.id_apply]

/-- In standard coordinates, the symmetric-algebra generator attached to a
tagged linear form is exactly its honest homogenization. -/
theorem standardSymmetricCoordinates_ι (f : Form 1) :
    SymmetricAlgebra.equivMvPolynomial taggedStandardLinearBasis
        (SymmetricAlgebra.ι ℝ (Form 1) f) =
      homogenizeForm f := by
  let L : Form 1 →ₗ[ℝ] HomPoly :=
    (SymmetricAlgebra.equivMvPolynomial taggedStandardLinearBasis).toLinearMap.comp
      (SymmetricAlgebra.ι ℝ (Form 1))
  have hL : L = homogenizeFormLinearOne := by
    apply taggedStandardLinearBasis.ext
    intro i
    change SymmetricAlgebra.equivMvPolynomial taggedStandardLinearBasis
        (SymmetricAlgebra.ι ℝ (Form 1) (taggedStandardLinearBasis i)) =
      homogenizeForm (taggedStandardLinearBasis i)
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply,
      taggedStandardLinearBasis_apply,
      homogenizeForm_taggedStandardLinearFamily]
  exact DFunLike.congr_fun hL f

/-- Polynomial coordinate change from a source linear basis to a target
linear basis of the same tagged projective space. -/
def projectiveLinearBasisChange
    (source target : Module.Basis (Fin 3) ℝ (Form 1)) :
    HomPoly ≃ₐ[ℝ] HomPoly :=
  (SymmetricAlgebra.equivMvPolynomial source).symm.trans
    (SymmetricAlgebra.equivMvPolynomial target)

@[simp] theorem projectiveLinearBasisChange_X
    (source target : Module.Basis (Fin 3) ℝ (Form 1))
    (i : Fin 3) :
    projectiveLinearBasisChange source target (MvPolynomial.X i) =
      SymmetricAlgebra.equivMvPolynomial target
        (SymmetricAlgebra.ι ℝ (Form 1) (source i)) := by
  simp [projectiveLinearBasisChange]

/-- Coordinates of every linear generator remain honestly homogeneous of
degree one in every target basis. -/
theorem symmetricCoordinates_ι_isHomogeneous
    (target : Module.Basis (Fin 3) ℝ (Form 1)) (f : Form 1) :
    (SymmetricAlgebra.equivMvPolynomial target
      (SymmetricAlgebra.ι ℝ (Form 1) f)).IsHomogeneous 1 := by
  have heq :
      SymmetricAlgebra.equivMvPolynomial target
          (SymmetricAlgebra.ι ℝ (Form 1) f) =
        ∑ i : Fin 3, (target.repr f i) • MvPolynomial.X i := by
    calc
      SymmetricAlgebra.equivMvPolynomial target
          (SymmetricAlgebra.ι ℝ (Form 1) f) =
          SymmetricAlgebra.equivMvPolynomial target
            (SymmetricAlgebra.ι ℝ (Form 1)
              (∑ i : Fin 3, (target.repr f i) • target i)) := by
        rw [target.sum_repr]
      _ = ∑ i : Fin 3,
          (target.repr f i) • MvPolynomial.X i := by
        simp only [map_sum, map_smul,
          SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rw [heq]
  apply MvPolynomial.IsHomogeneous.sum
  intro i _hi
  simpa [MvPolynomial.smul_eq_C_mul] using
    (MvPolynomial.isHomogeneous_X ℝ i).C_mul (target.repr f i)

/-- A basis change preserves every homogeneous degree. -/
theorem projectiveLinearBasisChange_isHomogeneous
    (source target : Module.Basis (Fin 3) ℝ (Form 1))
    {p : HomPoly} {d : ℕ} (hp : p.IsHomogeneous d) :
    (projectiveLinearBasisChange source target p).IsHomogeneous d := by
  have hhom : (projectiveLinearBasisChange source target).toAlgHom =
      MvPolynomial.aeval
        (fun i ↦ projectiveLinearBasisChange source target
          (MvPolynomial.X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have happ : projectiveLinearBasisChange source target p =
      MvPolynomial.aeval
        (fun i ↦ projectiveLinearBasisChange source target
          (MvPolynomial.X i)) p :=
    DFunLike.congr_fun hhom p
  rw [happ]
  have hgen : ∀ i : Fin 3,
      ((fun j ↦ projectiveLinearBasisChange source target
        (MvPolynomial.X j)) i).IsHomogeneous 1 := by
    intro i
    change (projectiveLinearBasisChange source target
      (MvPolynomial.X i)).IsHomogeneous 1
    rw [projectiveLinearBasisChange_X]
    exact symmetricCoordinates_ι_isHomogeneous target (source i)
  simpa using hp.aeval
    (fun i ↦ projectiveLinearBasisChange source target
      (MvPolynomial.X i)) hgen

/-- In the standard target basis, changing coordinates sends the variables
to the honest homogenizations of the source basis vectors. -/
@[simp] theorem projectiveLinearBasisChange_toStandard_X
    (source : Module.Basis (Fin 3) ℝ (Form 1)) (i : Fin 3) :
    projectiveLinearBasisChange source taggedStandardLinearBasis
        (MvPolynomial.X i) = homogenizeForm (source i) := by
  rw [projectiveLinearBasisChange_X]
  exact standardSymmetricCoordinates_ι (source i)

end TernarySextic
