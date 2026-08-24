import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalScalarObstruction
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneMixedComponents

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Socle-coordinate collapse of the binary `(3,3)` obstruction

The three-coordinate obstruction uses multiplication by the three fixed
flat-basis elements.  On the socle of a real maximal component those three
multipliers have one real direction; on a nonreal component they have two.
This converts the scalar canonical-CI obstruction bound into the required
simultaneous bounds two and four.
-/

private theorem binaryFlat33_socleScalar_exact
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (tau : FlatOperatorAlgebra hflat)
    (htau : tau ∈ m.asIdeal.annihilator) :
    ∀ z : binaryFlat33LocalCofactorRelationSpace hflat a c m,
      (fun i ↦ tau * z.1 i) ∈
        LinearMap.ker (flat33CofactorRelationMap a c) := by
  intro z
  have hz := (mem_binaryFlat33LocalCofactorRelationSpace_iff
    hflat a c m z.1).mp z.2
  have hker := smul_mem_ker_of_map_values_mem_ideal_annihilator
    (flat33CofactorRelationMap a c) m.asIdeal tau htau z.1 hz
  simpa only [Pi.smul_apply, Algebra.smul_def] using hker

/-- At a real maximal component, the three fixed flat-basis obstruction
coordinates factor through the single scalar socle obstruction. -/
theorem finrank_range_binaryFlat33SocleLocalObstructionMap_le_two_of_real
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (pivot : Equiv.Perm (Fin 5)) (hc : c (pivot 4) ≠ 0) :
    Module.finrank ℝ
      (LinearMap.range (binaryFlat33SocleLocalObstructionMap
        hu ell hflat h2 a c m sigma)) ≤ 2 := by
  let Q := EssentialFlat33SelectedFactorKernelQuotient hu ell hflat
  let J : Submodule ℝ (Form 6) := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let Local := binaryFlat33LocalCofactorRelationSpace hflat a c m
  let scalar := binaryFlat33ScalarLocalObstructionMap
    hu ell hflat a c m sigma
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hrealDim : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  choose alpha halpha using fun j : Fin 3 ↦
    @exists_real_smul_eq_mul_socle_of_residue_finrank_one
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (instModuleFiniteFlatOperatorAlgebra hflat)
      m sigma hsigmaSocle hrealDim
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
  let lift : Local →ₗ[ℝ] LinearMap.range scalar :=
    { toFun := fun z ↦ ⟨scalar z, ⟨z, rfl⟩⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let descend : LinearMap.range scalar →ₗ[ℝ] (Fin 3 → Q) :=
    { toFun := fun q j ↦ alpha j • q.1
      map_add' := by
        intro x y
        funext j
        change alpha j • (x.1 + y.1) = alpha j • x.1 + alpha j • y.1
        exact smul_add _ _ _
      map_smul' := by
        intro r x
        funext j
        change alpha j • (r • x.1) = r • (alpha j • x.1)
        rw [smul_smul, smul_smul, mul_comm] }
  have hmap : binaryFlat33SocleLocalObstructionMap
      hu ell hflat h2 a c m sigma = descend.comp lift := by
    ext z j
    have hvec : (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (sigma * z.1 i)) =
        alpha j • (fun i ↦ sigma * z.1 i) := by
      funext i
      change flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (sigma * z.1 i) =
        algebraMap ℝ (FlatOperatorAlgebra hflat) (alpha j) *
          (sigma * z.1 i)
      calc
        _ = (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * sigma) *
            z.1 i := (mul_assoc _ _ _).symm
        _ = (alpha j • sigma) * z.1 i := by rw [halpha j]
        _ = _ := by
          rw [Algebra.smul_def]
          exact mul_assoc _ _ _
    have hvec' : (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (flatLeftMulVectorReal sigma)
            ((binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype z) i) =
        alpha j • (fun i ↦ sigma *
          (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype z i) := by
      simpa only [flatLeftMulVectorReal] using hvec
    dsimp only [binaryFlat33SocleLocalObstructionMap,
      essentialFlat33FinBasisFactorProductObstructionMap,
      binaryFlat33ScalarLocalObstructionMap,
      binaryFlat33ScalarFactorProductObstructionMap, scalar,
      descend, lift, LinearMap.comp_apply]
    change J.mkQ
        (indexedFormMulMap (admissiblePointCubics u hu)
          (flatRhoThreeVectorSection hflat _)) =
      alpha j • J.mkQ
        (indexedFormMulMap (admissiblePointCubics u hu)
          (flatRhoThreeVectorSection hflat _))
    rw [hvec', map_smul, map_smul, map_smul]
  rw [hmap]
  have hmono := Submodule.finrank_mono
    (LinearMap.range_comp_le_range lift descend)
  have hrange := LinearMap.finrank_range_le descend
  have hscalar := finrank_range_binaryFlat33ScalarLocalObstructionMap_le_two
    hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m sigma
    (binaryFlat33_socleScalar_exact hflat a c m sigma hsigmaSocle)
    pivot hc
  have hscalar' : Module.finrank ℝ (LinearMap.range scalar) ≤ 2 := by
    simpa only [scalar] using hscalar
  exact hmono.trans (hrange.trans hscalar')

/-- With two real coordinates on a maximal residue, the three fixed
flat-basis obstruction coordinates factor through two scalar socle
obstructions, and hence have rank at most four. -/
theorem finrank_range_binaryFlat33SocleLocalObstructionMap_le_four_of_coordinates
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma eta : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hcoords : @HasTwoCoordinateRealResidue
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat) m eta)
    (pivot : Equiv.Perm (Fin 5)) (hc : c (pivot 4) ≠ 0) :
    Module.finrank ℝ
      (LinearMap.range (binaryFlat33SocleLocalObstructionMap
        hu ell hflat h2 a c m sigma)) ≤ 4 := by
  let Q := EssentialFlat33SelectedFactorKernelQuotient hu ell hflat
  let J : Submodule ℝ (Form 6) := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  let Local := binaryFlat33LocalCofactorRelationSpace hflat a c m
  let scalar₀ := binaryFlat33ScalarLocalObstructionMap
    hu ell hflat a c m sigma
  let scalar₁ := binaryFlat33ScalarLocalObstructionMap
    hu ell hflat a c m (eta * sigma)
  choose alpha beta hab using fun j : Fin 3 ↦
    @exists_two_real_smul_eq_mul_socle_of_residue_coordinates
      (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      m sigma eta hsigmaSocle hcoords
      (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j)
  let lift : Local →ₗ[ℝ]
      (LinearMap.range scalar₀ × LinearMap.range scalar₁) :=
    { toFun := fun z ↦
        (⟨scalar₀ z, ⟨z, rfl⟩⟩, ⟨scalar₁ z, ⟨z, rfl⟩⟩)
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  let descend : (LinearMap.range scalar₀ × LinearMap.range scalar₁) →ₗ[ℝ]
      (Fin 3 → Q) :=
    { toFun := fun q j ↦ alpha j • q.1.1 + beta j • q.2.1
      map_add' := by
        intro x y
        funext j
        change alpha j • (x.1.1 + y.1.1) + beta j • (x.2.1 + y.2.1) =
          (alpha j • x.1.1 + beta j • x.2.1) +
            (alpha j • y.1.1 + beta j • y.2.1)
        rw [smul_add, smul_add]
        abel
      map_smul' := by
        intro r x
        funext j
        change alpha j • (r • x.1.1) + beta j • (r • x.2.1) =
          r • (alpha j • x.1.1 + beta j • x.2.1)
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_comm r, mul_comm r] }
  have hmap : binaryFlat33SocleLocalObstructionMap
      hu ell hflat h2 a c m sigma = descend.comp lift := by
    ext z j
    have hvec : (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (sigma * z.1 i)) =
        alpha j • (fun i ↦ sigma * z.1 i) +
          beta j • (fun i ↦ (eta * sigma) * z.1 i) := by
      funext i
      change flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (sigma * z.1 i) =
        algebraMap ℝ (FlatOperatorAlgebra hflat) (alpha j) *
            (sigma * z.1 i) +
          algebraMap ℝ (FlatOperatorAlgebra hflat) (beta j) *
            ((eta * sigma) * z.1 i)
      calc
        _ = (flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j * sigma) *
            z.1 i := (mul_assoc _ _ _).symm
        _ = (alpha j • sigma + beta j • (eta * sigma)) * z.1 i := by
          rw [hab j]
        _ = _ := by
          rw [add_mul, Algebra.smul_def, Algebra.smul_def]
          apply congrArg₂ (fun x y ↦ x + y)
          · exact mul_assoc _ _ _
          · exact mul_assoc _ _ _
    have hvec' : (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          (flatLeftMulVectorReal sigma)
            ((binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype z) i) =
        alpha j • (fun i ↦ sigma *
          (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype z i) +
          beta j • (fun i ↦ (eta * sigma) *
            (binaryFlat33LocalCofactorRelationSpace hflat a c m).subtype z i) := by
      simpa only [flatLeftMulVectorReal] using hvec
    dsimp only [binaryFlat33SocleLocalObstructionMap,
      essentialFlat33FinBasisFactorProductObstructionMap,
      binaryFlat33ScalarLocalObstructionMap,
      binaryFlat33ScalarFactorProductObstructionMap, scalar₀, scalar₁,
      descend, lift, LinearMap.comp_apply]
    let obstructionLift :
        (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[ℝ] (Form 6 ⧸ J) :=
      (Submodule.mkQ J).comp
        ((indexedFormMulMap (admissiblePointCubics u hu)).comp
          (flatRhoThreeVectorSection hflat))
    change obstructionLift _ =
      alpha j • obstructionLift _ + beta j • obstructionLift _
    rw [hvec', map_add, map_smul, map_smul]
  have hetaSigmaSocle : eta * sigma ∈ m.asIdeal.annihilator := by
    simpa only [smul_eq_mul] using
      m.asIdeal.annihilator.smul_mem eta hsigmaSocle
  have hscalar₀ := finrank_range_binaryFlat33ScalarLocalObstructionMap_le_two
    hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m sigma
    (binaryFlat33_socleScalar_exact hflat a c m sigma hsigmaSocle)
    pivot hc
  have hscalar₁ := finrank_range_binaryFlat33ScalarLocalObstructionMap_le_two
    hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m (eta * sigma)
    (binaryFlat33_socleScalar_exact hflat a c m (eta * sigma)
      hetaSigmaSocle)
    pivot hc
  have hscalar₀' : Module.finrank ℝ (LinearMap.range scalar₀) ≤ 2 := by
    simpa only [scalar₀] using hscalar₀
  have hscalar₁' : Module.finrank ℝ (LinearMap.range scalar₁) ≤ 2 := by
    simpa only [scalar₁] using hscalar₁
  rw [hmap]
  have hmono := Submodule.finrank_mono
    (LinearMap.range_comp_le_range lift descend)
  have hrange := LinearMap.finrank_range_le descend
  calc
    Module.finrank ℝ (LinearMap.range (descend.comp lift)) ≤
        Module.finrank ℝ (LinearMap.range descend) := hmono
    _ ≤ Module.finrank ℝ
        (LinearMap.range scalar₀ × LinearMap.range scalar₁) := hrange
    _ = Module.finrank ℝ (LinearMap.range scalar₀) +
        Module.finrank ℝ (LinearMap.range scalar₁) := Module.finrank_prod
    _ ≤ 4 := by omega

/-- The nonreal-residue form of the two-coordinate collapse. -/
theorem finrank_range_binaryFlat33SocleLocalObstructionMap_le_four_of_nonreal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3) (he : e ≠ 0) (hg : g ≠ 0)
    (hK1 : LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m)
    (pivot : Equiv.Perm (Fin 5)) (hc : c (pivot 4) ≠ 0) :
    Module.finrank ℝ
      (LinearMap.range (binaryFlat33SocleLocalObstructionMap
        hu ell hflat h2 a c m sigma)) ≤ 4 := by
  obtain ⟨eta, hcoords⟩ :=
    exists_twoCoordinateRealResidue_of_nonreal m hnonreal
  exact finrank_range_binaryFlat33SocleLocalObstructionMap_le_four_of_coordinates
    hu hli ell hflat h2 e g he hg hK1 hK a c hdecomp m sigma eta
      hsigmaSocle hcoords pivot hc

end TernarySextic
