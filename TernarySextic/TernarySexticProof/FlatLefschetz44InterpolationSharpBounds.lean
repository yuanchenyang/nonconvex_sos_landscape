import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationNonrealResidues
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationRealChart
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationCoprimeResidues

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Assembly of the sharp local residue bounds for the coprime `(4,4)`
branch. -/

/-- Abstract finite-algebra version of the coprime quadratic-pair residue
calculation.  Reduction at a maximal ideal gives compatible degree-one and
degree-two evaluations.  The chart calculation proves that the honest
row--Koszul span is nonzero at every residue and has dimension at least
three at every nonreal residue. -/
theorem hasSharpResidueBounds_of_coprimeQuadraticPair
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (rhoOne : Form 1 →ₗ[ℝ] R) (rhoTwo : Form 2 →ₗ[ℝ] R)
    (ell : Form 1) (hell : rhoOne ell = 1)
    (hmul : ∀ f g : Form 1,
      rhoTwo (formMul f g) = rhoOne f * rhoOne g)
    (hrhoTwo : Function.Surjective rhoTwo)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqZero : ∀ j : Fin 2, rhoTwo (q j) = 0)
    (u : Fin 5 → Form 3)
    (huLI : LinearIndependent ℝ u)
    (huRange : ∀ i, u i ∈
      LinearMap.range (quadraticPairProductMap q)) :
    HasSharpNonisotropicResidueBounds
      (fun m ↦ residueSpanOfGenerators
        (fun s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap
              (quadraticPairCofactors q u huRange)) ↦
          fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m) := by
  intro m
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  let rho₁ : Form 1 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoOne
  let rho₂ : Form 2 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoTwo
  have hrho₂ : Function.Surjective rho₂ := by
    intro z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, hf⟩ := hrhoTwo r
    refine ⟨f, ?_⟩
    change Ideal.Quotient.mk m.asIdeal (rhoTwo f) = z
    rw [hf, hr]
  have hrhoEll : rho₁ ell = 1 := by
    change Ideal.Quotient.mk m.asIdeal (rhoOne ell) = 1
    rw [hell, map_one]
  have hrhoMul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g := by
    intro f g
    change Ideal.Quotient.mk m.asIdeal (rhoTwo (formMul f g)) =
      Ideal.Quotient.mk m.asIdeal (rhoOne f) *
        Ideal.Quotient.mk m.asIdeal (rhoOne g)
    rw [hmul, map_mul]
  have hrho₁ : Function.Surjective rho₁ :=
    formOneEvaluation_surjective_of_quadraticProducts
      rho₁ rho₂ ell hrhoEll hrhoMul hrho₂
  let W : Submodule (R ⧸ m.asIdeal) (Fin 5 → R ⧸ m.asIdeal) :=
    Submodule.span (R ⧸ m.asIdeal) (Set.range fun s :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap
            (quadraticPairCofactors q u huRange)) ↦
      coordinatewiseFormOneEvaluation rho₁
        (s : Fin 5 → Form 1))
  have hresidueSpan : residueSpanOfGenerators
      (fun s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap
            (quadraticPairCofactors q u huRange)) ↦
        fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m = W := by
    rfl
  change residueSpanOfGenerators
      (fun s : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap
            (quadraticPairCofactors q u huRange)) ↦
        fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m ≠ ⊥ ∧ _
  rw [hresidueSpan]
  constructor
  · exact coprimeRowSyzygySpan_ne_bot
      rho₁ hrho₁ q u huLI huRange
  · intro hnotOne
    have hK := finiteRealField_finrank_eq_two_of_ne_one hnotOne
    have hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂ := by
      intro j
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk m.asIdeal (rhoTwo (q j)) = 0
      rw [hqZero j]
      rfl
    exact three_le_finrank_coprimeRowSyzygySpan_of_nonreal
      rho₁ rho₂ hrhoMul hrho₁ hrho₂ hK q hnoCommon hqKer
        u huLI huRange

/-- Specialization of the abstract sharp bounds to the canonical flat
apolar quotient maps. -/
theorem hasSharpCoprime44RowSyzygyResidueBounds_of_apolarQuadraticPair
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqApolar : ∀ j : Fin 2,
      q j ∈ leftApolarKernel (residualFunctional B p u) 2 4)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q)) :
    HasSharpCoprime44RowSyzygyResidueBounds
      hflat u hu q hqRange := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI finiteR : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  change @HasSharpNonisotropicResidueBounds
    (FlatOperatorAlgebra hflat) commRingR algebraR
    (coprime44RowSyzygyResidueSpan hflat u hu q hqRange)
  have hqZero : ∀ j : Fin 2, flatRhoTwo hflat (q j) = 0 := by
    intro j
    exact (flatRhoTwo_eq_zero_iff hflat (q j)).2 (hqApolar j)
  have hbounds :=
    @hasSharpResidueBounds_of_coprimeQuadraticPair
      (FlatOperatorAlgebra hflat) commRingR algebraR finiteR
      (flatRhoOne hflat) (flatRhoTwo hflat) ell
      (flatRhoOne_ell hflat) (flatRhoTwo_formMul hflat)
      (flatRhoTwo_surjective hflat) q hnoCommon hqZero
      (admissiblePointCubics u hu)
      (admissiblePointCubics_linearIndependent hu huLI) hqRange
  simpa only [coprime44RowSyzygyResidueSpan,
    flatRhoOneVector] using hbounds

/-- A coprime degree-two apolar pair whose cubic range contains the five
independent factors supplies the complete exact interpolation package. -/
def flatSyzygyInterpolationData_of_coprime44ApolarQuadraticPair
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (q : Fin 2 → Form 2)
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqApolar : ∀ j : Fin 2,
      q j ∈ leftApolarKernel (residualFunctional B p u) 2 4)
    (hqRange : ∀ i, admissiblePointCubics u hu i ∈
      LinearMap.range (quadraticPairProductMap q)) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_coprime44RowBounds
    hu ell hflat q hqLI hnoCommon hqRange
      (hasSharpCoprime44RowSyzygyResidueBounds_of_apolarQuadraticPair
        hu huLI ell hflat q hnoCommon hqApolar hqRange)

end TernarySextic
