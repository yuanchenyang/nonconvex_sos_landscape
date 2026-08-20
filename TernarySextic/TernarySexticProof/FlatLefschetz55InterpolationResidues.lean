import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationEvaluatedBounds
import TernarySextic.TernarySexticProof.FlatLefschetz55InterpolationSyzygies

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Residue bounds for honest linear syzygies in the flat `(5,5)` case.

At a nonreal residue, evaluation is injective on the real space of honest
linear syzygies.  Its real dimension is at least five, so its span over the
quadratic residue field has dimension at least three.  At a real residue we
only need one nonzero evaluated syzygy.  Such a syzygy is supplied by the
three-dimensional family of multiples of the unique quadratic apolar
generator: two commuting products `q*a*ell = q*ell*a` give a Koszul
relation whose value at the residue is nonzero.
-/

/-- A common nonzero quadratic family inside the span of five independent
cubics supplies a linear syzygy which is nonzero under every onto
one-dimensional real evaluation. -/
theorem exists_linearSyzygy_evaluation_ne_zero_of_quadricMultiples
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (hK : Module.finrank ℝ K = 1)
    (ell : Form 1) (hell : rho ell = 1)
    (q : Form 2) (hq : q ≠ 0)
    (u : Fin 5 → Form 3)
    (hqSpan : ∀ a : Form 1, formMul q a ∈
      Submodule.span ℝ (Set.range u)) :
    ∃ s : LinearMap.ker (indexedFormMulMap (b := 1) u),
      linearSyzygyEvaluation rho u s ≠ 0 := by
  have hrange : LinearMap.range rho = ⊤ :=
    LinearMap.range_eq_top.mpr hrho
  have hnullity := rho.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hK, finrank_form_one] at hnullity
  have hkerDim : Module.finrank ℝ (LinearMap.ker rho) = 2 := by omega
  have hkerNe : LinearMap.ker rho ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkerDim
    omega
  obtain ⟨a, haKer, ha⟩ := (LinearMap.ker rho).ne_bot_iff.mp hkerNe
  have haEval : rho a = 0 := LinearMap.mem_ker.mp haKer
  obtain ⟨ca, hca⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hqSpan a)
  obtain ⟨cb, hcb⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hqSpan ell)
  have hcaNe : ca ≠ 0 := by
    intro hzero
    have hqaZero : formMul q a = 0 := by
      rw [← hca, hzero]
      simp
    have haZero : a = 0 := by
      apply formMulLeft_injective (b := 1) hq
      simpa using hqaZero
    exact ha haZero
  let s : Fin 5 → Form 1 := fun i ↦ ca i • ell - cb i • a
  have hs : indexedFormMulMap (b := 1) u s = 0 := by
    apply Subtype.ext
    have hcaVal := congrArg Subtype.val hca
    have hcbVal := congrArg Subtype.val hcb
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hcaVal hcbVal
    change (∑ i : Fin 5, (u i).1 * (s i).1) = 0
    calc
      (∑ i : Fin 5, (u i).1 * (s i).1) =
          (∑ i : Fin 5, (u i).1 * (ca i • ell).1) -
            ∑ i : Fin 5, (u i).1 * (cb i • a).1 := by
        simp only [s, Submodule.coe_sub, mul_sub,
          Finset.sum_sub_distrib]
      _ = (∑ i : Fin 5, ca i • (u i).1) * ell.1 -
            (∑ i : Fin 5, cb i • (u i).1) * a.1 := by
        apply congrArg₂ (fun x y ↦ x - y)
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _hi
          simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
          ring
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _hi
          simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
          ring
      _ = (formMul q a).1 * ell.1 -
          (formMul q ell).1 * a.1 := by rw [hcaVal, hcbVal]
      _ = 0 := by
        simp only [formMul]
        ring
  let sk : LinearMap.ker (indexedFormMulMap (b := 1) u) := ⟨s, hs⟩
  refine ⟨sk, ?_⟩
  have hvalue : linearSyzygyEvaluation rho u sk =
      fun i ↦ algebraMap ℝ K (ca i) := by
    funext i
    change rho (s i) = algebraMap ℝ K (ca i)
    rw [show s i = ca i • ell - cb i • a by rfl,
      map_sub, map_smul, map_smul, hell, haEval]
    simp [Algebra.smul_def]
  rw [hvalue]
  intro hzero
  apply hcaNe
  funext i
  apply (algebraMap ℝ K).injective
  simpa using congrFun hzero i

/-- The field argument over an arbitrary finite real algebra.  Keeping the
source algebra abstract gives its maximal quotient a single canonical
instance path. -/
theorem exists_nonisotropic_residue_of_five_linearSyzygies
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (rhoOne : Form 1 →ₗ[ℝ] R) (rhoTwo : Form 2 →ₗ[ℝ] R)
    (ell : Form 1) (hell : rhoOne ell = 1)
    (hmul : ∀ x y : Form 1,
      rhoTwo (formMul x y) = rhoOne x * rhoOne y)
    (hrhoTwo : Function.Surjective rhoTwo)
    (u : Fin 5 → Form 3) (huLI : LinearIndependent ℝ u)
    (hfive : 5 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)))
    (q : Form 2) (hq : q ≠ 0)
    (hqSpan : ∀ a : Form 1, formMul q a ∈
      Submodule.span ℝ (Set.range u))
    (m : MaximalSpectrum R) :
    ∃ d : Fin 5 → R ⧸ m.asIdeal,
      d ∈ residueSpanOfGenerators
        (fun s : LinearMap.ker (indexedFormMulMap (b := 1) u) ↦
          fun i ↦ rhoOne ((s : Fin 5 → Form 1) i)) m ∧
        coefficientSumSq d ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  let rho : Form 1 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoOne
  let rhoTwoResidue : Form 2 →ₗ[ℝ] R ⧸ m.asIdeal :=
    (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.comp rhoTwo
  have hrhoTwoResidue : Function.Surjective rhoTwoResidue := by
    intro z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hrhoTwo r
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk m.asIdeal (rhoTwo a) = z
    rw [ha, hr]
  have hrhoEll : rho ell = 1 := by
    change Ideal.Quotient.mk m.asIdeal (rhoOne ell) = 1
    rw [hell, map_one]
  have hrhoMul : ∀ x y : Form 1,
      rhoTwoResidue (formMul x y) = rho x * rho y := by
    intro x y
    change Ideal.Quotient.mk m.asIdeal (rhoTwo (formMul x y)) =
      Ideal.Quotient.mk m.asIdeal (rhoOne x) *
        Ideal.Quotient.mk m.asIdeal (rhoOne y)
    rw [hmul, map_mul]
  have hrho : Function.Surjective rho :=
    formOneEvaluation_surjective_of_quadraticProducts
      rho rhoTwoResidue ell hrhoEll hrhoMul hrhoTwoResidue
  let W := evaluatedLinearSyzygySpan rho u
  have hWnonzero : W ≠ ⊥ := by
    rcases finiteRealField_finrank_eq_one_or_two
        (K := R ⧸ m.asIdeal) with hK | hK
    · obtain ⟨s, hs⟩ :=
        exists_linearSyzygy_evaluation_ne_zero_of_quadricMultiples
          rho hrho hK ell hrhoEll q hq u hqSpan
      intro hbot
      have hsMem : linearSyzygyEvaluation rho u s ∈ W :=
        Submodule.subset_span ⟨s, rfl⟩
      rw [hbot] at hsMem
      exact hs (by simpa using hsMem)
    · obtain ⟨n, hn, hker⟩ :=
        exists_kernel_generator_formOneEvaluation rho hrho hK
      have hinj : Function.Injective (linearSyzygyEvaluation rho u) :=
        linearSyzygyEvaluation_injective rho u huLI n hn hker
      have hdim := finrank_syzygyKernel_le_two_mul_finrank_evaluatedSpan
        rho u hinj hK
      intro hbot
      change evaluatedLinearSyzygySpan rho u = ⊥ at hbot
      rw [hbot, finrank_bot, mul_zero] at hdim
      omega
  have hWlarge : Module.finrank ℝ (R ⧸ m.asIdeal) ≠ 1 →
      3 ≤ Module.finrank (R ⧸ m.asIdeal) W := by
    intro hnotOne
    have hK := finiteRealField_finrank_eq_two_of_ne_one hnotOne
    obtain ⟨n, hn, hker⟩ :=
      exists_kernel_generator_formOneEvaluation rho hrho hK
    have hinj : Function.Injective (linearSyzygyEvaluation rho u) :=
      linearSyzygyEvaluation_injective rho u huLI n hn hker
    have hdim := finrank_syzygyKernel_le_two_mul_finrank_evaluatedSpan
      rho u hinj hK
    change Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 1) u)) ≤
      2 * Module.finrank (R ⧸ m.asIdeal) W at hdim
    omega
  obtain ⟨d, hdW, hdSq⟩ :=
    exists_mem_sum_sq_ne_zero_of_sharp_residue_bounds
      W hWnonzero hWlarge
  refine ⟨d, ?_, hdSq⟩
  exact hdW

/-- Unfolding the two coordinatewise maps identifies the flat generator
span with the abstract generator span used above. -/
theorem flatLinearSyzygyGeneratorResidueSpan_eq_explicit
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    flatLinearSyzygyGeneratorResidueSpan hflat u hu m =
      residueSpanOfGenerators
        (fun s : LinearMap.ker
            (indexedFormMulMap (b := 1) (admissiblePointCubics u hu)) ↦
          fun i ↦ flatRhoOne hflat ((s : Fin 5 → Form 1) i)) m := by
  rfl

/-- Honest linear syzygies have the sharp local residue bounds in the flat
rank-five branch. -/
theorem hasNonisotropicFlatLinearSyzygyResidues_of_flat55
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 5)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 5)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasNonisotropicFlatLinearSyzygyResidues hu ell hflat := by
  apply hasNonisotropicFlatLinearSyzygyResidues_of_generators
  intro m
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  let q := degreeTwoApolarQuadric55 (residualFunctional B p u) h2
  have hqSpan : ∀ a : Form 1, formMul q a ∈
      Submodule.span ℝ
        (Set.range (admissiblePointCubics u hu)) := by
    intro a
    rw [span_admissiblePointCubics_eq_leftApolarKernel_of_hilbert_five
      hu hfocp hli h3]
    exact formMul_mem_leftApolarKernel q a
      (degreeTwoApolarQuadric55_mem (residualFunctional B p u) h2)
  have hlocal :=
    @exists_nonisotropic_residue_of_five_linearSyzygies
      (FlatOperatorAlgebra hflat) commRingR algebraR
      (instModuleFiniteFlatOperatorAlgebra hflat)
      (flatRhoOne hflat) (flatRhoTwo hflat) ell
      (flatRhoOne_ell hflat) (flatRhoTwo_formMul hflat)
      (flatRhoTwo_surjective hflat)
      (admissiblePointCubics u hu)
      (admissiblePointCubics_linearIndependent hu hli)
      (five_le_finrank_factorLinearSyzygyKernel_of_hilbert_five hu hfocp h2)
      q (degreeTwoApolarQuadric55_ne_zero
        (residualFunctional B p u) h2) hqSpan m
  rw [flatLinearSyzygyGeneratorResidueSpan_eq_explicit
    hflat u hu m]
  exact hlocal

/-- The flat `(5,5)` Hilbert branch supplies the complete interpolation
package required by the rankwise assembly. -/
def flatSyzygyInterpolationData_of_flat55
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 5)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 5)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    FlatSyzygyInterpolationData B p u ell hflat :=
  flatSyzygyInterpolationData_of_linearSyzygyResidues hu ell hflat
    (hasNonisotropicFlatLinearSyzygyResidues_of_flat55
      hu hfocp hli h2 h3 ell hflat)

end TernarySextic
