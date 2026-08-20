import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationNonrealField
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.Dimension.Free

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Dimension bounds for evaluations of honest linear syzygies.

This file separates a purely linear-algebraic part of the coprime flat
`(4,4)` residue calculation.  At a nonreal residue, evaluation of ternary
linear forms has a one-dimensional real kernel.  Linear independence of
the five cubics then makes evaluation injective on their honest global
linear-syzygy space.  Comparing real and residue-field dimensions shows
that a residue span of dimension below three can occur only in one sharp
exceptional case: the real syzygy space has dimension four, its residue
span has dimension two, and its evaluated real image is already stable
under the full residue field.

The remaining coprime calculation can therefore focus solely on excluding
that field-stable four-dimensional exceptional image. -/

section AbstractEvaluation

/-- Apply a real-linear evaluation of ternary linear forms coordinatewise. -/
def coordinatewiseFormOneEvaluation
    {K : Type*} [AddCommGroup K] [Module ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) :
    (Fin 5 → Form 1) →ₗ[ℝ] (Fin 5 → K) where
  toFun s i := rho (s i)
  map_add' := by
    intro s t
    funext i
    exact map_add rho (s i) (t i)
  map_smul' := by
    intro r s
    funext i
    exact map_smul rho r (s i)

@[simp] theorem coordinatewiseFormOneEvaluation_apply
    {K : Type*} [AddCommGroup K] [Module ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (s : Fin 5 → Form 1) (i : Fin 5) :
    coordinatewiseFormOneEvaluation rho s i = rho (s i) := rfl

/-- Evaluation restricted to the honest linear-syzygy kernel. -/
def linearSyzygyEvaluation
    {K : Type*} [AddCommGroup K] [Module ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3) :
    LinearMap.ker (indexedFormMulMap (b := 1) u) →ₗ[ℝ]
      (Fin 5 → K) :=
  (coordinatewiseFormOneEvaluation rho).domRestrict
    (LinearMap.ker (indexedFormMulMap (b := 1) u))

/-- The residue-field span of evaluations of honest real linear
syzygies. -/
def evaluatedLinearSyzygySpan
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3) :
    Submodule K (Fin 5 → K) :=
  Submodule.span K (Set.range (linearSyzygyEvaluation rho u))

/-- The real image before extending its coefficients to the residue
field. -/
def realEvaluatedLinearSyzygyRange
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3) :
    Submodule ℝ (Fin 5 → K) :=
  LinearMap.range (linearSyzygyEvaluation rho u)

/-- The real evaluated image lies in the restriction of scalars of its
residue-field span. -/
theorem realEvaluatedLinearSyzygyRange_le_span
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3) :
    realEvaluatedLinearSyzygyRange rho u ≤
      (evaluatedLinearSyzygySpan rho u).restrictScalars ℝ := by
  rintro _ ⟨s, rfl⟩
  exact Submodule.subset_span ⟨s, rfl⟩

/-- If the kernel of evaluation of linear forms is the line `ℝn`, then
evaluation is injective on the linear syzygies of five linearly independent
cubics.  Indeed, a syzygy which evaluates to zero is `n` times a constant
relation. -/
theorem linearSyzygyEvaluation_injective
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (u : Fin 5 → Form 3) (huLI : LinearIndependent ℝ u)
    (n : Form 1) (hn : n ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ n) :
    Function.Injective (linearSyzygyEvaluation rho u) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm
  · intro s hs
    have hsEval : coordinatewiseFormOneEvaluation rho
        (s : Fin 5 → Form 1) = 0 :=
      LinearMap.mem_ker.mp hs
    have hsSpan : ∀ i : Fin 5, (s : Fin 5 → Form 1) i ∈ ℝ ∙ n := by
      intro i
      rw [← hker, LinearMap.mem_ker]
      simpa only [coordinatewiseFormOneEvaluation_apply,
        Pi.zero_apply] using congrFun hsEval i
    choose c hc using fun i : Fin 5 ↦
      Submodule.mem_span_singleton.mp (hsSpan i)
    have hsSyzygy : indexedFormMulMap (b := 1) u
        (s : Fin 5 → Form 1) = 0 :=
      LinearMap.mem_ker.mp s.2
    have hsValue := congrArg Subtype.val hsSyzygy
    change (∑ i : Fin 5,
      (u i).1 * (((s : Fin 5 → Form 1) i).1)) = 0 at hsValue
    have hnValue : n.1 ≠ 0 := by
      intro hzero
      apply hn
      exact Subtype.ext hzero
    have hproduct :
        (∑ i : Fin 5, c i • (u i).1) * n.1 = 0 := by
      calc
        (∑ i : Fin 5, c i • (u i).1) * n.1 =
            ∑ i : Fin 5, (c i • (u i).1) * n.1 := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin 5,
            (u i).1 * (c i • n.1) := by
              apply Finset.sum_congr rfl
              intro i _hi
              simp [MvPolynomial.smul_eq_C_mul]
              ring
        _ = ∑ i : Fin 5,
            (u i).1 * (((s : Fin 5 → Form 1) i).1) := by
              apply Finset.sum_congr rfl
              intro i _hi
              have hi := congrArg
                (fun z : Form 1 ↦ (u i).1 * z.1) (hc i)
              simpa only [Submodule.coe_smul] using hi
        _ = 0 := hsValue
    have hsumValue : ∑ i : Fin 5, c i • (u i).1 = 0 :=
      (mul_eq_zero.mp hproduct).resolve_right hnValue
    have hsum : ∑ i : Fin 5, c i • u i = 0 := by
      apply Subtype.ext
      exact hsumValue
    have hcZero : ∀ i : Fin 5, c i = 0 := by
      rw [Fintype.linearIndependent_iff] at huLI
      exact huLI c hsum
    change s = 0
    apply Subtype.ext
    funext i
    change (s : Fin 5 → Form 1) i = 0
    rw [← hc i, hcZero i, zero_smul]
  · exact bot_le

/-- Comparison of real and residue-field dimensions of an evaluated
syzygy span in a quadratic real field extension. -/
theorem finrank_syzygyKernel_le_two_mul_finrank_evaluatedSpan
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3)
    (hinj : Function.Injective (linearSyzygyEvaluation rho u))
    (hK : Module.finrank ℝ K = 2) :
    Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 1) u)) ≤
      2 * Module.finrank K (evaluatedLinearSyzygySpan rho u) := by
  let W := evaluatedLinearSyzygySpan rho u
  have hrangeDim : Module.finrank ℝ
      (realEvaluatedLinearSyzygyRange rho u) =
        Module.finrank ℝ
          (LinearMap.ker (indexedFormMulMap (b := 1) u)) :=
    LinearMap.finrank_range_of_inj hinj
  have hmono : Module.finrank ℝ
      (realEvaluatedLinearSyzygyRange rho u) ≤
        Module.finrank ℝ (W.restrictScalars ℝ) :=
    Submodule.finrank_mono
      (realEvaluatedLinearSyzygyRange_le_span rho u)
  have hrestrict : Module.finrank ℝ (W.restrictScalars ℝ) =
      Module.finrank ℝ W := by
    rfl
  have htower := Module.finrank_mul_finrank ℝ K W
  rw [hK] at htower
  calc
    Module.finrank ℝ
        (LinearMap.ker (indexedFormMulMap (b := 1) u)) =
        Module.finrank ℝ
          (realEvaluatedLinearSyzygyRange rho u) := hrangeDim.symm
    _ ≤ Module.finrank ℝ (W.restrictScalars ℝ) := hmono
    _ = Module.finrank ℝ W := hrestrict
    _ = 2 * Module.finrank K W := htower.symm

/-- Four real honest syzygies already force a nonzero residue span. -/
theorem evaluatedLinearSyzygySpan_ne_bot_of_four_le
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3)
    (hinj : Function.Injective (linearSyzygyEvaluation rho u))
    (hK : Module.finrank ℝ K = 2)
    (hfour : 4 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u))) :
    evaluatedLinearSyzygySpan rho u ≠ ⊥ := by
  intro hbot
  have hdim := finrank_syzygyKernel_le_two_mul_finrank_evaluatedSpan
    rho u hinj hK
  rw [hbot, finrank_bot, mul_zero] at hdim
  omega

/-- Sharp nonreal dichotomy: either the honest evaluated span has the
required dimension three, or both dimension comparisons are equalities. -/
theorem evaluatedLinearSyzygySpan_rank_three_or_exceptional
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3)
    (hinj : Function.Injective (linearSyzygyEvaluation rho u))
    (hK : Module.finrank ℝ K = 2)
    (hfour : 4 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u))) :
    3 ≤ Module.finrank K (evaluatedLinearSyzygySpan rho u) ∨
      (Module.finrank ℝ
          (LinearMap.ker (indexedFormMulMap (b := 1) u)) = 4 ∧
        Module.finrank K (evaluatedLinearSyzygySpan rho u) = 2) := by
  have hdim := finrank_syzygyKernel_le_two_mul_finrank_evaluatedSpan
    rho u hinj hK
  by_cases hthree : 3 ≤
      Module.finrank K (evaluatedLinearSyzygySpan rho u)
  · exact Or.inl hthree
  · right
    have hspanLe : Module.finrank K
        (evaluatedLinearSyzygySpan rho u) ≤ 2 := by omega
    have hspanGe : 2 ≤ Module.finrank K
        (evaluatedLinearSyzygySpan rho u) := by omega
    have hspan : Module.finrank K
        (evaluatedLinearSyzygySpan rho u) = 2 := by omega
    constructor
    · rw [hspan] at hdim
      omega
    · exact hspan

/-- In the exceptional equality case, the real evaluated image is exactly
the underlying real space of its residue-field span. -/
theorem realEvaluatedLinearSyzygyRange_eq_restrictScalars_of_exceptional
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3)
    (hinj : Function.Injective (linearSyzygyEvaluation rho u))
    (hK : Module.finrank ℝ K = 2)
    (hkernel : Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) = 4)
    (hspan : Module.finrank K (evaluatedLinearSyzygySpan rho u) = 2) :
    realEvaluatedLinearSyzygyRange rho u =
      (evaluatedLinearSyzygySpan rho u).restrictScalars ℝ := by
  let W := evaluatedLinearSyzygySpan rho u
  apply Submodule.eq_of_le_of_finrank_eq
    (realEvaluatedLinearSyzygyRange_le_span rho u)
  have hrangeDim := LinearMap.finrank_range_of_inj hinj
  have hrestrict : Module.finrank ℝ (W.restrictScalars ℝ) =
      Module.finrank ℝ W := by
    rfl
  have htower := Module.finrank_mul_finrank ℝ K W
  rw [hK, hspan] at htower
  calc
    Module.finrank ℝ (realEvaluatedLinearSyzygyRange rho u) = 4 :=
      hrangeDim.trans hkernel
    _ = Module.finrank ℝ W := by omega
    _ = Module.finrank ℝ (W.restrictScalars ℝ) := hrestrict.symm

/-- Equivalently, in the exceptional case multiplication by every residue
scalar carries every evaluated honest syzygy to another evaluated honest
real syzygy.  This is the precise field-stability obstruction which the
remaining coprime cofactor calculation must rule out. -/
theorem exists_syzygy_evaluation_eq_smul_of_exceptional
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (u : Fin 5 → Form 3)
    (hinj : Function.Injective (linearSyzygyEvaluation rho u))
    (hK : Module.finrank ℝ K = 2)
    (hkernel : Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) = 4)
    (hspan : Module.finrank K (evaluatedLinearSyzygySpan rho u) = 2)
    (theta : K)
    (s : LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    ∃ t : LinearMap.ker (indexedFormMulMap (b := 1) u),
      linearSyzygyEvaluation rho u t =
        theta • linearSyzygyEvaluation rho u s := by
  have heq :=
    realEvaluatedLinearSyzygyRange_eq_restrictScalars_of_exceptional
      rho u hinj hK hkernel hspan
  have hsMem : linearSyzygyEvaluation rho u s ∈
      evaluatedLinearSyzygySpan rho u :=
    Submodule.subset_span ⟨s, rfl⟩
  have hthetaMem : theta • linearSyzygyEvaluation rho u s ∈
      evaluatedLinearSyzygySpan rho u :=
    (evaluatedLinearSyzygySpan rho u).smul_mem theta hsMem
  have hrealMem : theta • linearSyzygyEvaluation rho u s ∈
      realEvaluatedLinearSyzygyRange rho u := by
    rw [heq]
    exact hthetaMem
  exact hrealMem

end AbstractEvaluation

section CoprimeFourLowerBound

/-- Five cubics lying in the cubic part of a coprime quadratic complete
intersection have at least four honest linear syzygies. -/
theorem four_le_finrank_linearSyzygyKernel_of_coprimeQuadraticPair
    (q : Fin 2 → Form 2)
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (u : Fin 5 → Form 3)
    (huRange : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q)) :
    4 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) := by
  let a := quadraticPairCofactors q u huRange
  have huEq : ∀ i : Fin 5, quadraticPairProductMap q (a i) = u i :=
    quadraticPairProductMap_cofactors q u huRange
  have hrangeLe : LinearMap.range (indexedFormMulMap (b := 1) u) ≤
      LinearMap.range (quadraticPairQuadraticProductMap q) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨quadraticCofactorRowMap a s, ?_⟩
    exact (indexedFormMulMap_quadraticPair_eq_rows q a u huEq s).symm
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 1) u)) ≤ 11 := by
    calc
      Module.finrank ℝ
          (LinearMap.range (indexedFormMulMap (b := 1) u)) ≤
          Module.finrank ℝ
            (LinearMap.range (quadraticPairQuadraticProductMap q)) :=
        Submodule.finrank_mono hrangeLe
      _ = 11 :=
        finrank_range_quadraticPairQuadraticProductMap hqLI hnoCommon
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype]
    simp [finrank_form_one]
  have hnullity :=
    (indexedFormMulMap (b := 1) u).finrank_range_add_finrank_ker
  rw [hdomain] at hnullity
  omega

/-- Linear independence of admissible polynomial cubics passes to their
degree-tagged versions. -/
theorem admissiblePointCubics_linearIndependent
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u) :
    LinearIndependent ℝ (admissiblePointCubics u hu) := by
  rw [Fintype.linearIndependent_iff] at huLI ⊢
  intro c hc i
  apply huLI c _ i
  have hcValue := congrArg Subtype.val hc
  simpa [admissiblePointCubics] using hcValue

/-! The reusable factor-map formulation.  This is deliberately independent
of the `(4,4)` presentation and can also be used in the flat `(5,5)`
branch. -/

/-- Evaluate the honest global linear syzygies of an admissible five-tuple
in a real field extension. -/
def factorLinearSyzygyEvaluation
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    LinearMap.ker (factorLinearSyzygyMap u hu) →ₗ[ℝ]
      (Fin 5 → K) :=
  (coordinatewiseFormOneEvaluation rho).domRestrict
    (LinearMap.ker (factorLinearSyzygyMap u hu))

/-- For any linearly independent five-tuple of cubics, every onto
evaluation of ternary linear forms in a two-dimensional real field is
injective on the honest global linear-syzygy space. -/
theorem factorLinearSyzygyEvaluation_injective_of_nonreal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (hK : Module.finrank ℝ K = 2)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ u) :
    Function.Injective (factorLinearSyzygyEvaluation rho u hu) := by
  obtain ⟨n, hn, hker⟩ :=
    exists_kernel_generator_formOneEvaluation rho hrho hK
  change Function.Injective
    (linearSyzygyEvaluation rho (admissiblePointCubics u hu))
  exact linearSyzygyEvaluation_injective rho
    (admissiblePointCubics u hu)
    (admissiblePointCubics_linearIndependent hu huLI) n hn hker

end CoprimeFourLowerBound

end TernarySextic
