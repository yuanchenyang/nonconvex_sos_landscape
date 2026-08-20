import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationCoprimeResidues
import TernarySextic.TernarySexticProof.SymmetricProducts
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Field-theoretic input for the nonreal fibers in the coprime flat
`(4,4)` interpolation problem.

Every finite field extension of `ℝ` is either `ℝ` or `ℂ`.  We record the
dimension consequence in a form which does not choose an isomorphism with
`ℂ`, and isolate the elementary descent step used at an exceptional fiber:
a genuinely nonreal scalar cannot turn one real scalar into another unless
both real scalars vanish.

The second part isolates the abstract surjectivity criterion for a
degree-one evaluation map.  It only uses that degree-two forms are spanned
by products of linear forms and that the compatible degree-two evaluation
is onto.  A later specialization applies it to the maximal residues of the
flat operator algebra without exposing quotient-instance choices here. -/

section FiniteRealFields

/-- A finite field extension of `ℝ` has real dimension one or two. -/
theorem finiteRealField_finrank_eq_one_or_two
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K] :
    Module.finrank ℝ K = 1 ∨ Module.finrank ℝ K = 2 := by
  letI : Algebra.IsAlgebraic ℝ K :=
    Algebra.IsAlgebraic.of_finite ℝ K
  rcases Real.nonempty_algEquiv_or K with hreal | hcomplex
  · left
    obtain ⟨e⟩ := hreal
    calc
      Module.finrank ℝ K = Module.finrank ℝ ℝ :=
        LinearEquiv.finrank_eq e.toLinearEquiv
      _ = 1 := by simp
  · right
    obtain ⟨e⟩ := hcomplex
    calc
      Module.finrank ℝ K = Module.finrank ℝ ℂ :=
        LinearEquiv.finrank_eq e.toLinearEquiv
      _ = 2 := Complex.finrank_real_complex

/-- The nonreal alternative in a finite real field extension has dimension
exactly two. -/
theorem finiteRealField_finrank_eq_two_of_ne_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K ≠ 1) :
    Module.finrank ℝ K = 2 :=
  (finiteRealField_finrank_eq_one_or_two (K := K)).resolve_left hK

/-- A two-dimensional real field extension contains a genuinely nonreal
element. -/
theorem exists_not_mem_range_algebraMap_of_finrank_eq_two
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 2) :
    ∃ theta : K, theta ∉ Set.range (algebraMap ℝ K) := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (algebraMap ℝ K) := hall
  have hbij : Function.Bijective (Algebra.linearMap ℝ K) :=
    ⟨(algebraMap ℝ K).injective, hsurj⟩
  let e : ℝ ≃ₗ[ℝ] K :=
    LinearEquiv.ofBijective (Algebra.linearMap ℝ K) hbij
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ K :=
    LinearEquiv.finrank_eq e
  simp [hK] at hdim

/-- A genuinely nonreal scalar cannot carry a nonzero real scalar to a
real scalar.  This is the descent calculation which kills both transverse
quadratic coefficients in the exceptional coprime `(4,4)` fiber. -/
theorem real_mul_nonreal_eq_real_forces_zero
    {K : Type*} [Field K] [Algebra ℝ K]
    {theta : K} (htheta : theta ∉ Set.range (algebraMap ℝ K))
    {r s : ℝ}
    (h : algebraMap ℝ K r * theta = algebraMap ℝ K s) :
    r = 0 ∧ s = 0 := by
  have hr : r = 0 := by
    by_contra hr
    apply htheta
    have hmapr : algebraMap ℝ K r ≠ 0 := by
      intro hzero
      apply hr
      exact (algebraMap ℝ K).injective (by simpa using hzero)
    refine ⟨s / r, ?_⟩
    apply mul_left_cancel₀ hmapr
    calc
      algebraMap ℝ K r * algebraMap ℝ K (s / r) =
          algebraMap ℝ K (r * (s / r)) := by rw [map_mul]
      _ = algebraMap ℝ K s := by
        congr 1
        field_simp
      _ = algebraMap ℝ K r * theta := h.symm
  subst r
  simp only [map_zero, zero_mul] at h
  exact ⟨rfl, (algebraMap ℝ K).injective (by simpa using h.symm)⟩

end FiniteRealFields

section LinearAndQuadraticEvaluation

/-- If linear forms evaluate in a finite real field and their products
span an onto quadratic evaluation map, then the linear evaluation itself
is onto. -/
theorem formOneEvaluation_surjective_of_quadraticProducts
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (e : Form 1) (he : rho₁ e = 1)
    (hmul : ∀ x y : Form 1,
      rho₂ (formMul x y) = rho₁ x * rho₁ y)
    (hrho₂ : Function.Surjective rho₂) :
    Function.Surjective rho₁ := by
  rcases finiteRealField_finrank_eq_one_or_two (K := K) with hK | hK
  · intro z
    obtain ⟨r, hr⟩ := algebraMap_surjective_of_finrank_eq_one hK z
    refine ⟨r • e, ?_⟩
    rw [map_smul, he]
    simpa only [Algebra.smul_def, mul_one] using hr
  · by_contra hsurj
    have hrangeNe : LinearMap.range rho₁ ≠ ⊤ := by
      intro hrange
      exact hsurj (LinearMap.range_eq_top.mp hrange)
    have honeMem : (1 : K) ∈ LinearMap.range rho₁ := ⟨e, he⟩
    have honeLe : ℝ ∙ (1 : K) ≤ LinearMap.range rho₁ :=
      (Submodule.span_singleton_le_iff_mem (1 : K)
        (LinearMap.range rho₁)).2 honeMem
    have hrangeLt : LinearMap.range rho₁ < ⊤ :=
      (lt_top_iff_ne_top).2 hrangeNe
    have hrangeDimLt :=
      Submodule.finrank_lt_finrank_of_lt hrangeLt
    have htopDim : Module.finrank ℝ (⊤ : Submodule ℝ K) = 2 := by
      simpa using hK
    rw [htopDim] at hrangeDimLt
    have honeDim : Module.finrank ℝ (ℝ ∙ (1 : K)) = 1 :=
      finrank_span_singleton one_ne_zero
    have hrangeDimLe : 1 ≤ Module.finrank ℝ (LinearMap.range rho₁) := by
      calc
        1 = Module.finrank ℝ (ℝ ∙ (1 : K)) := honeDim.symm
        _ ≤ Module.finrank ℝ (LinearMap.range rho₁) :=
          Submodule.finrank_mono honeLe
    have hrangeDim : Module.finrank ℝ (LinearMap.range rho₁) = 1 := by
      omega
    have hrangeEq : LinearMap.range rho₁ = ℝ ∙ (1 : K) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq honeLe
      rw [honeDim, hrangeDim]
    have hrho₂Range : LinearMap.range rho₂ ≤ LinearMap.range rho₁ := by
      rintro _ ⟨q, rfl⟩
      have hq : q ∈ submoduleProduct
          (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 1)) := by
        rw [submoduleProduct_top_linears_eq_top]
        exact Submodule.mem_top
      induction hq using Submodule.span_induction with
      | mem q hq =>
          obtain ⟨xy, rfl⟩ := hq
          rw [hmul]
          have hx : rho₁ (xy.1 : Form 1) ∈ ℝ ∙ (1 : K) := by
            rw [← hrangeEq]
            exact LinearMap.mem_range_self rho₁ (xy.1 : Form 1)
          have hy : rho₁ (xy.2 : Form 1) ∈ ℝ ∙ (1 : K) := by
            rw [← hrangeEq]
            exact LinearMap.mem_range_self rho₁ (xy.2 : Form 1)
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
          obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hy
          rw [← hr, ← hs]
          rw [hrangeEq]
          refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
          simp [Algebra.smul_def]
      | zero =>
          rw [map_zero]
          exact (LinearMap.range rho₁).zero_mem
      | add q q' _hq _hq' hqMem hq'Mem =>
          rw [map_add]
          exact (LinearMap.range rho₁).add_mem hqMem hq'Mem
      | smul r q _hq hqMem =>
          rw [map_smul]
          exact (LinearMap.range rho₁).smul_mem r hqMem
    have hrho₂Top : LinearMap.range rho₂ = ⊤ :=
      LinearMap.range_eq_top.mpr hrho₂
    apply hrangeNe
    apply top_unique
    rw [← hrho₂Top]
    exact hrho₂Range

/-- The kernel of an onto evaluation of ternary linear forms in a
two-dimensional real field is a real line. -/
theorem finrank_ker_formOneEvaluation_eq_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2) :
    Module.finrank ℝ (LinearMap.ker rho₁) = 1 := by
  have hrange : LinearMap.range rho₁ = ⊤ :=
    LinearMap.range_eq_top.mpr hrho₁
  have hnullity := rho₁.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hK, finrank_form_one] at hnullity
  omega

/-- Choose the real line which is the kernel of a nonreal point
evaluation. -/
theorem exists_kernel_generator_formOneEvaluation
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K)
    (hrho₁ : Function.Surjective rho₁)
    (hK : Module.finrank ℝ K = 2) :
    ∃ n : Form 1, n ≠ 0 ∧ LinearMap.ker rho₁ = ℝ ∙ n := by
  have hkerDim := finrank_ker_formOneEvaluation_eq_one rho₁ hrho₁ hK
  have hkerNe : LinearMap.ker rho₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkerDim
    omega
  obtain ⟨n, hnKer, hn⟩ := (LinearMap.ker rho₁).ne_bot_iff.mp hkerNe
  refine ⟨n, hn, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem n
      (LinearMap.ker rho₁)).2 hnKer
  · rw [finrank_span_singleton hn, hkerDim]

/-- Quadrics divisible by a fixed linear form. -/
def linearFactorQuadrics (n : Form 1) : Submodule ℝ (Form 2) :=
  LinearMap.range (formMulLeft (b := 1) n)

theorem linearFactorQuadrics_eq_product (n : Form 1) :
    linearFactorQuadrics n =
      submoduleProduct (ℝ ∙ n) (⊤ : Submodule ℝ (Form 1)) := by
  exact (submoduleProduct_span_singleton_top_eq_range n).symm

theorem finrank_linearFactorQuadrics
    {n : Form 1} (hn : n ≠ 0) :
    Module.finrank ℝ (linearFactorQuadrics n) = 3 := by
  calc
    Module.finrank ℝ (linearFactorQuadrics n) =
        Module.finrank ℝ (Form 1) := by
      rw [linearFactorQuadrics]
      exact LinearMap.finrank_range_of_inj
        (formMulLeft_injective hn)
    _ = 3 := finrank_form_one

/-- The quadrics divisible by a linear form invisible to `rho₁` are
invisible to the compatible quadratic evaluation `rho₂`. -/
theorem linearFactorQuadrics_le_ker
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ x y : Form 1,
      rho₂ (formMul x y) = rho₁ x * rho₁ y)
    {n : Form 1} (hn : rho₁ n = 0) :
    linearFactorQuadrics n ≤ LinearMap.ker rho₂ := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  change rho₂ (formMul n x) = 0
  rw [hmul, hn, zero_mul]

/-- At a nonreal point, the quadratic evaluation kernel is four
dimensional. -/
theorem finrank_ker_formTwoEvaluation_eq_four
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₂ : Form 2 →ₗ[ℝ] K)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2) :
    Module.finrank ℝ (LinearMap.ker rho₂) = 4 := by
  have hrange : LinearMap.range rho₂ = ⊤ :=
    LinearMap.range_eq_top.mpr hrho₂
  have hnullity := rho₂.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hK, finrank_form_two] at hnullity
  omega

/-- The quadrics vanishing at a nonreal point, modulo those divisible by
the real kernel line of that point, form a one-dimensional real quotient.
This is the intrinsic source of the single transverse coefficient used in
the exceptional-fiber descent. -/
theorem finrank_quotient_ker_formTwo_by_linearFactor_eq_one
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ x y : Form 1,
      rho₂ (formMul x y) = rho₁ x * rho₁ y)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    {n : Form 1} (hn : n ≠ 0) (hnKer : rho₁ n = 0) :
    Module.finrank ℝ
        (LinearMap.ker rho₂ ⧸
          (linearFactorQuadrics n).comap
            (LinearMap.ker rho₂).subtype) = 1 := by
  let D : Submodule ℝ (LinearMap.ker rho₂) :=
    (linearFactorQuadrics n).comap (LinearMap.ker rho₂).subtype
  have hDle : linearFactorQuadrics n ≤ LinearMap.ker rho₂ :=
    linearFactorQuadrics_le_ker rho₁ rho₂ hmul hnKer
  have hDeq : D.map (LinearMap.ker rho₂).subtype =
      linearFactorQuadrics n := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      refine ⟨⟨x, hDle hx⟩, ?_, rfl⟩
      exact hx
  have hDdim : Module.finrank ℝ D = 3 := by
    calc
      Module.finrank ℝ D =
          Module.finrank ℝ (D.map (LinearMap.ker rho₂).subtype) :=
        (Submodule.finrank_map_subtype_eq (LinearMap.ker rho₂) D).symm
      _ = Module.finrank ℝ (linearFactorQuadrics n) := by rw [hDeq]
      _ = 3 := finrank_linearFactorQuadrics hn
  have hkerDim := finrank_ker_formTwoEvaluation_eq_four rho₂ hrho₂ hK
  change Module.finrank ℝ ((LinearMap.ker rho₂) ⧸ D) = 1
  have hquotient := D.finrank_quotient_add_finrank
  omega

/-- Membership of both quadrics in the linear-factor subspace is exactly
the common-factor contradiction required by the coprime branch. -/
theorem quadraticPairHasCommonLinearFactor_of_mem_linearFactorQuadrics
    {q : Fin 2 → Form 2} {n : Form 1} (hn : n ≠ 0)
    (hq : ∀ j : Fin 2, q j ∈ linearFactorQuadrics n) :
    QuadraticPairHasCommonLinearFactor q := by
  have hqRange : ∀ j : Fin 2,
      q j ∈ LinearMap.range (formMulLeft (b := 1) n) := hq
  choose a ha using hqRange
  refine ⟨n, hn, a, ?_⟩
  intro j
  exact (ha j).symm

end LinearAndQuadraticEvaluation

end TernarySextic
