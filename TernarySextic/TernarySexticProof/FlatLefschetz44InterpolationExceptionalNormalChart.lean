import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationCofactorBasisChange
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Construction of the independent-normal exceptional chart.

At a nonreal residue let `n` generate the real kernel of linear-form
evaluation.  In the exceptional branch both row components of the
cofactor-hyperplane normal vanish on `n`.  If those two components are
independent, choose `x,y` dual to them.  Their residue values are a real
basis of the quadratic residue field, so after writing

`rho x = theta * eta`, `rho y = eta`,

the scalar `eta` is nonzero and `theta` is genuinely nonreal.  The five
columns of `exceptionalChartCofactors n x y` then lie in the original
cofactor hyperplane and hence are obtained from the canonical five
cofactor columns by an invertible change of generators. -/

section DualCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two independent real functionals admit dual vectors. -/
theorem exists_dual_vectors_of_linearIndependent_functionals
    (alpha beta : V →ₗ[ℝ] ℝ)
    (hpair : LinearIndependent ℝ
      (![alpha, beta] : Fin 2 → (V →ₗ[ℝ] ℝ))) :
    ∃ x y : V,
      alpha x = 1 ∧ beta x = 0 ∧
      alpha y = 0 ∧ beta y = 1 := by
  have hAlpha : alpha ≠ 0 := hpair.ne_zero 0
  have hex : ∃ x₀ : V, alpha x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAlpha
    ext x₀
    exact hall x₀
  obtain ⟨x₀, hx₀⟩ := hex
  have hnotLe : ¬ LinearMap.ker alpha ≤ LinearMap.ker beta := by
    intro hle
    obtain ⟨c, hc⟩ := dual_eq_smul_of_ker_le_ker alpha beta hAlpha hle
    rw [Fintype.linearIndependent_iff] at hpair
    let d : Fin 2 → ℝ := ![-c, 1]
    have hd : ∑ i : Fin 2,
        d i • (![alpha, beta] : Fin 2 → (V →ₗ[ℝ] ℝ)) i = 0 := by
      simp [d, Fin.sum_univ_two, hc]
    have := hpair d hd 1
    simp [d] at this
  rw [SetLike.not_le_iff_exists] at hnotLe
  obtain ⟨y₀, hy₀Alpha, hy₀Beta⟩ := hnotLe
  have hbetaY₀ : beta y₀ ≠ 0 := by
    simpa only [LinearMap.mem_ker] using hy₀Beta
  let y : V := (beta y₀)⁻¹ • y₀
  have hAlphaY : alpha y = 0 := by
    simp [y, LinearMap.mem_ker.mp hy₀Alpha]
  have hBetaY : beta y = 1 := by
    simp [y, hbetaY₀]
  let x' : V := (alpha x₀)⁻¹ • x₀
  have hAlphaX' : alpha x' = 1 := by
    simp [x', hx₀]
  let x : V := x' - (beta x') • y
  have hAlphaX : alpha x = 1 := by
    simp [x, hAlphaX', hAlphaY]
  have hBetaX : beta x = 0 := by
    simp [x, hBetaY]
  exact ⟨x, y, hAlphaX, hBetaX, hAlphaY, hBetaY⟩

/-- Dual coordinates to two normal rows, together with a kernel generator,
form a basis of ternary linear forms. -/
theorem linearIndependent_kernel_dual_coordinates
    (n x y : Form 1)
    (alpha beta : Form 1 →ₗ[ℝ] ℝ)
    (hn : n ≠ 0)
    (hAlphaN : alpha n = 0) (hBetaN : beta n = 0)
    (hAlphaX : alpha x = 1) (hBetaX : beta x = 0)
    (hAlphaY : alpha y = 0) (hBetaY : beta y = 1) :
    LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hAlpha := congrArg alpha hc
  have hBeta := congrArg beta hc
  have hc₁ : c 1 = 0 := by
    simpa [Fin.sum_univ_three, hAlphaN, hAlphaX, hAlphaY] using hAlpha
  have hc₂ : c 2 = 0 := by
    simpa [Fin.sum_univ_three, hBetaN, hBetaX, hBetaY] using hBeta
  have hc₀ : c 0 = 0 := by
    have hc' := hc
    simp [Fin.sum_univ_three, hc₁, hc₂] at hc'
    exact hc'.resolve_right hn
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

/-- Independent normal rows have a one-dimensional common kernel; a
nonzero generator of it together with dual vectors forms an adapted basis
of ternary linear forms. -/
theorem exists_commonKernel_dual_basis
    (alpha beta : Form 1 →ₗ[ℝ] ℝ)
    (hpair : LinearIndependent ℝ
      (![alpha, beta] : Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    ∃ n x y : Form 1,
      n ≠ 0 ∧ alpha n = 0 ∧ beta n = 0 ∧
      alpha x = 1 ∧ beta x = 0 ∧
      alpha y = 0 ∧ beta y = 1 ∧
      LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) := by
  obtain ⟨x, y, hAlphaX, hBetaX, hAlphaY, hBetaY⟩ :=
    exists_dual_vectors_of_linearIndependent_functionals alpha beta hpair
  let T : Form 1 →ₗ[ℝ] (Fin 2 → ℝ) := {
    toFun v := ![alpha v, beta v]
    map_add' := by
      intro v w
      funext i
      fin_cases i <;> simp
    map_smul' := by
      intro r v
      funext i
      fin_cases i <;> simp }
  have hsurj : Function.Surjective T := by
    intro w
    refine ⟨(w 0) • x + (w 1) • y, ?_⟩
    funext i
    fin_cases i <;>
      simp [T, hAlphaX, hBetaX, hAlphaY, hBetaY]
  have hrange : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hkerDim : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    have hnullity := T.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, finrank_form_one] at hnullity
    simp at hnullity
    omega
  have hkerNe : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkerDim
    omega
  obtain ⟨n, hnKer, hn⟩ := (LinearMap.ker T).ne_bot_iff.mp hkerNe
  have hnPair : T n = 0 := LinearMap.mem_ker.mp hnKer
  have hAlphaN : alpha n = 0 := by
    simpa [T] using congrFun hnPair (0 : Fin 2)
  have hBetaN : beta n = 0 := by
    simpa [T] using congrFun hnPair (1 : Fin 2)
  have hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) :=
    linearIndependent_kernel_dual_coordinates n x y alpha beta hn
      hAlphaN hBetaN hAlphaX hBetaX hAlphaY hBetaY
  exact ⟨n, x, y, hn, hAlphaN, hBetaN,
    hAlphaX, hBetaX, hAlphaY, hBetaY, hlin⟩

/-- If the common kernel of two independent normal rows is not the real
evaluation-kernel line, its generator has nonzero residue value. -/
theorem commonNormalKernel_evaluation_ne_zero
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (kernelGenerator : Form 1) (_hkernelGenerator : kernelGenerator ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ kernelGenerator)
    (alpha beta : Form 1 →ₗ[ℝ] ℝ)
    (n : Form 1) (hn : n ≠ 0)
    (hAlphaN : alpha n = 0) (hBetaN : beta n = 0)
    (hvisible : alpha kernelGenerator ≠ 0 ∨ beta kernelGenerator ≠ 0) :
    rho n ≠ 0 := by
  intro hnEval
  have hnKer : n ∈ LinearMap.ker rho :=
    LinearMap.mem_ker.mpr hnEval
  rw [hker] at hnKer
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hnKer
  have hrne : r ≠ 0 := by
    intro hrzero
    apply hn
    rw [← hr, hrzero, zero_smul]
  rcases hvisible with hAlpha | hBeta
  · apply hAlpha
    have happly := congrArg alpha hr
    simp [hAlphaN] at happly
    exact happly.resolve_left hrne
  · apply hBeta
    have happly := congrArg beta hr
    simp [hBetaN] at happly
    exact happly.resolve_left hrne

end DualCoordinates

section NonrealNormalChart

/-- In the independent exceptional-normal branch, dual normal coordinates
automatically have scaled nonreal residue values. -/
theorem exists_scaled_nonreal_dual_normal_chart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (n : Form 1) (hn : n ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ n)
    (alpha beta : Form 1 →ₗ[ℝ] ℝ)
    (hpair : LinearIndependent ℝ
      (![alpha, beta] : Fin 2 → (Form 1 →ₗ[ℝ] ℝ)))
    (hAlphaN : alpha n = 0) (hBetaN : beta n = 0) :
    ∃ x y : Form 1, ∃ theta eta : K,
      alpha x = 1 ∧ beta x = 0 ∧
      alpha y = 0 ∧ beta y = 1 ∧
      LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) ∧
      theta ∉ Set.range (algebraMap ℝ K) ∧ eta ≠ 0 ∧
      rho n = 0 ∧ rho x = theta * eta ∧ rho y = eta := by
  obtain ⟨x, y, hAlphaX, hBetaX, hAlphaY, hBetaY⟩ :=
    exists_dual_vectors_of_linearIndependent_functionals alpha beta hpair
  have hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) :=
    linearIndependent_kernel_dual_coordinates n x y alpha beta hn
      hAlphaN hBetaN hAlphaX hBetaX hAlphaY hBetaY
  have hRhoN : rho n = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self n
  let eta : K := rho y
  have heta : eta ≠ 0 := by
    intro hzero
    have hyKer : y ∈ LinearMap.ker rho := by
      rw [LinearMap.mem_ker]
      exact hzero
    rw [hker] at hyKer
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hyKer
    have hbeta := congrArg beta hr
    simp [hBetaY, hBetaN] at hbeta
  let theta : K := rho x / eta
  have hRhoX : rho x = theta * eta := by
    simp only [theta]
    field_simp
  have hTheta : theta ∉ Set.range (algebraMap ℝ K) := by
    rintro ⟨r, hr⟩
    have hxyKer : x - r • y ∈ LinearMap.ker rho := by
      rw [LinearMap.mem_ker, map_sub, map_smul, Algebra.smul_def,
        hRhoX, ← hr]
      ring
    rw [hker] at hxyKer
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxyKer
    have hAlpha := congrArg alpha hc
    simp [hAlphaN, hAlphaX, hAlphaY] at hAlpha
  exact ⟨x, y, theta, eta, hAlphaX, hBetaX, hAlphaY, hBetaY,
    hlin, hTheta, heta, hRhoN, hRhoX, rfl⟩

/-- Every normalized exceptional-chart column lies in the kernel of its
cofactor hyperplane functional. -/
theorem exceptionalChartCofactors_mem_cofactorKernel
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (n x y : Form 1)
    (hAlphaN : cofactorLeftFunctional L n = 0)
    (hBetaN : cofactorRightFunctional L n = 0)
    (hAlphaX : cofactorLeftFunctional L x = 1)
    (hBetaX : cofactorRightFunctional L x = 0)
    (hAlphaY : cofactorLeftFunctional L y = 0)
    (hBetaY : cofactorRightFunctional L y = 1) :
    ∀ k : Fin 5, exceptionalChartCofactors n x y k ∈ LinearMap.ker L := by
  intro k
  rw [LinearMap.mem_ker,
    cofactorFunctional_eq_left_add_right]
  fin_cases k <;>
    simp [exceptionalChartCofactors, hAlphaN, hBetaN,
      hAlphaX, hBetaX, hAlphaY, hBetaY]

/-- If the canonical cofactor columns span the cofactor hyperplane, the
five normalized chart columns are real combinations of them. -/
theorem exists_exceptionalChartCofactorChangeMatrix
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker L = Submodule.span ℝ (Set.range a))
    (n x y : Form 1)
    (hAlphaN : cofactorLeftFunctional L n = 0)
    (hBetaN : cofactorRightFunctional L n = 0)
    (hAlphaX : cofactorLeftFunctional L x = 1)
    (hBetaX : cofactorRightFunctional L x = 0)
    (hAlphaY : cofactorLeftFunctional L y = 0)
    (hBetaY : cofactorRightFunctional L y = 1) :
    ∃ D : Matrix (Fin 5) (Fin 5) ℝ,
      ∀ k : Fin 5, exceptionalChartCofactors n x y k =
        ∑ i : Fin 5, D k i • a i := by
  have hmem : ∀ k : Fin 5,
      exceptionalChartCofactors n x y k ∈
        Submodule.span ℝ (Set.range a) := by
    intro k
    rw [← hker]
    exact exceptionalChartCofactors_mem_cofactorKernel L n x y
      hAlphaN hBetaN hAlphaX hBetaX hAlphaY hBetaY k
  choose D hD using fun k : Fin 5 ↦
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hmem k)
  exact ⟨fun k i ↦ D k i, fun k ↦ (hD k).symm⟩

end NonrealNormalChart

end TernarySextic
