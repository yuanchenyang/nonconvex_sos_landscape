import TernarySextic.TernarySexticProof.LinearPairProducts

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Degree-three products by a pair of independent linear forms.

This is the degree-shifted Koszul calculation needed by the common-factor
`(2,2,3)` Hilbert--Burch branch. -/

/-- Multiply a pair of quadratic coefficients by a pair of linear forms. -/
def linearPairQuadraticProductMap (a : Fin 2 → Form 1) :
    (Fin 2 → Form 2) →ₗ[ℝ] Form 3 where
  toFun v := formMul (a 0) (v 0) + formMul (a 1) (v 1)
  map_add' := by
    intro v w
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r v
    simp [formMul_smul_right]

@[simp] theorem linearPairQuadraticProductMap_apply
    (a : Fin 2 → Form 1) (v : Fin 2 → Form 2) :
    linearPairQuadraticProductMap a v =
      formMul (a 0) (v 0) + formMul (a 1) (v 1) := rfl

/-- The degree-one family of Koszul relations. -/
def linearPairQuadraticKoszulMap (a : Fin 2 → Form 1) :
    Form 1 →ₗ[ℝ] (Fin 2 → Form 2) where
  toFun t := ![formMul (a 1) t, -formMul (a 0) t]
  map_add' := by
    intro t s
    funext i
    fin_cases i
    · simp [formMul_add_right]
    · simp [formMul_add_right]
      abel
  map_smul' := by
    intro r t
    funext i
    fin_cases i <;> simp [formMul_smul_right]

@[simp] theorem linearPairQuadraticKoszulMap_zero
    (a : Fin 2 → Form 1) (t : Form 1) :
    linearPairQuadraticKoszulMap a t 0 = formMul (a 1) t := rfl

@[simp] theorem linearPairQuadraticKoszulMap_one
    (a : Fin 2 → Form 1) (t : Form 1) :
    linearPairQuadraticKoszulMap a t 1 = -formMul (a 0) t := rfl

theorem linearPairQuadraticKoszulMap_mem_ker
    (a : Fin 2 → Form 1) (t : Form 1) :
    linearPairQuadraticKoszulMap a t ∈
      LinearMap.ker (linearPairQuadraticProductMap a) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [linearPairQuadraticProductMap, formMul]
  ring

/-- Every quadratic-coefficient relation of an independent linear pair is
the evident Koszul relation with one linear multiplier. -/
theorem linearPairQuadraticProductMap_ker_eq_range_koszul
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    LinearMap.ker (linearPairQuadraticProductMap a) =
      LinearMap.range (linearPairQuadraticKoszulMap a) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hvEq : formMul (a 0) (v 0) + formMul (a 1) (v 1) = 0 := hv
    let A₀ := homogenizeForm (a 0)
    let A₁ := homogenizeForm (a 1)
    let V₀ := homogenizeForm (v 0)
    let V₁ := homogenizeForm (v 1)
    have hhom : A₀ * V₀ + A₁ * V₁ = 0 := by
      have h := congrArg (@homogenizeForm 3) hvEq
      simpa [A₀, A₁, V₀, V₁] using h
    have hA₁dvd : A₁ ∣ V₀ := by
      apply (homogenizedLinearPair_isRelPrime haLI).symm.dvd_of_dvd_mul_left
      refine ⟨-V₁, ?_⟩
      linear_combination hhom
    obtain ⟨w, hw⟩ := hA₁dvd
    have hA₁ne : A₁ ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (1 : Fin 2) haLI
        (homogenizeForm_injective 1 (by simpa [A₁] using hzero))
    have hwDegree : w.totalDegree ≤ 1 := by
      by_cases hwzero : w = 0
      · simp [hwzero]
      · have hV₀ne : V₀ ≠ 0 := by
          rw [hw]
          exact mul_ne_zero hA₁ne hwzero
        have hA₁Degree : A₁.totalDegree = 1 :=
          (homogenizeForm_isHomogeneous (a 1)).totalDegree hA₁ne
        have hV₀Degree : V₀.totalDegree = 2 :=
          (homogenizeForm_isHomogeneous (v 0)).totalDegree hV₀ne
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hA₁ne hwzero
        rw [← hw, hA₁Degree, hV₀Degree] at hmul
        omega
    let t : Form 1 := ⟨dehomogenizeHomPoly w,
      (totalDegree_dehomogenizeHomPoly_le w).trans hwDegree⟩
    have hv₀ : v 0 = formMul (a 1) t := by
      apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hw
      simp only [map_mul] at h
      simpa [A₁, V₀, t, formMul, mul_comm] using h
    have hv₁ : v 1 = -formMul (a 0) t := by
      apply Subtype.ext
      have hval := congrArg Subtype.val hvEq
      change (a 0).1 * (v 0).1 + (a 1).1 * (v 1).1 = 0 at hval
      have ha₁val : (a 1).1 ≠ 0 := by
        intro hzero
        exact LinearIndependent.ne_zero (1 : Fin 2) haLI (Subtype.ext hzero)
      have hcancel : (a 1).1 * (v 1).1 =
          (a 1).1 * (-formMul (a 0) t).1 := by
        rw [hv₀] at hval
        simp [formMul] at hval ⊢
        linear_combination hval
      exact mul_left_cancel₀ ha₁val hcancel
    refine ⟨t, ?_⟩
    funext i
    fin_cases i
    · exact hv₀.symm
    · exact hv₁.symm
  · rintro _ ⟨t, rfl⟩
    exact linearPairQuadraticKoszulMap_mem_ker a t

theorem linearPairQuadraticKoszulMap_injective
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Function.Injective (linearPairQuadraticKoszulMap a) := by
  intro t s hts
  have hcoord := congrFun hts (0 : Fin 2)
  apply Subtype.ext
  have hval := congrArg Subtype.val hcoord
  exact mul_left_cancel₀
    (by
      intro hzero
      exact LinearIndependent.ne_zero (1 : Fin 2) haLI
        (Subtype.ext hzero))
    hval

/-- The degree-three part of the ideal of two independent linear forms has
dimension nine. -/
theorem finrank_range_linearPairQuadraticProductMap
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a) :
    Module.finrank ℝ
      (LinearMap.range (linearPairQuadraticProductMap a)) = 9 := by
  have hker : Module.finrank ℝ
      (LinearMap.ker (linearPairQuadraticProductMap a)) = 3 := by
    rw [linearPairQuadraticProductMap_ker_eq_range_koszul haLI,
      LinearMap.finrank_range_of_inj
        (linearPairQuadraticKoszulMap_injective haLI),
      finrank_form_one]
  have hrankNullity :=
    (linearPairQuadraticProductMap a).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → Form 2) = 12 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain, hker] at hrankNullity
  omega

end TernarySextic
