import TernarySextic.TernarySexticProof.TaggedHomogenization
import TernarySextic.TernarySexticProof.ProductSpaces
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Products by a pair of tagged linear forms and their unique Koszul
relation. -/

def linearPairProductMap (q : Fin 2 → Form 1) :
    (Fin 2 → Form 1) →ₗ[ℝ] Form 2 where
  toFun v := formMul (q 0) (v 0) + formMul (q 1) (v 1)
  map_add' := by
    intro v w
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r v
    simp [formMul_smul_right]

@[simp] theorem linearPairProductMap_apply
    (q v : Fin 2 → Form 1) :
    linearPairProductMap q v =
      formMul (q 0) (v 0) + formMul (q 1) (v 1) := rfl

def linearPairKoszul (q : Fin 2 → Form 1) : Fin 2 → Form 1 :=
  ![q 1, -q 0]

@[simp] theorem linearPairKoszul_zero (q : Fin 2 → Form 1) :
    linearPairKoszul q 0 = q 1 := rfl

@[simp] theorem linearPairKoszul_one (q : Fin 2 → Form 1) :
    linearPairKoszul q 1 = -q 0 := rfl

theorem linearPairKoszul_mem_ker (q : Fin 2 → Form 1) :
    linearPairKoszul q ∈ LinearMap.ker (linearPairProductMap q) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [linearPairProductMap, linearPairKoszul, formMul]
  ring

/-- A linearly independent pair of linear forms has only the evident
degree-one Koszul relation. -/
theorem linearPairProductMap_ker_le_koszulLine
    {q : Fin 2 → Form 1} (hqLI : LinearIndependent ℝ q) :
    LinearMap.ker (linearPairProductMap q) ≤
      ℝ ∙ linearPairKoszul q := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hvEq : formMul (q 0) (v 0) + formMul (q 1) (v 1) = 0 := by
    exact hv
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  let V₀ := homogenizeForm (v 0)
  let V₁ := homogenizeForm (v 1)
  have hhom : Q₀ * V₀ + Q₁ * V₁ = 0 := by
    have h := congrArg (@homogenizeForm 2) hvEq
    simpa [Q₀, Q₁, V₀, V₁] using h
  have hQ₁dvd : Q₁ ∣ V₀ := by
    apply (homogenizedLinearPair_isRelPrime hqLI).symm.dvd_of_dvd_mul_left
    refine ⟨-V₁, ?_⟩
    linear_combination hhom
  obtain ⟨w, hw⟩ := hQ₁dvd
  have hQ₁ne : Q₁ ≠ 0 := by
    intro hzero
    exact LinearIndependent.ne_zero (1 : Fin 2) hqLI
      (homogenizeForm_injective 1 (by simpa [Q₁] using hzero))
  have hwDegree : w.totalDegree = 0 := by
    by_cases hwzero : w = 0
    · simp [hwzero]
    · have hV₀ne : V₀ ≠ 0 := by
        rw [hw]
        exact mul_ne_zero hQ₁ne hwzero
      have hQ₁Degree : Q₁.totalDegree = 1 :=
        (homogenizeForm_isHomogeneous (q 1)).totalDegree hQ₁ne
      have hV₀Degree : V₀.totalDegree = 1 :=
        (homogenizeForm_isHomogeneous (v 0)).totalDegree hV₀ne
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hQ₁ne hwzero
      rw [← hw, hQ₁Degree, hV₀Degree] at hmul
      omega
  have hwC : w = MvPolynomial.C (w.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hwDegree
  let c : ℝ := w.coeff 0
  have hv₀ : v 0 = c • q 1 := by
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hw
    simp only [map_mul] at h
    rw [hwC] at h
    have hC : dehomogenizeHomPoly (MvPolynomial.C c) =
        MvPolynomial.C c := by
      simp [dehomogenizeHomPoly]
    rw [hC] at h
    simpa [Q₁, V₀, c, MvPolynomial.smul_eq_C_mul, mul_comm] using h
  have hv₁ : v 1 = c • (-q 0) := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hvEq
    change (q 0).1 * (v 0).1 + (q 1).1 * (v 1).1 = 0 at hval
    have hq₁val : (q 1).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (1 : Fin 2) hqLI (Subtype.ext hzero)
    have hcancel : (q 1).1 * (v 1).1 =
        (q 1).1 * (c • (-q 0) : Form 1).1 := by
      rw [hv₀] at hval
      simp [MvPolynomial.smul_eq_C_mul] at hval ⊢
      linear_combination hval
    exact mul_left_cancel₀ hq₁val hcancel
  rw [Submodule.mem_span_singleton]
  refine ⟨c, ?_⟩
  funext i
  fin_cases i
  · simpa [linearPairKoszul] using hv₀.symm
  · simpa [linearPairKoszul] using hv₁.symm

end TernarySextic
