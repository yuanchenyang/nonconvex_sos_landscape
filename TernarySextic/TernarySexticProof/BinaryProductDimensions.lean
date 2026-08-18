import TernarySextic.TernarySexticProof.LinearPairProducts
import TernarySextic.TernarySexticProof.SymmetricProducts
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Exact dimensions of binary product spaces inside ternary forms. -/

private def binaryLinearBasis
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Module.Basis (Fin 2) ℝ W :=
  Module.finBasisOfFinrankEq ℝ W hW

private def binaryBasisLinears
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 2 → Form 1 :=
  fun i ↦ (binaryLinearBasis W hW i).1

private theorem binaryBasisLinears_linearIndependent
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearIndependent ℝ (binaryBasisLinears W hW) := by
  exact (binaryLinearBasis W hW).linearIndependent.map'
    W.subtype (Submodule.ker_subtype W)

private def binaryQuadraticCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    (Fin 2 → W) →ₗ[ℝ] Form 2 where
  toFun v := formMul (binaryBasisLinears W hW 0) (v 0).1 +
    formMul (binaryBasisLinears W hW 1) (v 1).1
  map_add' := by
    intro v w
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r v
    simp [formMul_smul_right]

private def binaryQuadraticKoszul
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 2 → W :=
  ![binaryLinearBasis W hW 1, -binaryLinearBasis W hW 0]

private theorem binaryQuadraticKoszul_ne_zero
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    binaryQuadraticKoszul W hW ≠ 0 := by
  intro hzero
  have hone := congrFun hzero (0 : Fin 2)
  have hbne := (binaryLinearBasis W hW).ne_zero (1 : Fin 2)
  exact hbne (by simpa [binaryQuadraticKoszul] using hone)

private theorem ker_binaryQuadraticCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.ker (binaryQuadraticCoefficientMap W hW) =
      ℝ ∙ binaryQuadraticKoszul W hW := by
  apply le_antisymm
  · intro v hv
    let q := binaryBasisLinears W hW
    let v' : Fin 2 → Form 1 := fun i ↦ (v i).1
    have hv' : v' ∈ LinearMap.ker (linearPairProductMap q) := by
      rw [LinearMap.mem_ker] at hv ⊢
      exact hv
    have hspan := linearPairProductMap_ker_le_koszulLine
      (binaryBasisLinears_linearIndependent W hW) hv'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    funext i
    apply Subtype.ext
    have hi := congrFun hc i
    fin_cases i <;>
      simpa [v', q, linearPairKoszul, binaryQuadraticKoszul] using hi.symm
  · intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [LinearMap.mem_ker, map_smul]
    suffices binaryQuadraticCoefficientMap W hW
        (binaryQuadraticKoszul W hW) = 0 by rw [this, smul_zero]
    apply Subtype.ext
    simp [binaryQuadraticCoefficientMap, binaryQuadraticKoszul,
      binaryBasisLinears, formMul]
    ring

private theorem range_binaryQuadraticCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.range (binaryQuadraticCoefficientMap W hW) =
      binaryQuadrics W := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (binaryQuadrics W).add_mem
      (formMul_mem_binaryQuadrics
        (binaryLinearBasis W hW 0).2 (v 0).2)
      (formMul_mem_binaryQuadrics
        (binaryLinearBasis W hW 1).2 (v 1).2)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : W := xy.2
    let b := binaryLinearBasis W hW
    let v : Fin 2 → W := fun i ↦ (b.repr x i) • y
    refine ⟨v, ?_⟩
    apply Subtype.ext
    have hx := b.sum_repr x
    have hxval := congrArg Subtype.val hx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hxval
    simp [binaryQuadraticCoefficientMap, binaryBasisLinears, v,
      formMul, MvPolynomial.smul_eq_C_mul] at hxval ⊢
    linear_combination (xy.2 : Form 1).1 * hxval

/-- Binary quadrics in a two-dimensional linear system have dimension
three. -/
theorem finrank_binaryQuadrics_eq_three_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryQuadrics W) = 3 := by
  let T := binaryQuadraticCoefficientMap W hW
  have hker : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    rw [ker_binaryQuadraticCoefficientMap W hW]
    exact finrank_span_singleton (binaryQuadraticKoszul_ne_zero W hW)
  have hrankNullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → W) = 4 := by
    rw [Module.finrank_pi_fintype]
    simp [hW]
  rw [hdomain, hker] at hrankNullity
  rw [← range_binaryQuadraticCoefficientMap W hW]
  omega

private def binaryQuadraticPowerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 3 → Form 2 :=
  let q := binaryBasisLinears W hW
  ![formMul (q 0) (q 0), formMul (q 0) (q 1),
    formMul (q 1) (q 1)]

private theorem homogenizedLinear_not_dvd_nonzero_constant
    {ell : Form 1} (hell : ell ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ¬ homogenizeForm ell ∣ (MvPolynomial.C c : HomPoly) := by
  intro hdvd
  have hEll : homogenizeForm ell ≠ 0 := by
    intro hzero
    exact hell (homogenizeForm_injective 1 (by simpa using hzero))
  have hdegree : (homogenizeForm ell).totalDegree = 1 :=
    (homogenizeForm_isHomogeneous ell).totalDegree hEll
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd
    (MvPolynomial.C_ne_zero.mpr hc)
  rw [hdegree, MvPolynomial.totalDegree_C] at hle
  omega

private theorem binaryQuadraticPowerFamily_linearIndependent
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearIndependent ℝ (binaryQuadraticPowerFamily W hW) := by
  let q := binaryBasisLinears W hW
  have hqLI : LinearIndependent ℝ q :=
    binaryBasisLinears_linearIndependent W hW
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  have hQ₀ne : Q₀ ≠ 0 := by
    intro hzero
    exact LinearIndependent.ne_zero (0 : Fin 2) hqLI
      (homogenizeForm_injective 1 (by simpa [Q₀] using hzero))
  have hrel : IsRelPrime Q₀ Q₁ :=
    homogenizedLinearPair_isRelPrime hqLI
  have hhom := congrArg (@homogenizeForm 2) hsum
  simp only [Fin.sum_univ_three, homogenizeForm_add,
    homogenizeForm_smul, homogenizeForm_zero,
    homogenizeForm_formMul] at hhom
  change c 0 • (Q₀ * Q₀) + c 1 • (Q₀ * Q₁) +
      c 2 • (Q₁ * Q₁) = 0 at hhom
  have hc₂ : c 2 = 0 := by
    by_contra hc₂
    have hdvd : Q₀ ∣ MvPolynomial.C (c 2) * Q₁ ^ 2 := by
      refine ⟨-(MvPolynomial.C (c 0) * Q₀ +
        MvPolynomial.C (c 1) * Q₁), ?_⟩
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul] at hhom
      linear_combination hhom
    have hconst : Q₀ ∣ (MvPolynomial.C (c 2) : HomPoly) :=
      hrel.pow_right.dvd_of_dvd_mul_right hdvd
    exact homogenizedLinear_not_dvd_nonzero_constant
      (LinearIndependent.ne_zero (0 : Fin 2) hqLI) hc₂ hconst
  have hlin : c 0 • q 0 + c 1 • q 1 = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hsum
    simp only [Fin.sum_univ_three] at hval
    simp [binaryQuadraticPowerFamily, q, hc₂, formMul,
      MvPolynomial.smul_eq_C_mul] at hval
    have hq₀val : (q 0).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (0 : Fin 2) hqLI (Subtype.ext hzero)
    apply mul_left_cancel₀ hq₀val
    simpa [MvPolynomial.smul_eq_C_mul] using hval
  have hzero := Fintype.linearIndependent_iff.mp hqLI
    (fun j : Fin 2 ↦ c j) hlin
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hc₂

private def binaryCubicCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    (Fin 2 → binaryQuadrics W) →ₗ[ℝ] Form 3 where
  toFun v := formMul (binaryBasisLinears W hW 0) (v 0).1 +
    formMul (binaryBasisLinears W hW 1) (v 1).1
  map_add' := by
    intro v w
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r v
    simp [formMul_smul_right]

private def binaryCubicKoszulMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    W →ₗ[ℝ] (Fin 2 → binaryQuadrics W) where
  toFun t := ![
    ⟨formMul (binaryBasisLinears W hW 1) t.1,
      formMul_mem_binaryQuadrics (binaryLinearBasis W hW 1).2 t.2⟩,
    -⟨formMul (binaryBasisLinears W hW 0) t.1,
      formMul_mem_binaryQuadrics (binaryLinearBasis W hW 0).2 t.2⟩]
  map_add' := by
    intro s t
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [formMul_add_right]
  map_smul' := by
    intro r t
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [formMul_smul_right]

private theorem binaryCubicKoszulMap_injective
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Function.Injective (binaryCubicKoszulMap W hW) := by
  intro s t hst
  apply Subtype.ext
  have hzero := congrArg
    (fun v : Fin 2 → binaryQuadrics W ↦ ((v 0 : binaryQuadrics W) : Form 2).1)
    hst
  have hq₁ : (binaryBasisLinears W hW 1).1 ≠ 0 := by
    intro hzero'
    exact (binaryLinearBasis W hW).ne_zero (1 : Fin 2)
      (Subtype.ext hzero')
  apply mul_left_cancel₀ hq₁
  simpa [binaryCubicKoszulMap, formMul] using hzero

private theorem binaryCubicKoszulMap_range_le_ker
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.range (binaryCubicKoszulMap W hW) ≤
      LinearMap.ker (binaryCubicCoefficientMap W hW) := by
  rintro _ ⟨t, rfl⟩
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [binaryCubicCoefficientMap, binaryCubicKoszulMap, formMul]
  ring

private theorem range_binaryCubicCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.range (binaryCubicCoefficientMap W hW) =
      binaryCubics W := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (binaryCubics W).add_mem
      (formMul_mem_binaryCubics
        (binaryLinearBasis W hW 0).2 (v 0).2)
      (formMul_mem_binaryCubics
        (binaryLinearBasis W hW 1).2 (v 1).2)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : binaryQuadrics W := xy.2
    let b := binaryLinearBasis W hW
    let v : Fin 2 → binaryQuadrics W := fun i ↦ (b.repr x i) • y
    refine ⟨v, ?_⟩
    apply Subtype.ext
    have hx := b.sum_repr x
    have hxval := congrArg Subtype.val hx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hxval
    simp [binaryCubicCoefficientMap, binaryBasisLinears, v,
      formMul, MvPolynomial.smul_eq_C_mul] at hxval ⊢
    linear_combination (xy.2 : Form 2).1 * hxval

private def binaryCubicPowerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 4 → Form 3 :=
  let q := binaryBasisLinears W hW
  let bq := binaryQuadraticPowerFamily W hW
  ![formMul (q 0) (bq 0), formMul (q 0) (bq 1),
    formMul (q 0) (bq 2), formMul (q 1) (bq 2)]

private theorem binaryCubicPowerFamily_linearIndependent
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearIndependent ℝ (binaryCubicPowerFamily W hW) := by
  let q := binaryBasisLinears W hW
  have hqLI : LinearIndependent ℝ q :=
    binaryBasisLinears_linearIndependent W hW
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  have hrel : IsRelPrime Q₀ Q₁ :=
    homogenizedLinearPair_isRelPrime hqLI
  have hhom := congrArg (@homogenizeForm 3) hsum
  simp only [Fin.sum_univ_four, homogenizeForm_add,
    homogenizeForm_smul, homogenizeForm_zero,
    homogenizeForm_formMul] at hhom
  change c 0 • (Q₀ * (Q₀ * Q₀)) +
      c 1 • (Q₀ * (Q₀ * Q₁)) +
      c 2 • (Q₀ * (Q₁ * Q₁)) +
      c 3 • (Q₁ * (Q₁ * Q₁)) = 0 at hhom
  have hc₃ : c 3 = 0 := by
    by_contra hc₃
    have hdvd : Q₀ ∣ MvPolynomial.C (c 3) * Q₁ ^ 3 := by
      refine ⟨-(MvPolynomial.C (c 0) * Q₀ ^ 2 +
        MvPolynomial.C (c 1) * Q₀ * Q₁ +
        MvPolynomial.C (c 2) * Q₁ ^ 2), ?_⟩
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul] at hhom
      linear_combination hhom
    have hconst : Q₀ ∣ (MvPolynomial.C (c 3) : HomPoly) :=
      hrel.pow_right.dvd_of_dvd_mul_right hdvd
    exact homogenizedLinear_not_dvd_nonzero_constant
      (LinearIndependent.ne_zero (0 : Fin 2) hqLI) hc₃ hconst
  have hquad : ∑ j : Fin 3,
      c j • binaryQuadraticPowerFamily W hW j = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hsum
    simp only [Fin.sum_univ_four] at hval
    simp [binaryCubicPowerFamily, binaryQuadraticPowerFamily, q, hc₃,
      formMul, MvPolynomial.smul_eq_C_mul] at hval ⊢
    have hq₀val : (q 0).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (0 : Fin 2) hqLI (Subtype.ext hzero)
    apply mul_left_cancel₀ hq₀val
    simpa [Fin.sum_univ_three, binaryQuadraticPowerFamily,
      MvPolynomial.smul_eq_C_mul] using hval
  have hzero := Fintype.linearIndependent_iff.mp
    (binaryQuadraticPowerFamily_linearIndependent W hW)
    (fun j : Fin 3 ↦ c j) hquad
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hc₃

/-- Binary cubics in a two-dimensional linear system have dimension four. -/
theorem finrank_binaryCubics_eq_four_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryCubics W) = 4 := by
  let T := binaryCubicCoefficientMap W hW
  have hkerLower : 2 ≤ Module.finrank ℝ (LinearMap.ker T) := by
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (binaryCubicKoszulMap W hW)) = 2 := by
      rw [LinearMap.finrank_range_of_inj
        (binaryCubicKoszulMap_injective W hW), hW]
    rw [← hrangeDim]
    exact Submodule.finrank_mono
      (binaryCubicKoszulMap_range_le_ker W hW)
  have hrankNullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → binaryQuadrics W) = 6 := by
    rw [Module.finrank_pi_fintype]
    simp [finrank_binaryQuadrics_eq_three_of_finrank_eq_two W hW]
  have hrangeUpper : Module.finrank ℝ (LinearMap.range T) ≤ 4 := by
    rw [hdomain] at hrankNullity
    omega
  have hfamilyMem : ∀ i : Fin 4,
      binaryCubicPowerFamily W hW i ∈ binaryCubics W := by
    intro i
    fin_cases i <;>
      exact formMul_mem_binaryCubics
        (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2
        (formMul_mem_binaryQuadrics
          (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2
          (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2)
  have hlower : 4 ≤ Module.finrank ℝ (binaryCubics W) := by
    rw [← finrank_span_eq_card
      (binaryCubicPowerFamily_linearIndependent W hW)]
    exact Submodule.finrank_mono
      (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact hfamilyMem i))
  rw [← range_binaryCubicCoefficientMap W hW] at hlower
  rw [← range_binaryCubicCoefficientMap W hW]
  omega

/-- Quartics in a chosen two-dimensional linear system. -/
def binaryQuartics (W : Submodule ℝ (Form 1)) :
    Submodule ℝ (Form 4) :=
  submoduleProduct W (binaryCubics W)

theorem formMul_mem_binaryQuartics
    {W : Submodule ℝ (Form 1)} {x : Form 1} {f : Form 3}
    (hx : x ∈ W) (hf : f ∈ binaryCubics W) :
    formMul x f ∈ binaryQuartics W :=
  formMul_mem_submoduleProduct hx hf

private def binaryQuarticCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    (Fin 2 → binaryCubics W) →ₗ[ℝ] Form 4 where
  toFun v := formMul (binaryBasisLinears W hW 0) (v 0).1 +
    formMul (binaryBasisLinears W hW 1) (v 1).1
  map_add' := by
    intro v w
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r v
    simp [formMul_smul_right]

private def binaryQuarticKoszulMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    binaryQuadrics W →ₗ[ℝ] (Fin 2 → binaryCubics W) where
  toFun t := ![
    ⟨formMul (binaryBasisLinears W hW 1) t.1,
      formMul_mem_binaryCubics (binaryLinearBasis W hW 1).2 t.2⟩,
    -⟨formMul (binaryBasisLinears W hW 0) t.1,
      formMul_mem_binaryCubics (binaryLinearBasis W hW 0).2 t.2⟩]
  map_add' := by
    intro s t
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [formMul_add_right]
  map_smul' := by
    intro r t
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [formMul_smul_right]

private theorem binaryQuarticKoszulMap_injective
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Function.Injective (binaryQuarticKoszulMap W hW) := by
  intro s t hst
  apply Subtype.ext
  have hzero := congrArg
    (fun v : Fin 2 → binaryCubics W ↦ ((v 0 : binaryCubics W) : Form 3).1)
    hst
  have hq₁ : (binaryBasisLinears W hW 1).1 ≠ 0 := by
    intro hzero'
    exact (binaryLinearBasis W hW).ne_zero (1 : Fin 2)
      (Subtype.ext hzero')
  apply mul_left_cancel₀ hq₁
  simpa [binaryQuarticKoszulMap, formMul] using hzero

private theorem binaryQuarticKoszulMap_range_le_ker
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.range (binaryQuarticKoszulMap W hW) ≤
      LinearMap.ker (binaryQuarticCoefficientMap W hW) := by
  rintro _ ⟨t, rfl⟩
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [binaryQuarticCoefficientMap, binaryQuarticKoszulMap, formMul]
  ring

private theorem range_binaryQuarticCoefficientMap
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearMap.range (binaryQuarticCoefficientMap W hW) =
      binaryQuartics W := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (binaryQuartics W).add_mem
      (formMul_mem_binaryQuartics
        (binaryLinearBasis W hW 0).2 (v 0).2)
      (formMul_mem_binaryQuartics
        (binaryLinearBasis W hW 1).2 (v 1).2)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : binaryCubics W := xy.2
    let b := binaryLinearBasis W hW
    let v : Fin 2 → binaryCubics W := fun i ↦ (b.repr x i) • y
    refine ⟨v, ?_⟩
    apply Subtype.ext
    have hx := b.sum_repr x
    have hxval := congrArg Subtype.val hx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hxval
    simp [binaryQuarticCoefficientMap, binaryBasisLinears, v,
      formMul, MvPolynomial.smul_eq_C_mul] at hxval ⊢
    linear_combination (xy.2 : Form 3).1 * hxval

private def binaryQuarticPowerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 5 → Form 4 :=
  let q := binaryBasisLinears W hW
  let bc := binaryCubicPowerFamily W hW
  ![formMul (q 0) (bc 0), formMul (q 0) (bc 1),
    formMul (q 0) (bc 2), formMul (q 0) (bc 3),
    formMul (q 1) (bc 3)]

private theorem binaryQuarticPowerFamily_linearIndependent
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearIndependent ℝ (binaryQuarticPowerFamily W hW) := by
  let q := binaryBasisLinears W hW
  have hqLI : LinearIndependent ℝ q :=
    binaryBasisLinears_linearIndependent W hW
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  have hrel : IsRelPrime Q₀ Q₁ :=
    homogenizedLinearPair_isRelPrime hqLI
  have hhom := congrArg (@homogenizeForm 4) hsum
  simp only [Fin.sum_univ_five, homogenizeForm_add,
    homogenizeForm_smul, homogenizeForm_zero,
    homogenizeForm_formMul] at hhom
  change c 0 • (Q₀ * (Q₀ * (Q₀ * Q₀))) +
      c 1 • (Q₀ * (Q₀ * (Q₀ * Q₁))) +
      c 2 • (Q₀ * (Q₀ * (Q₁ * Q₁))) +
      c 3 • (Q₀ * (Q₁ * (Q₁ * Q₁))) +
      c 4 • (Q₁ * (Q₁ * (Q₁ * Q₁))) = 0 at hhom
  have hc₄ : c 4 = 0 := by
    by_contra hc₄
    have hdvd : Q₀ ∣ MvPolynomial.C (c 4) * Q₁ ^ 4 := by
      refine ⟨-(MvPolynomial.C (c 0) * Q₀ ^ 3 +
        MvPolynomial.C (c 1) * Q₀ ^ 2 * Q₁ +
        MvPolynomial.C (c 2) * Q₀ * Q₁ ^ 2 +
        MvPolynomial.C (c 3) * Q₁ ^ 3), ?_⟩
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul] at hhom
      linear_combination hhom
    have hconst : Q₀ ∣ (MvPolynomial.C (c 4) : HomPoly) :=
      hrel.pow_right.dvd_of_dvd_mul_right hdvd
    exact homogenizedLinear_not_dvd_nonzero_constant
      (LinearIndependent.ne_zero (0 : Fin 2) hqLI) hc₄ hconst
  have hcubic : ∑ j : Fin 4,
      c j • binaryCubicPowerFamily W hW j = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hsum
    simp only [Fin.sum_univ_five] at hval
    simp [binaryQuarticPowerFamily, binaryCubicPowerFamily,
      binaryQuadraticPowerFamily, q, hc₄, formMul,
      MvPolynomial.smul_eq_C_mul] at hval ⊢
    have hq₀val : (q 0).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (0 : Fin 2) hqLI (Subtype.ext hzero)
    apply mul_left_cancel₀ hq₀val
    simpa [Fin.sum_univ_four, binaryCubicPowerFamily,
      binaryQuadraticPowerFamily, MvPolynomial.smul_eq_C_mul] using hval
  have hzero := Fintype.linearIndependent_iff.mp
    (binaryCubicPowerFamily_linearIndependent W hW)
    (fun j : Fin 4 ↦ c j) hcubic
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hzero 3
  · exact hc₄

/-- Binary quartics in a two-dimensional linear system have dimension
five. -/
theorem finrank_binaryQuartics_eq_five_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryQuartics W) = 5 := by
  let T := binaryQuarticCoefficientMap W hW
  have hkerLower : 3 ≤ Module.finrank ℝ (LinearMap.ker T) := by
    have hrangeDim : Module.finrank ℝ
        (LinearMap.range (binaryQuarticKoszulMap W hW)) = 3 := by
      rw [LinearMap.finrank_range_of_inj
        (binaryQuarticKoszulMap_injective W hW),
        finrank_binaryQuadrics_eq_three_of_finrank_eq_two W hW]
    rw [← hrangeDim]
    exact Submodule.finrank_mono
      (binaryQuarticKoszulMap_range_le_ker W hW)
  have hrankNullity := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 2 → binaryCubics W) = 8 := by
    rw [Module.finrank_pi_fintype]
    simp [finrank_binaryCubics_eq_four_of_finrank_eq_two W hW]
  have hrangeUpper : Module.finrank ℝ (LinearMap.range T) ≤ 5 := by
    rw [hdomain] at hrankNullity
    omega
  have hfamilyMem : ∀ i : Fin 5,
      binaryQuarticPowerFamily W hW i ∈ binaryQuartics W := by
    intro i
    fin_cases i <;>
      exact formMul_mem_binaryQuartics
        (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2
        (formMul_mem_binaryCubics
          (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2
          (formMul_mem_binaryQuadrics
            (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2
            (binaryLinearBasis W hW (by first | exact 0 | exact 1)).2))
  have hlower : 5 ≤ Module.finrank ℝ (binaryQuartics W) := by
    rw [← finrank_span_eq_card
      (binaryQuarticPowerFamily_linearIndependent W hW)]
    exact Submodule.finrank_mono
      (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact hfamilyMem i))
  rw [← range_binaryQuarticCoefficientMap W hW] at hlower
  rw [← range_binaryQuarticCoefficientMap W hW]
  omega

end TernarySextic
