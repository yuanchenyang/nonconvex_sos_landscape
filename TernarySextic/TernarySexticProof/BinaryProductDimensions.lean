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
  letI : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  Module.finBasisOfFinrankEq ℝ W hW

private def binaryBasisLinears
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) : Fin 2 → Form 1 :=
  fun i ↦ (binaryLinearBasis W hW i).1

private theorem binaryBasisLinears_linearIndependent
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    LinearIndependent ℝ (binaryBasisLinears W hW) := by
  rw [LinearIndependent]
  intro l r hlr
  apply (binaryLinearBasis W hW).linearIndependent
  apply W.injective_subtype
  simpa only [LinearMap.map_finsupp_linearCombination,
    Function.comp_apply, binaryBasisLinears] using hlr

private theorem sum_repr_binaryBasisLinears
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) (x : W) :
    (∑ i : Fin 2, ((binaryLinearBasis W hW).repr x i) •
      binaryBasisLinears W hW i) = (x : Form 1) := by
  simpa only [binaryBasisLinears] using
    congrArg Subtype.val ((binaryLinearBasis W hW).sum_repr x)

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
      simpa [v', q, linearPairKoszul, binaryQuadraticKoszul] using hi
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
    have hx := b.sum_repr x
    have hx' : (b.repr x 0) • (b 0 : W) +
        (b.repr x 1) • (b 1 : W) = x := by
      simpa only [Fin.sum_univ_two] using hx
    change formMul (binaryBasisLinears W hW 0) ((v 0 : W) : Form 1) +
      formMul (binaryBasisLinears W hW 1) ((v 1 : W) : Form 1) =
        formMul (x : Form 1) (y : Form 1)
    rw [← hx']
    simp [binaryBasisLinears, v, b]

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
  let v : Fin 2 → Form 1 :=
    ![c 0 • q 0 + c 1 • q 1, c 2 • q 1]
  have hv : v ∈ LinearMap.ker (linearPairProductMap q) := by
    rw [LinearMap.mem_ker]
    simpa [v, linearPairProductMap, binaryQuadraticPowerFamily, q,
      Fin.sum_univ_three, formMul_add_right, formMul_smul_right] using hsum
  have hvSpan := linearPairProductMap_ker_le_koszulLine hqLI hv
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hvSpan
  have hr₀ := congrFun hr (0 : Fin 2)
  have hr₁ := congrFun hr (1 : Fin 2)
  have hlast : r • q 0 + c 2 • q 1 = 0 := by
    have hlastEq : r • q 0 = -(c 2 • q 1) := by
      simpa [v, linearPairKoszul] using congrArg Neg.neg hr₁
    rw [hlastEq]
    simp
  have hlastZero := Fintype.linearIndependent_iff.mp hqLI
    ![r, c 2] (by simpa [Fin.sum_univ_two] using hlast)
  have hrzero : r = 0 := by simpa using hlastZero 0
  have hc₂ : c 2 = 0 := by simpa using hlastZero 1
  have hfirst : c 0 • q 0 + c 1 • q 1 = 0 := by
    simpa [v, linearPairKoszul, hrzero] using hr₀.symm
  have hzero := Fintype.linearIndependent_iff.mp hqLI
    ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hfirst)
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hc₂

private theorem binaryQuadrics_eq_span_powerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    binaryQuadrics W =
      Submodule.span ℝ (Set.range (binaryQuadraticPowerFamily W hW)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : W := xy.2
    let q := binaryBasisLinears W hW
    let P := Submodule.span ℝ
      (Set.range (binaryQuadraticPowerFamily W hW))
    change formMul (x : Form 1) (y : Form 1) ∈ P
    have hx :
        ((binaryLinearBasis W hW).repr x 0) • q 0 +
          ((binaryLinearBasis W hW).repr x 1) • q 1 =
            (x : Form 1) := by
      simpa only [Fin.sum_univ_two, q] using
        sum_repr_binaryBasisLinears W hW x
    have hy :
        ((binaryLinearBasis W hW).repr y 0) • q 0 +
          ((binaryLinearBasis W hW).repr y 1) • q 1 =
            (y : Form 1) := by
      simpa only [Fin.sum_univ_two, q] using
        sum_repr_binaryBasisLinears W hW y
    have hprod : formMul (x : Form 1) (y : Form 1) =
        (((binaryLinearBasis W hW).repr x 0) *
            ((binaryLinearBasis W hW).repr y 0)) •
              binaryQuadraticPowerFamily W hW 0 +
          (((binaryLinearBasis W hW).repr x 0) *
              ((binaryLinearBasis W hW).repr y 1) +
            ((binaryLinearBasis W hW).repr x 1) *
              ((binaryLinearBasis W hW).repr y 0)) •
                binaryQuadraticPowerFamily W hW 1 +
          (((binaryLinearBasis W hW).repr x 1) *
            ((binaryLinearBasis W hW).repr y 1)) •
              binaryQuadraticPowerFamily W hW 2 := by
      rw [← hx, ← hy]
      apply Subtype.ext
      simp [binaryQuadraticPowerFamily, q, formMul,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hprod]
    have hmem (i : Fin 3) :
        binaryQuadraticPowerFamily W hW i ∈ P :=
      Submodule.subset_span (Set.mem_range_self i)
    exact P.add_mem
      (P.add_mem (P.smul_mem _ (hmem 0)) (P.smul_mem _ (hmem 1)))
      (P.smul_mem _ (hmem 2))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hq₀ : binaryBasisLinears W hW 0 ∈ W :=
      (binaryLinearBasis W hW 0).2
    have hq₁ : binaryBasisLinears W hW 1 ∈ W :=
      (binaryLinearBasis W hW 1).2
    fin_cases i
    · simpa [binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuadrics hq₀ hq₀
    · simpa [binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuadrics hq₀ hq₁
    · simpa [binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuadrics hq₁ hq₁

/-- Binary quadrics in a two-dimensional linear system have dimension
three. -/
theorem finrank_binaryQuadrics_eq_three_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryQuadrics W) = 3 := by
  rw [binaryQuadrics_eq_span_powerFamily W hW,
    finrank_span_eq_card
      (binaryQuadraticPowerFamily_linearIndependent W hW)]
  simp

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
    fin_cases i
    · simp [formMul_add_right]
    · simp [formMul_add_right]
      abel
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
    (fun v : Fin 2 → binaryQuadrics W ↦
      ((v 0 : binaryQuadrics W) : Form 2)) hst
  have hq₁ : binaryBasisLinears W hW 1 ≠ 0 :=
    LinearIndependent.ne_zero 1
      (binaryBasisLinears_linearIndependent W hW)
  exact formMulLeft_injective hq₁ (by
    simpa [binaryCubicKoszulMap] using hzero)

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
    have hx := b.sum_repr x
    have hx' : (b.repr x 0) • (b 0 : W) +
        (b.repr x 1) • (b 1 : W) = x := by
      simpa only [Fin.sum_univ_two] using hx
    change formMul (binaryBasisLinears W hW 0)
        ((v 0 : binaryQuadrics W) : Form 2) +
      formMul (binaryBasisLinears W hW 1)
        ((v 1 : binaryQuadrics W) : Form 2) =
      formMul (x : Form 1) (y : Form 2)
    rw [← hx']
    simp [binaryBasisLinears, v, b]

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
  have hhom :
      MvPolynomial.C (c 0) * (Q₀ * (Q₀ * Q₀)) +
        MvPolynomial.C (c 1) * (Q₀ * (Q₀ * Q₁)) +
        MvPolynomial.C (c 2) * (Q₀ * (Q₁ * Q₁)) +
        MvPolynomial.C (c 3) * (Q₁ * (Q₁ * Q₁)) = 0 := by
    simpa [Fin.sum_univ_four, binaryCubicPowerFamily,
      binaryQuadraticPowerFamily, q, Q₀, Q₁] using
      congrArg (@homogenizeForm 3) hsum
  have hc₃ : c 3 = 0 := by
    by_contra hc₃
    have hdvd : Q₀ ∣ MvPolynomial.C (c 3) * Q₁ ^ 3 := by
      refine ⟨-(MvPolynomial.C (c 0) * Q₀ ^ 2 +
        MvPolynomial.C (c 1) * Q₀ * Q₁ +
        MvPolynomial.C (c 2) * Q₁ ^ 2), ?_⟩
      linear_combination hhom
    have hconst : Q₀ ∣ (MvPolynomial.C (c 3) : HomPoly) :=
      hrel.pow_right.dvd_of_dvd_mul_right hdvd
    exact homogenizedLinear_not_dvd_nonzero_constant
      (LinearIndependent.ne_zero (0 : Fin 2) hqLI) hc₃ hconst
  have hquad : ∑ j : Fin 3,
      c j.castSucc • binaryQuadraticPowerFamily W hW j = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hsum
    simp only [Fin.sum_univ_four] at hval
    simp [Fin.sum_univ_three, binaryCubicPowerFamily,
      binaryQuadraticPowerFamily, hc₃, formMul,
      MvPolynomial.smul_eq_C_mul] at hval ⊢
    have hq₀val : (q 0).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (0 : Fin 2) hqLI (Subtype.ext hzero)
    apply mul_left_cancel₀ hq₀val
    linear_combination hval
  have hzero := Fintype.linearIndependent_iff.mp
    (binaryQuadraticPowerFamily_linearIndependent W hW)
    (fun j : Fin 3 ↦ c j.castSucc) hquad
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hc₃

private theorem binaryCubics_eq_span_powerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    binaryCubics W =
      Submodule.span ℝ (Set.range (binaryCubicPowerFamily W hW)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : binaryQuadrics W := xy.2
    let q := binaryBasisLinears W hW
    let P := Submodule.span ℝ
      (Set.range (binaryCubicPowerFamily W hW))
    change formMul (x : Form 1) (y : Form 2) ∈ P
    have hx :
        ((binaryLinearBasis W hW).repr x 0) • q 0 +
          ((binaryLinearBasis W hW).repr x 1) • q 1 =
            (x : Form 1) := by
      simpa only [Fin.sum_univ_two, q] using
        sum_repr_binaryBasisLinears W hW x
    have hySpan : (y : Form 2) ∈ Submodule.span ℝ
        (Set.range (binaryQuadraticPowerFamily W hW)) := by
      rw [← binaryQuadrics_eq_span_powerFamily W hW]
      exact y.2
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hySpan
    have hc' :
        c 0 • binaryQuadraticPowerFamily W hW 0 +
          c 1 • binaryQuadraticPowerFamily W hW 1 +
          c 2 • binaryQuadraticPowerFamily W hW 2 = (y : Form 2) := by
      simpa only [Fin.sum_univ_three] using hc
    have hprod : formMul (x : Form 1) (y : Form 2) =
        (((binaryLinearBasis W hW).repr x 0) * c 0) •
            binaryCubicPowerFamily W hW 0 +
          (((binaryLinearBasis W hW).repr x 0) * c 1 +
            ((binaryLinearBasis W hW).repr x 1) * c 0) •
              binaryCubicPowerFamily W hW 1 +
          (((binaryLinearBasis W hW).repr x 0) * c 2 +
            ((binaryLinearBasis W hW).repr x 1) * c 1) •
              binaryCubicPowerFamily W hW 2 +
          (((binaryLinearBasis W hW).repr x 1) * c 2) •
            binaryCubicPowerFamily W hW 3 := by
      rw [← hx, ← hc']
      apply Subtype.ext
      simp [binaryCubicPowerFamily, binaryQuadraticPowerFamily, q, formMul,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hprod]
    have hmem (i : Fin 4) : binaryCubicPowerFamily W hW i ∈ P :=
      Submodule.subset_span (Set.mem_range_self i)
    exact P.add_mem
      (P.add_mem
        (P.add_mem (P.smul_mem _ (hmem 0)) (P.smul_mem _ (hmem 1)))
        (P.smul_mem _ (hmem 2)))
      (P.smul_mem _ (hmem 3))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hq₀ : binaryBasisLinears W hW 0 ∈ W :=
      (binaryLinearBasis W hW 0).2
    have hq₁ : binaryBasisLinears W hW 1 ∈ W :=
      (binaryLinearBasis W hW 1).2
    fin_cases i
    · simpa [binaryCubicPowerFamily, binaryQuadraticPowerFamily] using
        formMul_mem_binaryCubics hq₀
          (formMul_mem_binaryQuadrics hq₀ hq₀)
    · simpa [binaryCubicPowerFamily, binaryQuadraticPowerFamily] using
        formMul_mem_binaryCubics hq₀
          (formMul_mem_binaryQuadrics hq₀ hq₁)
    · simpa [binaryCubicPowerFamily, binaryQuadraticPowerFamily] using
        formMul_mem_binaryCubics hq₀
          (formMul_mem_binaryQuadrics hq₁ hq₁)
    · simpa [binaryCubicPowerFamily, binaryQuadraticPowerFamily] using
        formMul_mem_binaryCubics hq₁
          (formMul_mem_binaryQuadrics hq₁ hq₁)

/-- Binary cubics in a two-dimensional linear system have dimension four. -/
theorem finrank_binaryCubics_eq_four_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryCubics W) = 4 := by
  rw [binaryCubics_eq_span_powerFamily W hW,
    finrank_span_eq_card (binaryCubicPowerFamily_linearIndependent W hW)]
  simp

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
    fin_cases i
    · simp [formMul_add_right]
    · simp [formMul_add_right]
      abel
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
    (fun v : Fin 2 → binaryCubics W ↦
      ((v 0 : binaryCubics W) : Form 3)) hst
  have hq₁ : binaryBasisLinears W hW 1 ≠ 0 :=
    LinearIndependent.ne_zero 1
      (binaryBasisLinears_linearIndependent W hW)
  exact formMulLeft_injective hq₁ (by
    simpa [binaryQuarticKoszulMap] using hzero)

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
    have hx := b.sum_repr x
    have hx' : (b.repr x 0) • (b 0 : W) +
        (b.repr x 1) • (b 1 : W) = x := by
      simpa only [Fin.sum_univ_two] using hx
    change formMul (binaryBasisLinears W hW 0)
        ((v 0 : binaryCubics W) : Form 3) +
      formMul (binaryBasisLinears W hW 1)
        ((v 1 : binaryCubics W) : Form 3) =
      formMul (x : Form 1) (y : Form 3)
    rw [← hx']
    simp [binaryBasisLinears, v, b]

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
  have hhom :
      MvPolynomial.C (c 0) * (Q₀ * (Q₀ * (Q₀ * Q₀))) +
        MvPolynomial.C (c 1) * (Q₀ * (Q₀ * (Q₀ * Q₁))) +
        MvPolynomial.C (c 2) * (Q₀ * (Q₀ * (Q₁ * Q₁))) +
        MvPolynomial.C (c 3) * (Q₀ * (Q₁ * (Q₁ * Q₁))) +
        MvPolynomial.C (c 4) * (Q₁ * (Q₁ * (Q₁ * Q₁))) = 0 := by
    simpa [Fin.sum_univ_five, binaryQuarticPowerFamily,
      binaryCubicPowerFamily, binaryQuadraticPowerFamily, q, Q₀, Q₁] using
      congrArg (@homogenizeForm 4) hsum
  have hc₄ : c 4 = 0 := by
    by_contra hc₄
    have hdvd : Q₀ ∣ MvPolynomial.C (c 4) * Q₁ ^ 4 := by
      refine ⟨-(MvPolynomial.C (c 0) * Q₀ ^ 3 +
        MvPolynomial.C (c 1) * Q₀ ^ 2 * Q₁ +
        MvPolynomial.C (c 2) * Q₀ * Q₁ ^ 2 +
        MvPolynomial.C (c 3) * Q₁ ^ 3), ?_⟩
      linear_combination hhom
    have hconst : Q₀ ∣ (MvPolynomial.C (c 4) : HomPoly) :=
      hrel.pow_right.dvd_of_dvd_mul_right hdvd
    exact homogenizedLinear_not_dvd_nonzero_constant
      (LinearIndependent.ne_zero (0 : Fin 2) hqLI) hc₄ hconst
  have hcubic : ∑ j : Fin 4,
      c j.castSucc • binaryCubicPowerFamily W hW j = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hsum
    simp only [Fin.sum_univ_five] at hval
    simp [Fin.sum_univ_four, binaryQuarticPowerFamily,
      binaryCubicPowerFamily, binaryQuadraticPowerFamily, hc₄, formMul,
      MvPolynomial.smul_eq_C_mul] at hval ⊢
    have hq₀val : (q 0).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (0 : Fin 2) hqLI (Subtype.ext hzero)
    apply mul_left_cancel₀ hq₀val
    linear_combination hval
  have hzero := Fintype.linearIndependent_iff.mp
    (binaryCubicPowerFamily_linearIndependent W hW)
    (fun j : Fin 4 ↦ c j.castSucc) hcubic
  fin_cases i
  · exact hzero 0
  · exact hzero 1
  · exact hzero 2
  · exact hzero 3
  · exact hc₄

private theorem binaryQuartics_eq_span_powerFamily
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    binaryQuartics W =
      Submodule.span ℝ (Set.range (binaryQuarticPowerFamily W hW)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨xy, rfl⟩
    let x : W := xy.1
    let y : binaryCubics W := xy.2
    let q := binaryBasisLinears W hW
    let P := Submodule.span ℝ
      (Set.range (binaryQuarticPowerFamily W hW))
    change formMul (x : Form 1) (y : Form 3) ∈ P
    have hx :
        ((binaryLinearBasis W hW).repr x 0) • q 0 +
          ((binaryLinearBasis W hW).repr x 1) • q 1 =
            (x : Form 1) := by
      simpa only [Fin.sum_univ_two, q] using
        sum_repr_binaryBasisLinears W hW x
    have hySpan : (y : Form 3) ∈ Submodule.span ℝ
        (Set.range (binaryCubicPowerFamily W hW)) := by
      rw [← binaryCubics_eq_span_powerFamily W hW]
      exact y.2
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hySpan
    have hc' :
        c 0 • binaryCubicPowerFamily W hW 0 +
          c 1 • binaryCubicPowerFamily W hW 1 +
          c 2 • binaryCubicPowerFamily W hW 2 +
          c 3 • binaryCubicPowerFamily W hW 3 = (y : Form 3) := by
      simpa only [Fin.sum_univ_four] using hc
    have hprod : formMul (x : Form 1) (y : Form 3) =
        (((binaryLinearBasis W hW).repr x 0) * c 0) •
            binaryQuarticPowerFamily W hW 0 +
          (((binaryLinearBasis W hW).repr x 0) * c 1 +
            ((binaryLinearBasis W hW).repr x 1) * c 0) •
              binaryQuarticPowerFamily W hW 1 +
          (((binaryLinearBasis W hW).repr x 0) * c 2 +
            ((binaryLinearBasis W hW).repr x 1) * c 1) •
              binaryQuarticPowerFamily W hW 2 +
          (((binaryLinearBasis W hW).repr x 0) * c 3 +
            ((binaryLinearBasis W hW).repr x 1) * c 2) •
              binaryQuarticPowerFamily W hW 3 +
          (((binaryLinearBasis W hW).repr x 1) * c 3) •
            binaryQuarticPowerFamily W hW 4 := by
      rw [← hx, ← hc']
      apply Subtype.ext
      simp [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily, q, formMul,
        MvPolynomial.smul_eq_C_mul]
      ring
    rw [hprod]
    have hmem (i : Fin 5) : binaryQuarticPowerFamily W hW i ∈ P :=
      Submodule.subset_span (Set.mem_range_self i)
    exact P.add_mem
      (P.add_mem
        (P.add_mem
          (P.add_mem (P.smul_mem _ (hmem 0)) (P.smul_mem _ (hmem 1)))
          (P.smul_mem _ (hmem 2)))
        (P.smul_mem _ (hmem 3)))
      (P.smul_mem _ (hmem 4))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hq₀ : binaryBasisLinears W hW 0 ∈ W :=
      (binaryLinearBasis W hW 0).2
    have hq₁ : binaryBasisLinears W hW 1 ∈ W :=
      (binaryLinearBasis W hW 1).2
    fin_cases i
    · simpa [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuartics hq₀
          (formMul_mem_binaryCubics hq₀
            (formMul_mem_binaryQuadrics hq₀ hq₀))
    · simpa [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuartics hq₀
          (formMul_mem_binaryCubics hq₀
            (formMul_mem_binaryQuadrics hq₀ hq₁))
    · simpa [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuartics hq₀
          (formMul_mem_binaryCubics hq₀
            (formMul_mem_binaryQuadrics hq₁ hq₁))
    · simpa [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuartics hq₀
          (formMul_mem_binaryCubics hq₁
            (formMul_mem_binaryQuadrics hq₁ hq₁))
    · simpa [binaryQuarticPowerFamily, binaryCubicPowerFamily,
        binaryQuadraticPowerFamily] using
        formMul_mem_binaryQuartics hq₁
          (formMul_mem_binaryCubics hq₁
            (formMul_mem_binaryQuadrics hq₁ hq₁))

/-- Binary quartics in a two-dimensional linear system have dimension
five. -/
theorem finrank_binaryQuartics_eq_five_of_finrank_eq_two
    (W : Submodule ℝ (Form 1))
    (hW : Module.finrank ℝ W = 2) :
    Module.finrank ℝ (binaryQuartics W) = 5 := by
  rw [binaryQuartics_eq_span_powerFamily W hW,
    finrank_span_eq_card (binaryQuarticPowerFamily_linearIndependent W hW)]
  simp

/-- Multiplying a space containing two independent degree-`d` forms by a
two-dimensional space of linear forms produces at least three independent
degree-`d + 1` forms. -/
theorem finrank_submoduleProduct_forms_linears_ge_three
    {d : ℕ}
    (W : Submodule ℝ (Form 1))
    (Q : Submodule ℝ (Form d))
    (hW : Module.finrank ℝ W = 2)
    (hQ : 2 ≤ Module.finrank ℝ Q) :
    3 ≤ Module.finrank ℝ (submoduleProduct Q W) := by
  let q : Fin 2 → Form 1 := binaryBasisLinears W hW
  obtain ⟨fQ, hfQ⟩ := exists_linearIndependent_of_le_finrank hQ
  let f : Fin 2 → Form d := fun i ↦ (fQ i).1
  have hqLI : LinearIndependent ℝ q :=
    binaryBasisLinears_linearIndependent W hW
  have hfLI : LinearIndependent ℝ f := by
    rw [LinearIndependent]
    intro l r hlr
    apply hfQ
    apply Q.injective_subtype
    simpa only [LinearMap.map_finsupp_linearCombination,
      Function.comp_apply, f] using hlr
  have hf₀ne : f 0 ≠ 0 := LinearIndependent.ne_zero 0 hfLI
  let pair : Fin 2 → Form (d + 1) := fun i ↦ formMul (f 0) (q i)
  have hpairLI : LinearIndependent ℝ pair := by
    rw [LinearIndependent]
    intro l r hlr
    apply hqLI
    apply formMulLeft_injective hf₀ne
    simpa only [LinearMap.map_finsupp_linearCombination,
      Function.comp_apply, formMulLeft_apply, pair] using hlr
  let L : Submodule ℝ (Form (d + 1)) :=
    Submodule.span ℝ (Set.range pair)
  let S : Submodule ℝ (Form (d + 1)) := submoduleProduct Q W
  have hLdim : Module.finrank ℝ L = 2 := by
    simpa [L] using finrank_span_eq_card hpairLI
  have hLle : L ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact formMul_mem_submoduleProduct (show f 0 ∈ Q from (fQ 0).2)
      (show q i ∈ W from (binaryLinearBasis W hW i).2)
  by_contra hsmall
  have hSupper : Module.finrank ℝ S ≤ 2 := by
    have : Module.finrank ℝ S < 3 := Nat.lt_of_not_ge hsmall
    omega
  have hSlower : 2 ≤ Module.finrank ℝ S := by
    calc
      2 = Module.finrank ℝ L := hLdim.symm
      _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hLle
  have hSdim : Module.finrank ℝ S = 2 := by omega
  have hLS : L = S := Submodule.eq_of_le_of_finrank_eq hLle (by
    rw [hLdim, hSdim])
  have hf₁q₀S : formMul (f 1) (q 0) ∈ S :=
    formMul_mem_submoduleProduct (show f 1 ∈ Q from (fQ 1).2)
      (show q 0 ∈ W from (binaryLinearBasis W hW 0).2)
  have hf₁q₁S : formMul (f 1) (q 1) ∈ S :=
    formMul_mem_submoduleProduct (show f 1 ∈ Q from (fQ 1).2)
      (show q 1 ∈ W from (binaryLinearBasis W hW 1).2)
  have hf₁q₀L : formMul (f 1) (q 0) ∈ L := by
    rw [hLS]
    exact hf₁q₀S
  have hf₁q₁L : formMul (f 1) (q 1) ∈ L := by
    rw [hLS]
    exact hf₁q₁S
  obtain ⟨a, ha⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf₁q₀L
  obtain ⟨b, hb⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf₁q₁L
  have ha' : a 0 • formMul (f 0) (q 0) +
      a 1 • formMul (f 0) (q 1) = formMul (f 1) (q 0) := by
    simpa [pair, Fin.sum_univ_two] using ha
  have hb' : b 0 • formMul (f 0) (q 0) +
      b 1 • formMul (f 0) (q 1) = formMul (f 1) (q 1) := by
    simpa [pair, Fin.sum_univ_two] using hb
  have haVal := congrArg Subtype.val ha'
  have hbVal := congrArg Subtype.val hb'
  simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul] at haVal hbVal
  have hquad :
      (-b 0) • formMul (q 0) (q 0) +
        (a 0 - b 1) • formMul (q 0) (q 1) +
        a 1 • formMul (q 1) (q 1) = 0 := by
    apply Subtype.ext
    simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_zero, MvPolynomial.smul_eq_C_mul, map_neg,
      MvPolynomial.C_sub]
    have hf₀Val : (f 0).1 ≠ 0 := by
      intro hz
      exact hf₀ne (Subtype.ext hz)
    apply mul_left_cancel₀ hf₀Val
    linear_combination (q 1).1 * haVal - (q 0).1 * hbVal
  let c : Fin 3 → ℝ := ![-b 0, a 0 - b 1, a 1]
  have hcSum : ∑ i : Fin 3,
      c i • binaryQuadraticPowerFamily W hW i = 0 := by
    simpa [c, q, Fin.sum_univ_three, binaryQuadraticPowerFamily] using hquad
  have hcZero := Fintype.linearIndependent_iff.mp
    (binaryQuadraticPowerFamily_linearIndependent W hW) c hcSum
  have ha₁ : a 1 = 0 := by
    simpa [c] using hcZero 2
  have hfEq : f 1 = a 0 • f 0 := by
    apply Subtype.ext
    have hq₀Val : (q 0).1 ≠ 0 := by
      intro hz
      exact LinearIndependent.ne_zero 0 hqLI (Subtype.ext hz)
    have hmul : (f 1).1 * (q 0).1 =
        ((a 0 • f 0 : Form d).1) * (q 0).1 := by
      simpa [ha₁, MvPolynomial.smul_eq_C_mul, mul_assoc] using haVal.symm
    exact mul_right_cancel₀ hq₀Val hmul
  let coeff : Fin 2 → ℝ := ![-a 0, 1]
  have hdSum : ∑ i : Fin 2, coeff i • f i = 0 := by
    simp [coeff, Fin.sum_univ_two, hfEq]
    module
  have hdZero := Fintype.linearIndependent_iff.mp hfLI coeff hdSum
  have : (1 : ℝ) = 0 := by simpa [coeff] using hdZero 1
  norm_num at this

/-- Multiplying a two-dimensional space of cubics by a two-dimensional
space of linear forms produces at least three independent quartics.  This
is the binary degree-`(3,1)` growth estimate used in the low-essential-rank
branch. -/
theorem finrank_submoduleProduct_cubics_linears_ge_three
    (W : Submodule ℝ (Form 1))
    (Q : Submodule ℝ (Form 3))
    (hW : Module.finrank ℝ W = 2)
    (hQ : Module.finrank ℝ Q = 2) :
    3 ≤ Module.finrank ℝ (submoduleProduct Q W) := by
  apply finrank_submoduleProduct_forms_linears_ge_three W Q hW
  omega

/-- Binary specialization of
`finrank_submoduleProduct_cubics_linears_ge_three`. -/
theorem finrank_submoduleProduct_binaryCubics_ge_three
    (W : Submodule ℝ (Form 1))
    (Q : Submodule ℝ (Form 3))
    (hW : Module.finrank ℝ W = 2)
    (hQ : Module.finrank ℝ Q = 2)
    (_hQle : Q ≤ binaryCubics W) :
    3 ≤ Module.finrank ℝ (submoduleProduct Q W) :=
  finrank_submoduleProduct_cubics_linears_ge_three W Q hW hQ

end TernarySextic
