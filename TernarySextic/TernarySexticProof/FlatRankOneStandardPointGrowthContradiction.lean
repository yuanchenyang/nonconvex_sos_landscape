import TernarySextic.TernarySexticProof.FlatRankOneStandardPointPersistence
import TernarySextic.TernarySexticProof.FlatRankOneStandardPointObstructionProduct
import TernarySextic.TernarySexticProof.FlatRankOneStandardPointVisibleGrowth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The standard-point growth contradiction

If the cubic-coefficient obstruction had rank five, lower-degree exact
relations could be padded by powers of the hidden coordinate, so the linear-
and quadratic-coefficient obstructions would also have rank five.  Exact
product-fiber identities and visible-shadow growth then force degree-six
product dimension at least thirty, contradicting `finrank (Form 6) = 28`. -/

/-- Coordinatewise standard-point evaluation in an arbitrary tagged degree. -/
def standardPointEvaluationVectorDegree (d : ℕ) :
    (Fin 5 → Form d) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun c i := standardPointEvaluation d (c i)
  map_add' := by
    intro c e
    funext i
    simp
  map_smul' := by
    intro r c
    funext i
    simp

@[simp] theorem standardPointEvaluationVectorDegree_apply
    (d : ℕ) (c : Fin 5 → Form d) (i : Fin 5) :
    standardPointEvaluationVectorDegree d c i =
      standardPointEvaluation d (c i) := rfl

theorem standardPointEvaluationVectorDegree_surjective (d : ℕ) :
    Function.Surjective (standardPointEvaluationVectorDegree d) := by
  intro a
  choose c hc using fun i : Fin 5 ↦
    standardPointEvaluation_surjective d (a i)
  refine ⟨c, ?_⟩
  funext i
  exact hc i

theorem finrank_range_standardPointEvaluationVectorDegree_eq_five
    (d : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (standardPointEvaluationVectorDegree d)) = 5 := by
  rw [LinearMap.range_eq_top.mpr
      (standardPointEvaluationVectorDegree_surjective d),
    finrank_top, Module.finrank_pi_fintype]
  norm_num

theorem ker_standardPointEvaluationVectorDegree_eq_pi (d : ℕ) :
    LinearMap.ker (standardPointEvaluationVectorDegree d) =
      Submodule.pi Set.univ
        (fun _ : Fin 5 ↦ LinearMap.ker (standardPointEvaluation d)) := by
  ext c
  constructor
  · intro hc i _hi
    rw [LinearMap.mem_ker] at hc
    exact LinearMap.mem_ker.mpr (congrFun hc i)
  · intro hc
    rw [LinearMap.mem_ker]
    funext i
    exact LinearMap.mem_ker.mp (hc i (Set.mem_univ i))

theorem map_standardPointCoefficientKernelDegree_eq_product
    {d : ℕ} (q : Fin 5 → Form 3) :
    (LinearMap.ker (standardPointEvaluationVectorDegree d)).map
        (indexedFormMulMap (b := d) q) =
      submoduleProduct (Submodule.span ℝ (Set.range q))
        (LinearMap.ker (standardPointEvaluation d)) := by
  rw [ker_standardPointEvaluationVectorDegree_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct q
    (LinearMap.ker (standardPointEvaluation d))

theorem range_indexedFormMulMap_degree_eq_product
    {d : ℕ} (q : Fin 5 → Form 3) :
    LinearMap.range (indexedFormMulMap (b := d) q) =
      submoduleProduct (Submodule.span ℝ (Set.range q))
        (⊤ : Submodule ℝ (Form d)) := by
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  simp only [Submodule.pi_top, Submodule.map_top]

theorem finrank_standardPointObstructionDegree_add_pointProduct_eq_fullProduct
    {d : ℕ} (q : Fin 5 → Form 3) :
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := d) q)
            (standardPointEvaluationVectorDegree d))) +
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (LinearMap.ker (standardPointEvaluation d))) =
      Module.finrank ℝ
        (submoduleProduct (Submodule.span ℝ (Set.range q))
          (⊤ : Submodule ℝ (Form d))) := by
  have h := finrank_obstruction_add_finrank_map_ker_eq_finrank_range
    (indexedFormMulMap (b := d) q)
    (standardPointEvaluationVectorDegree d)
  have hpoint := congrArg
    (fun N : Submodule ℝ (Form (3 + d)) ↦ Module.finrank ℝ N)
    (map_standardPointCoefficientKernelDegree_eq_product (d := d) q)
  have hfull := congrArg
    (fun N : Submodule ℝ (Form (3 + d)) ↦ Module.finrank ℝ N)
    (range_indexedFormMulMap_degree_eq_product (d := d) q)
  change Module.finrank ℝ
      ((LinearMap.ker (standardPointEvaluationVectorDegree d)).map
        (indexedFormMulMap (b := d) q)) =
    Module.finrank ℝ
      (submoduleProduct (Submodule.span ℝ (Set.range q))
        (LinearMap.ker (standardPointEvaluation d))) at hpoint
  change Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := d) q)) =
    Module.finrank ℝ
      (submoduleProduct (Submodule.span ℝ (Set.range q))
        (⊤ : Submodule ℝ (Form d))) at hfull
  omega

/-- The hidden-coordinate square, represented by the constant polynomial. -/
def growthUnitQuadratic : Form 2 := ⟨1, by simp⟩

@[simp] theorem standardPointEvaluation_growthUnitQuadratic :
    standardPointEvaluation 2 growthUnitQuadratic = 1 := by
  simp [standardPointEvaluation, growthUnitQuadratic]

/-- Pad a point-visible linear-coefficient syzygy to coefficient degree
three without changing its value at the standard point. -/
theorem exists_cubicSyzygy_of_linearSyzygy
    (q : Fin 5 → Form 3)
    (h : ∃ c : Fin 5 → Form 1,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVectorDegree 1 c ≠ 0) :
    ∃ c : Fin 5 → Form 3,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVector c ≠ 0 := by
  obtain ⟨c₁, hc₁, hc₁Eval⟩ := h
  let c₃ : Fin 5 → Form 3 :=
    fun i ↦ formMul (c₁ i) growthUnitQuadratic
  refine ⟨c₃, ?_, ?_⟩
  · change ∑ i : Fin 5,
      formMul (q i) (formMul (c₁ i) growthUnitQuadratic) = 0
    calc
      (∑ i : Fin 5,
          formMul (q i) (formMul (c₁ i) growthUnitQuadratic)) =
          ∑ i : Fin 5,
            formMul (formMul (q i) (c₁ i)) growthUnitQuadratic := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply Subtype.ext
        exact (formMul_assoc _ _ _).symm
      _ = formMul (indexedFormMulMap q c₁) growthUnitQuadratic := by
        change (∑ i : Fin 5,
            (formMulRight (a := 4) growthUnitQuadratic)
              (formMul (q i) (c₁ i))) =
          (formMulRight (a := 4) growthUnitQuadratic)
            (∑ i : Fin 5, formMul (q i) (c₁ i))
        rw [map_sum]
      _ = 0 := by rw [hc₁]; simp
  · intro hc₃Eval
    apply hc₁Eval
    funext i
    have hi := congrFun hc₃Eval i
    change standardPointEvaluation 3 (c₃ i) = 0 at hi
    change standardPointEvaluation (1 + 2)
      (formMul (c₁ i) growthUnitQuadratic) = 0 at hi
    rw [standardPointEvaluation_formMul,
      standardPointEvaluation_growthUnitQuadratic, mul_one] at hi
    exact hi

/-- Pad a point-visible quadratic-coefficient syzygy by the hidden linear
coordinate. -/
theorem exists_cubicSyzygy_of_quadraticSyzygy
    (q : Fin 5 → Form 3)
    (h : ∃ c : Fin 5 → Form 2,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVectorDegree 2 c ≠ 0) :
    ∃ c : Fin 5 → Form 3,
      indexedFormMulMap q c = 0 ∧
        standardPointEvaluationVector c ≠ 0 := by
  obtain ⟨c₂, hc₂, hc₂Eval⟩ := h
  let c₃ : Fin 5 → Form 3 :=
    fun i ↦ formMul (c₂ i) homogenizingLinearForm
  refine ⟨c₃, ?_, ?_⟩
  · change ∑ i : Fin 5,
      formMul (q i) (formMul (c₂ i) homogenizingLinearForm) = 0
    calc
      (∑ i : Fin 5,
          formMul (q i) (formMul (c₂ i) homogenizingLinearForm)) =
          ∑ i : Fin 5,
            formMul (formMul (q i) (c₂ i)) homogenizingLinearForm := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply Subtype.ext
        exact (formMul_assoc _ _ _).symm
      _ = formMul (indexedFormMulMap q c₂) homogenizingLinearForm := by
        change (∑ i : Fin 5,
            (formMulRight (a := 5) homogenizingLinearForm)
              (formMul (q i) (c₂ i))) =
          (formMulRight (a := 5) homogenizingLinearForm)
            (∑ i : Fin 5, formMul (q i) (c₂ i))
        rw [map_sum]
      _ = 0 := by rw [hc₂]; simp
  · intro hc₃Eval
    apply hc₂Eval
    funext i
    have hi := congrFun hc₃Eval i
    change standardPointEvaluation 3 (c₃ i) = 0 at hi
    change standardPointEvaluation (2 + 1)
      (formMul (c₂ i) homogenizingLinearForm) = 0 at hi
    rw [standardPointEvaluation_formMul,
      standardPointEvaluation_homogenizingLinearForm, mul_one] at hi
    exact hi

/-- Maximal cubic obstruction forces the linear-coefficient obstruction to
remain maximal. -/
theorem finrank_linearObstruction_eq_five_of_cubicObstruction_eq_five
    (q : Fin 5 → Form 3)
    (hthree : Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 3) q)
          standardPointEvaluationVector)) = 5) :
    Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 1) q)
          (standardPointEvaluationVectorDegree 1))) = 5 := by
  let O₁ := rangeKernelEvaluationObstruction
    (indexedFormMulMap (b := 1) q)
    (standardPointEvaluationVectorDegree 1)
  have hle := LinearMap.finrank_range_le O₁
  have hleFive : Module.finrank ℝ (LinearMap.range O₁) ≤ 5 := by
    simpa [O₁, finrank_range_standardPointEvaluationVectorDegree_eq_five]
      using hle
  have hnotFour : ¬ Module.finrank ℝ (LinearMap.range O₁) ≤ 4 := by
    intro hfour
    have hlt : Module.finrank ℝ (LinearMap.range O₁) <
        Module.finrank ℝ
          (LinearMap.range (standardPointEvaluationVectorDegree 1)) := by
      calc
        Module.finrank ℝ (LinearMap.range O₁) ≤ 4 := hfour
        _ < 5 := by omega
        _ = Module.finrank ℝ
            (LinearMap.range (standardPointEvaluationVectorDegree 1)) :=
          (finrank_range_standardPointEvaluationVectorDegree_eq_five 1).symm
    obtain ⟨c, hc, hcEval⟩ :=
      exists_ker_with_nonzero_evaluation_of_obstruction_range_finrank_lt
        (indexedFormMulMap (b := 1) q)
        (standardPointEvaluationVectorDegree 1) (by
          simpa [O₁] using hlt)
    have hcubic := exists_cubicSyzygy_of_linearSyzygy q
      ⟨c, hc, hcEval⟩
    have hthreeLe :=
      (standardPoint_obstruction_range_finrank_le_four_iff q).2 hcubic
    omega
  have hgeFive : 5 ≤ Module.finrank ℝ (LinearMap.range O₁) := by
    exact Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hnotFour)
  exact Nat.le_antisymm hleFive hgeFive

/-- Maximal cubic obstruction also forces the quadratic-coefficient
obstruction to remain maximal. -/
theorem finrank_quadraticObstruction_eq_five_of_cubicObstruction_eq_five
    (q : Fin 5 → Form 3)
    (hthree : Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 3) q)
          standardPointEvaluationVector)) = 5) :
    Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 2) q)
          (standardPointEvaluationVectorDegree 2))) = 5 := by
  let O₂ := rangeKernelEvaluationObstruction
    (indexedFormMulMap (b := 2) q)
    (standardPointEvaluationVectorDegree 2)
  have hle := LinearMap.finrank_range_le O₂
  have hleFive : Module.finrank ℝ (LinearMap.range O₂) ≤ 5 := by
    simpa [O₂, finrank_range_standardPointEvaluationVectorDegree_eq_five]
      using hle
  have hnotFour : ¬ Module.finrank ℝ (LinearMap.range O₂) ≤ 4 := by
    intro hfour
    have hlt : Module.finrank ℝ (LinearMap.range O₂) <
        Module.finrank ℝ
          (LinearMap.range (standardPointEvaluationVectorDegree 2)) := by
      calc
        Module.finrank ℝ (LinearMap.range O₂) ≤ 4 := hfour
        _ < 5 := by omega
        _ = Module.finrank ℝ
            (LinearMap.range (standardPointEvaluationVectorDegree 2)) :=
          (finrank_range_standardPointEvaluationVectorDegree_eq_five 2).symm
    obtain ⟨c, hc, hcEval⟩ :=
      exists_ker_with_nonzero_evaluation_of_obstruction_range_finrank_lt
        (indexedFormMulMap (b := 2) q)
        (standardPointEvaluationVectorDegree 2) (by
          simpa [O₂] using hlt)
    have hcubic := exists_cubicSyzygy_of_quadraticSyzygy q
      ⟨c, hc, hcEval⟩
    have hthreeLe :=
      (standardPoint_obstruction_range_finrank_le_four_iff q).2 hcubic
    omega
  have hgeFive : 5 ≤ Module.finrank ℝ (LinearMap.range O₂) := by
    exact Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hnotFour)
  exact Nat.le_antisymm hleFive hgeFive

/-- Multiplying a full product by a visible linear form lands in the next
point-coefficient product. -/
theorem standardPoint_nestedFullProduct_visible_le_pointProduct
    {d : ℕ} (U : Submodule ℝ (Form 3)) :
    submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form d)))
        (LinearMap.ker (standardPointEvaluation 1)) ≤
      submoduleProduct U
        (LinearMap.ker (standardPointEvaluation (d + 1))) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  let P := submoduleProduct U
    (LinearMap.ker (standardPointEvaluation (d + 1)))
  refine Submodule.span_induction
    (p := fun f _hf ↦ formMul f (x.2 : Form 1) ∈ P)
    ?_ ?_ ?_ ?_ x.1.2
  · rintro _ ⟨y, rfl⟩
    have hcoeff : formMul (y.2 : Form d) (x.2 : Form 1) ∈
        LinearMap.ker (standardPointEvaluation (d + 1)) := by
      rw [LinearMap.mem_ker]
      change standardPointEvaluation (d + 1)
        (formMul (y.2 : Form d) (x.2 : Form 1)) = 0
      rw [standardPointEvaluation_formMul,
        LinearMap.mem_ker.mp x.2.2, mul_zero]
    have hmem := formMul_mem_submoduleProduct y.1.2 hcoeff
    have heq :
        formMul (formMul (y.1 : Form 3) (y.2 : Form d))
            (x.2 : Form 1) =
          formMul (y.1 : Form 3)
            (formMul (y.2 : Form d) (x.2 : Form 1)) := by
      apply Subtype.ext
      simp [formMul, mul_assoc]
    rw [heq]
    exact hmem
  · simp [P]
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_left]
    exact P.add_mem hfmem hgmem
  · intro r f _hf hfmem
    rw [formMul_smul_left]
    exact P.smul_mem r hfmem

theorem standardPoint_fullProduct_one_visible_le_pointProduct_two
    (U : Submodule ℝ (Form 3)) :
    submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form 1)))
        (LinearMap.ker (standardPointEvaluation 1)) ≤
      submoduleProduct U (LinearMap.ker (standardPointEvaluation 2)) :=
  standardPoint_nestedFullProduct_visible_le_pointProduct (d := 1) U

theorem standardPoint_fullProduct_two_visible_le_pointProduct_three
    (U : Submodule ℝ (Form 3)) :
    submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form 2)))
        (LinearMap.ker (standardPointEvaluation 1)) ≤
      submoduleProduct U (LinearMap.ker (standardPointEvaluation 3)) :=
  standardPoint_nestedFullProduct_visible_le_pointProduct (d := 2) U

/-- Five independent cubics can never have a rank-five standard-point
cubic-coefficient obstruction. -/
theorem standardPointCubicObstruction_finrank_ne_five
    (q : Fin 5 → Form 3) (hqLI : LinearIndependent ℝ q) :
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3) q)
            standardPointEvaluationVector)) ≠ 5 := by
  intro hthree
  let U := Submodule.span ℝ (Set.range q)
  let P₁ := submoduleProduct U
    (LinearMap.ker (standardPointEvaluation 1))
  let A₁ := submoduleProduct U (⊤ : Submodule ℝ (Form 1))
  let P₂ := submoduleProduct U
    (LinearMap.ker (standardPointEvaluation 2))
  let A₂ := submoduleProduct U (⊤ : Submodule ℝ (Form 2))
  let P₃ := submoduleProduct U
    (LinearMap.ker (standardPointEvaluation 3))
  let A₃ := submoduleProduct U (⊤ : Submodule ℝ (Form 3))
  have hU : Module.finrank ℝ U = 5 := by
    dsimp only [U]
    rw [finrank_span_eq_card hqLI]
    norm_num
  have hO₁ :=
    finrank_linearObstruction_eq_five_of_cubicObstruction_eq_five q hthree
  have hO₂ :=
    finrank_quadraticObstruction_eq_five_of_cubicObstruction_eq_five q hthree
  have hdim₁ :=
    finrank_standardPointObstructionDegree_add_pointProduct_eq_fullProduct
      (d := 1) q
  have hdim₂ :=
    finrank_standardPointObstructionDegree_add_pointProduct_eq_fullProduct
      (d := 2) q
  have hdim₃ :=
    finrank_standardPointObstruction_add_pointProduct_eq_fullProduct q
  change Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 1) q)
          (standardPointEvaluationVectorDegree 1))) +
      Module.finrank ℝ P₁ = Module.finrank ℝ A₁ at hdim₁
  change Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 2) q)
          (standardPointEvaluationVectorDegree 2))) +
      Module.finrank ℝ P₂ = Module.finrank ℝ A₂ at hdim₂
  change Module.finrank ℝ
      (LinearMap.range
        (rangeKernelEvaluationObstruction
          (indexedFormMulMap (b := 3) q)
          standardPointEvaluationVector)) +
      Module.finrank ℝ P₃ = Module.finrank ℝ A₃ at hdim₃
  have hP₁ : 7 ≤ Module.finrank ℝ P₁ := by
    apply finrank_standardPointVisibleProduct_degree_three_ge_seven
    simpa [U] using hU.ge
  have hA₁ : 12 ≤ Module.finrank ℝ A₁ := by omega
  have hvisible₂ : 15 ≤ Module.finrank ℝ
      (submoduleProduct A₁
        (LinearMap.ker (standardPointEvaluation 1))) :=
    finrank_standardPointVisibleProduct_degree_four_ge_fifteen A₁ hA₁
  have hinclusion₂ : submoduleProduct A₁
      (LinearMap.ker (standardPointEvaluation 1)) ≤ P₂ := by
    simpa [A₁, P₂, U] using
      standardPoint_fullProduct_one_visible_le_pointProduct_two U
  have hP₂ : 15 ≤ Module.finrank ℝ P₂ :=
    hvisible₂.trans (Submodule.finrank_mono hinclusion₂)
  have hA₂ : 20 ≤ Module.finrank ℝ A₂ := by omega
  have hvisible₃ : 25 ≤ Module.finrank ℝ
      (submoduleProduct A₂
        (LinearMap.ker (standardPointEvaluation 1))) :=
    finrank_standardPointVisibleProduct_degree_five_ge_twentyFive A₂ hA₂
  have hinclusion₃ : submoduleProduct A₂
      (LinearMap.ker (standardPointEvaluation 1)) ≤ P₃ := by
    simpa [A₂, P₃, U] using
      standardPoint_fullProduct_two_visible_le_pointProduct_three U
  have hP₃ : 25 ≤ Module.finrank ℝ P₃ :=
    hvisible₃.trans (Submodule.finrank_mono hinclusion₃)
  have hA₃ : 30 ≤ Module.finrank ℝ A₃ := by omega
  have hA₃Upper := A₃.finrank_le
  have hsix : Module.finrank ℝ (Form (3 + 3)) = 28 := by
    simpa using finrank_form_six
  rw [hsix] at hA₃Upper
  omega

/-- Unconditional sharp bound on the standard-point obstruction for five
independent cubics. -/
theorem standardPointCubicObstruction_finrank_le_four
    (q : Fin 5 → Form 3) (hqLI : LinearIndependent ℝ q) :
    Module.finrank ℝ
        (LinearMap.range
          (rangeKernelEvaluationObstruction
            (indexedFormMulMap (b := 3) q)
            standardPointEvaluationVector)) ≤ 4 := by
  let O := rangeKernelEvaluationObstruction
    (indexedFormMulMap (b := 3) q) standardPointEvaluationVector
  have hle := LinearMap.finrank_range_le O
  have hleFive : Module.finrank ℝ (LinearMap.range O) ≤ 5 := by
    simpa [O, finrank_range_standardPointEvaluationVector_eq_five] using hle
  have hneFive : Module.finrank ℝ (LinearMap.range O) ≠ 5 := by
    simpa [O] using standardPointCubicObstruction_finrank_ne_five q hqLI
  change Module.finrank ℝ (LinearMap.range O) ≤ 4
  omega

/-- The point-local obstruction persistence input is therefore true without
any additional Hilbert-function or saturation hypothesis. -/
theorem standardPointCubicObstructionPersistence :
    HasStandardPointCubicObstructionPersistence := by
  intro q hqLI _hqZero hfive
  have hle := standardPointCubicObstruction_finrank_le_four q hqLI
  omega

end TernarySextic
