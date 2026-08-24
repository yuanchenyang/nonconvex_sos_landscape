import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationExceptionalBranch

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! The dependent cofactor-normal chart.

If the right normal row is `c` times the nonzero left normal row, choose a
basis `k₀,k₁` of its kernel and a basis `n,x,y` of all ternary linear
forms.  The cofactor hyperplane then has the basis

`(k₀,0), (k₁,0), (-c n,n), (-c x,x), (-c y,y)`.

One left-row Koszul relation and two right-row Koszul relations have three
independent residue evaluations.  Thus dependent normal rows are an easy
row-zero branch and never reach the transverse exceptional calculation. -/

section ExplicitDependentChart

/-- Normalized cofactor columns when the right normal is `c` times the
left normal. -/
def dependentNormalChartCofactors
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    Fin 5 → Fin 2 → Form 1 :=
  ![![k₀, 0], ![k₁, 0], ![(-c) • n, n],
    ![(-c) • x, x], ![(-c) • y, y]]

def dependentNormalChartLeftSyzygy
    (k₀ k₁ : Form 1) : Fin 5 → Form 1 :=
  ![-k₁, k₀, 0, 0, 0]

def dependentNormalChartRightKernelSyzygy
    (n x : Form 1) : Fin 5 → Form 1 :=
  ![0, 0, -x, n, 0]

def dependentNormalChartRightTransverseSyzygy
    (x y : Form 1) : Fin 5 → Form 1 :=
  ![0, 0, 0, -y, x]

theorem dependentNormalChartCofactors_linearIndependent
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    LinearIndependent ℝ
      (dependentNormalChartCofactors c k₀ k₁ n x y) := by
  rw [Fintype.linearIndependent_iff] at hk hlin ⊢
  intro d hd i
  have hright := congrFun hd (1 : Fin 2)
  have hright' : ∑ j : Fin 3,
      (![d 2, d 3, d 4] j) • (![n, x, y] j) = 0 := by
    simpa [dependentNormalChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_three] using hright
  have hd₂ : d 2 = 0 := hlin (![d 2, d 3, d 4]) hright' 0
  have hd₃ : d 3 = 0 := hlin (![d 2, d 3, d 4]) hright' 1
  have hd₄ : d 4 = 0 := hlin (![d 2, d 3, d 4]) hright' 2
  have hleft := congrFun hd (0 : Fin 2)
  have hleft' : ∑ j : Fin 2,
      (![d 0, d 1] j) • (![k₀, k₁] j) = 0 := by
    simpa [dependentNormalChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_two, hd₂, hd₃, hd₄] using hleft
  have hd₀ : d 0 = 0 := hk (![d 0, d 1]) hleft' 0
  have hd₁ : d 1 = 0 := hk (![d 0, d 1]) hleft' 1
  fin_cases i
  · exact hd₀
  · exact hd₁
  · exact hd₂
  · exact hd₃
  · exact hd₄

theorem dependentNormalChartLeftSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartLeftSyzygy k₀ k₁) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartLeftSyzygy, Fin.sum_univ_five, formMul]
    ring
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartLeftSyzygy, Fin.sum_univ_five, formMul]

theorem dependentNormalChartRightKernelSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartRightKernelSyzygy n x) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartRightKernelSyzygy,
      Fin.sum_univ_five, formMul]
    ring_nf
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartRightKernelSyzygy,
      Fin.sum_univ_five, formMul]
    ring

theorem dependentNormalChartRightTransverseSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartRightTransverseSyzygy x y) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartRightTransverseSyzygy,
      Fin.sum_univ_five, formMul]
    ring_nf
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalChartCofactors,
      dependentNormalChartRightTransverseSyzygy,
      Fin.sum_univ_five, formMul]
    ring

def dependentNormalChartEvaluationFamily
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (k₀ k₁ n x y : Form 1) : Fin 3 → (Fin 5 → K) :=
  ![coordinatewiseFormOneEvaluation rho
      (dependentNormalChartLeftSyzygy k₀ k₁),
    coordinatewiseFormOneEvaluation rho
      (dependentNormalChartRightKernelSyzygy n x),
    coordinatewiseFormOneEvaluation rho
      (dependentNormalChartRightTransverseSyzygy x y)]

theorem dependentNormalChartEvaluationFamily_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (k₀ k₁ n x y : Form 1)
    (hkEval : rho k₀ ≠ 0 ∨ rho k₁ ≠ 0)
    (hxEval : rho x ≠ 0) :
    LinearIndependent K
      (dependentNormalChartEvaluationFamily rho k₀ k₁ n x y) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  have hd₁ : d 1 = 0 := by
    have hcoord := congrFun hd (2 : Fin 5)
    simp [Fin.sum_univ_three, dependentNormalChartEvaluationFamily,
      dependentNormalChartLeftSyzygy,
      dependentNormalChartRightKernelSyzygy,
      dependentNormalChartRightTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply] at hcoord
    exact hcoord.resolve_right hxEval
  have hd₂ : d 2 = 0 := by
    have hcoord := congrFun hd (4 : Fin 5)
    simp [Fin.sum_univ_three, dependentNormalChartEvaluationFamily,
      dependentNormalChartLeftSyzygy,
      dependentNormalChartRightKernelSyzygy,
      dependentNormalChartRightTransverseSyzygy,
      coordinatewiseFormOneEvaluation_apply, hd₁] at hcoord
    exact hcoord.resolve_right hxEval
  have hd₀ : d 0 = 0 := by
    rcases hkEval with hk₀ | hk₁
    · have hcoord := congrFun hd (1 : Fin 5)
      simp [Fin.sum_univ_three, dependentNormalChartEvaluationFamily,
        dependentNormalChartLeftSyzygy,
        dependentNormalChartRightKernelSyzygy,
        dependentNormalChartRightTransverseSyzygy,
        coordinatewiseFormOneEvaluation_apply, hd₁, hd₂] at hcoord
      exact hcoord.resolve_right hk₀
    · have hcoord := congrFun hd (0 : Fin 5)
      simp [Fin.sum_univ_three, dependentNormalChartEvaluationFamily,
        dependentNormalChartLeftSyzygy,
        dependentNormalChartRightKernelSyzygy,
        dependentNormalChartRightTransverseSyzygy,
        coordinatewiseFormOneEvaluation_apply, hd₁, hd₂] at hcoord
      exact hcoord.resolve_right hk₁
  fin_cases i
  · exact hd₀
  · exact hd₁
  · exact hd₂

/-- The dependent-normal chart columns lie in the original cofactor
hyperplane. -/
theorem dependentNormalChartCofactors_mem_cofactorKernel
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk₀ : cofactorLeftFunctional L k₀ = 0)
    (hk₁ : cofactorLeftFunctional L k₁ = 0)
    (hRight : cofactorRightFunctional L =
      c • cofactorLeftFunctional L) :
    ∀ i : Fin 5,
      dependentNormalChartCofactors c k₀ k₁ n x y i ∈
        LinearMap.ker L := by
  intro i
  rw [LinearMap.mem_ker, cofactorFunctional_eq_left_add_right]
  fin_cases i
  · simp [dependentNormalChartCofactors, hk₀]
  · simp [dependentNormalChartCofactors, hk₁]
  · simp [dependentNormalChartCofactors, hRight]
  · simp [dependentNormalChartCofactors, hRight]
  · simp [dependentNormalChartCofactors, hRight]

/-- Express the normalized dependent-normal chart in any five-column
basis of the same cofactor hyperplane. -/
theorem exists_dependentNormalChartCofactorChangeMatrix
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker L = Submodule.span ℝ (Set.range a))
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk₀ : cofactorLeftFunctional L k₀ = 0)
    (hk₁ : cofactorLeftFunctional L k₁ = 0)
    (hRight : cofactorRightFunctional L =
      c • cofactorLeftFunctional L) :
    ∃ D : Matrix (Fin 5) (Fin 5) ℝ,
      ∀ j : Fin 5,
        dependentNormalChartCofactors c k₀ k₁ n x y j =
          ∑ i : Fin 5, D j i • a i := by
  have hmem : ∀ j : Fin 5,
      dependentNormalChartCofactors c k₀ k₁ n x y j ∈
        Submodule.span ℝ (Set.range a) := by
    intro j
    rw [← hker]
    exact dependentNormalChartCofactors_mem_cofactorKernel
      L c k₀ k₁ n x y hk₀ hk₁ hRight j
  choose D hD using fun j : Fin 5 ↦
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hmem j)
  exact ⟨fun j i ↦ D j i, fun j ↦ (hD j).symm⟩

/-- Transport all three row-zero dependent-chart syzygies to an arbitrary
cofactor basis. -/
def transportedDependentNormalChartSyzygies
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (k₀ k₁ n x y : Form 1) : Fin 3 → (Fin 5 → Form 1) :=
  ![cofactorGeneratorChange D
      (dependentNormalChartLeftSyzygy k₀ k₁),
    cofactorGeneratorChange D
      (dependentNormalChartRightKernelSyzygy n x),
    cofactorGeneratorChange D
      (dependentNormalChartRightTransverseSyzygy x y)]

theorem coordinatewiseEvaluation_transportedDependentNormalChartSyzygy
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (k₀ k₁ n x y : Form 1) (j : Fin 3) :
    coordinatewiseFormOneEvaluation rho
        (transportedDependentNormalChartSyzygies
          D k₀ k₁ n x y j) =
      residueGeneratorChange D
        (dependentNormalChartEvaluationFamily rho k₀ k₁ n x y j) := by
  fin_cases j
  · change coordinatewiseFormOneEvaluation rho
        (cofactorGeneratorChange D
          (dependentNormalChartLeftSyzygy k₀ k₁)) =
      residueGeneratorChange D
        (coordinatewiseFormOneEvaluation rho
          (dependentNormalChartLeftSyzygy k₀ k₁))
    exact coordinatewiseEvaluation_cofactorGeneratorChange rho D
      (dependentNormalChartLeftSyzygy k₀ k₁)
  · change coordinatewiseFormOneEvaluation rho
        (cofactorGeneratorChange D
          (dependentNormalChartRightKernelSyzygy n x)) =
      residueGeneratorChange D
        (coordinatewiseFormOneEvaluation rho
          (dependentNormalChartRightKernelSyzygy n x))
    exact coordinatewiseEvaluation_cofactorGeneratorChange rho D
      (dependentNormalChartRightKernelSyzygy n x)
  · change coordinatewiseFormOneEvaluation rho
        (cofactorGeneratorChange D
          (dependentNormalChartRightTransverseSyzygy x y)) =
      residueGeneratorChange D
        (coordinatewiseFormOneEvaluation rho
          (dependentNormalChartRightTransverseSyzygy x y))
    exact coordinatewiseEvaluation_cofactorGeneratorChange rho D
      (dependentNormalChartRightTransverseSyzygy x y)

theorem transportedDependentNormalChartEvaluations_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hkEval : rho k₀ ≠ 0 ∨ rho k₁ ≠ 0)
    (hxEval : rho x ≠ 0)
    (hb : ∀ j : Fin 5,
      dependentNormalChartCofactors c k₀ k₁ n x y j =
        ∑ i : Fin 5, D j i • a i) :
    LinearIndependent K (fun j ↦
      coordinatewiseFormOneEvaluation rho
        (transportedDependentNormalChartSyzygies
          D k₀ k₁ n x y j)) := by
  have hD : LinearIndependent ℝ D :=
    cofactorChangeRows_linearIndependent a
      (dependentNormalChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
  have hDinj : Function.Injective
      (residueGeneratorChange (K := K) D) :=
    residueGeneratorChange_injective D hD
  have hchart : LinearIndependent K
      (dependentNormalChartEvaluationFamily rho k₀ k₁ n x y) :=
    dependentNormalChartEvaluationFamily_linearIndependent
      rho k₀ k₁ n x y hkEval hxEval
  have hmap := hchart.map'
    (residueGeneratorChange (K := K) D)
    ((LinearMap.ker_eq_bot).2 hDinj)
  have hfamily : (fun j ↦
      coordinatewiseFormOneEvaluation rho
        (transportedDependentNormalChartSyzygies
          D k₀ k₁ n x y j)) =
      (residueGeneratorChange D ∘
        dependentNormalChartEvaluationFamily rho k₀ k₁ n x y) := by
    funext j
    exact coordinatewiseEvaluation_transportedDependentNormalChartSyzygy
      rho D k₀ k₁ n x y j
  rw [hfamily]
  exact hmap

/-- The dependent-normal chart gives residue rank at least three using
only honest row-zero syzygies. -/
theorem three_le_finrank_rowSyzygySpan_of_dependentNormalChart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hkEval : rho k₀ ≠ 0 ∨ rho k₁ ≠ 0)
    (hxEval : rho x ≠ 0)
    (hb : ∀ j : Fin 5,
      dependentNormalChartCofactors c k₀ k₁ n x y j =
        ∑ i : Fin 5, D j i • a i) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (s : Fin 5 → Form 1))) := by
  let s := transportedDependentNormalChartSyzygies D k₀ k₁ n x y
  let v : Fin 3 → (Fin 5 → K) := fun j ↦
    coordinatewiseFormOneEvaluation rho (s j)
  let W : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho (z : Fin 5 → Form 1))
  have hvLI : LinearIndependent K v := by
    exact transportedDependentNormalChartEvaluations_linearIndependent
      rho a D c k₀ k₁ n x y hk hlin hkEval hxEval hb
  have hvLe : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    fin_cases j
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 0, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (dependentNormalChartLeftSyzygy k₀ k₁)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (dependentNormalChartCofactors c k₀ k₁ n x y) D hb,
            dependentNormalChartLeftSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 1, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (dependentNormalChartRightKernelSyzygy n x)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (dependentNormalChartCofactors c k₀ k₁ n x y) D hb,
            dependentNormalChartRightKernelSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 2, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (dependentNormalChartRightTransverseSyzygy x y)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (dependentNormalChartCofactors c k₀ k₁ n x y) D hb,
            dependentNormalChartRightTransverseSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
  have hvDim : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hvLI]
    simp
  change 3 ≤ Module.finrank K W
  calc
    3 = Module.finrank K (Submodule.span K (Set.range v)) := hvDim.symm
    _ ≤ Module.finrank K W := Submodule.finrank_mono hvLe

end ExplicitDependentChart

section DependentNormalStructure

/-- If a pair of functionals is dependent and the first one is nonzero,
the second is its scalar multiple. -/
theorem rightFunctional_eq_smul_of_pair_dependent
    (alpha beta : Form 1 →ₗ[ℝ] ℝ)
    (hAlpha : alpha ≠ 0)
    (hdep : ¬ LinearIndependent ℝ
      (![alpha, beta] : Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    ∃ c : ℝ, beta = c • alpha := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨d, hd, ⟨i, hi⟩⟩ := hdep
  have hd₁ : d 1 ≠ 0 := by
    intro hd₁
    have hd₀ : d 0 = 0 := by
      simpa [Fin.sum_univ_two, hd₁, hAlpha] using hd
    fin_cases i
    · exact hi hd₀
    · exact hi hd₁
  have hkerLe : LinearMap.ker alpha ≤ LinearMap.ker beta := by
    intro v hv
    rw [LinearMap.mem_ker]
    have hvRel := LinearMap.congr_fun hd v
    rw [LinearMap.mem_ker] at hv
    simp [Fin.sum_univ_two, hv, hd₁] at hvRel
    exact hvRel
  exact dual_eq_smul_of_ker_le_ker alpha beta hAlpha hkerLe

/-- Choose a real basis of the kernel of a nonzero functional. -/
theorem exists_basis_kernel_nonzero_functional
    (alpha : Form 1 →ₗ[ℝ] ℝ) (hAlpha : alpha ≠ 0) :
    ∃ k : Fin 2 → Form 1,
      LinearIndependent ℝ k ∧
      LinearMap.ker alpha = Submodule.span ℝ (Set.range k) ∧
      ∀ i : Fin 2, alpha (k i) = 0 := by
  have hdim : Module.finrank ℝ (LinearMap.ker alpha) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAlpha
    rw [finrank_form_one] at h
    omega
  let b : Module.Basis (Fin 2) ℝ (LinearMap.ker alpha) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker alpha) hdim
  let k : Fin 2 → Form 1 := fun i ↦ (b i).1
  have hk : LinearIndependent ℝ k :=
    b.linearIndependent.map' (LinearMap.ker alpha).subtype
      (Submodule.ker_subtype (LinearMap.ker alpha))
  have hspan : LinearMap.ker alpha =
      Submodule.span ℝ (Set.range k) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · rw [finrank_span_eq_card hk, hdim]
      simp
  refine ⟨k, hk, hspan, ?_⟩
  intro i
  exact LinearMap.mem_ker.mp (b i).2

/-- A two-dimensional functional kernel cannot be invisible under an
evaluation whose real kernel is only a line. -/
theorem kernelBasis_has_nonzero_evaluation
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ kernelGenerator)
    (k : Fin 2 → Form 1) (hk : LinearIndependent ℝ k) :
    rho (k 0) ≠ 0 ∨ rho (k 1) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hspanLe : Submodule.span ℝ (Set.range k) ≤ ℝ ∙ kernelGenerator := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [← hker]
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · exact hzero.1
    · exact hzero.2
  have hdim := Submodule.finrank_mono hspanLe
  rw [finrank_span_eq_card hk,
    finrank_span_singleton hkernelGenerator] at hdim
  simp at hdim

/-- A kernel line and lifts of `theta,1` form a basis of ternary linear
forms when `theta` is genuinely nonreal. -/
theorem linearIndependent_kernel_nonreal_lifts
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (n x y : Form 1) (hn : n ≠ 0)
    (theta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (hnEval : rho n = 0) (hxEval : rho x = theta) (hyEval : rho y = 1) :
    LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  have hEval := congrArg rho hd
  have heq : algebraMap ℝ K (d 1) * theta =
      algebraMap ℝ K (-d 2) := by
    have hsum : algebraMap ℝ K (d 1) * theta +
        algebraMap ℝ K (d 2) = 0 := by
      simpa [Fin.sum_univ_three, hnEval, hxEval, hyEval,
        Algebra.smul_def] using hEval
    simpa using eq_neg_of_add_eq_zero_left hsum
  obtain ⟨hd₁, hd₂neg⟩ :=
    real_mul_nonreal_eq_real_forces_zero htheta heq
  have hd₂ : d 2 = 0 := by simpa using hd₂neg
  have hd₀ : d 0 = 0 := by
    have hd' := hd
    simp [Fin.sum_univ_three, hd₁, hd₂] at hd'
    exact hd'.resolve_right hn
  fin_cases i
  · exact hd₀
  · exact hd₁
  · exact hd₂

/-- Dependent normal rows with a nonzero left component have residue rank
three by the explicit dependent-normal row-zero chart. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal_left
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ kernelGenerator)
    (hLeft : cofactorLeftFunctional L ≠ 0)
    (hdep : ¬ LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (s : Fin 5 → Form 1))) := by
  obtain ⟨c, hRight⟩ := rightFunctional_eq_smul_of_pair_dependent
    (cofactorLeftFunctional L) (cofactorRightFunctional L) hLeft hdep
  obtain ⟨k, hk, hkSpan, hkMem⟩ :=
    exists_basis_kernel_nonzero_functional (cofactorLeftFunctional L) hLeft
  obtain ⟨theta, htheta⟩ :=
    exists_not_mem_range_algebraMap_of_finrank_eq_two hK
  obtain ⟨x, hx⟩ := hrho theta
  obtain ⟨y, hy⟩ := hrho 1
  have hnEval : rho kernelGenerator = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self kernelGenerator
  have hlin : LinearIndependent ℝ
      (![kernelGenerator, x, y] : Fin 3 → Form 1) :=
    linearIndependent_kernel_nonreal_lifts rho kernelGenerator x y
      hkernelGenerator theta htheta hnEval hx hy
  have hkEval : rho (k 0) ≠ 0 ∨ rho (k 1) ≠ 0 :=
    kernelBasis_has_nonzero_evaluation rho kernelGenerator
      hkernelGenerator hker k hk
  have hthetaZero : theta ≠ 0 := by
    intro hzero
    apply htheta
    exact ⟨0, by simp [hzero]⟩
  have hxEval : rho x ≠ 0 := by simpa [hx] using hthetaZero
  obtain ⟨D, hD⟩ := exists_dependentNormalChartCofactorChangeMatrix
    a L hcofactorKernel c (k 0) (k 1) kernelGenerator x y
      (hkMem 0) (hkMem 1) hRight
  have hk' : LinearIndependent ℝ
      (![k 0, k 1] : Fin 2 → Form 1) := by
    have hfamily : (![k 0, k 1] : Fin 2 → Form 1) = k := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily]
    exact hk
  exact three_le_finrank_rowSyzygySpan_of_dependentNormalChart
    rho q a D c (k 0) (k 1) kernelGenerator x y hk' hlin
      hkEval hxEval hD

end DependentNormalStructure

section RightDependentNormalChart

/-- Row-swapped dependent-normal chart, used when the right normal is the
chosen nonzero component. -/
def dependentNormalRightChartCofactors
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    Fin 5 → Fin 2 → Form 1 :=
  ![![0, k₀], ![0, k₁], ![n, (-c) • n],
    ![x, (-c) • x], ![y, (-c) • y]]

theorem dependentNormalRightChartCofactors_linearIndependent
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    LinearIndependent ℝ
      (dependentNormalRightChartCofactors c k₀ k₁ n x y) := by
  rw [Fintype.linearIndependent_iff] at hk hlin ⊢
  intro d hd i
  have hleft := congrFun hd (0 : Fin 2)
  have hleft' : ∑ j : Fin 3,
      (![d 2, d 3, d 4] j) • (![n, x, y] j) = 0 := by
    simpa [dependentNormalRightChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_three] using hleft
  have hd₂ : d 2 = 0 := hlin (![d 2, d 3, d 4]) hleft' 0
  have hd₃ : d 3 = 0 := hlin (![d 2, d 3, d 4]) hleft' 1
  have hd₄ : d 4 = 0 := hlin (![d 2, d 3, d 4]) hleft' 2
  have hright := congrFun hd (1 : Fin 2)
  have hright' : ∑ j : Fin 2,
      (![d 0, d 1] j) • (![k₀, k₁] j) = 0 := by
    simpa [dependentNormalRightChartCofactors, Fin.sum_univ_five,
      Fin.sum_univ_two, hd₂, hd₃, hd₄] using hright
  have hd₀ : d 0 = 0 := hk (![d 0, d 1]) hright' 0
  have hd₁ : d 1 = 0 := hk (![d 0, d 1]) hright' 1
  fin_cases i
  · exact hd₀
  · exact hd₁
  · exact hd₂
  · exact hd₃
  · exact hd₄

theorem dependentNormalRightChartLeftSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalRightChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartLeftSyzygy k₀ k₁) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartLeftSyzygy, Fin.sum_univ_five, formMul]
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartLeftSyzygy, Fin.sum_univ_five, formMul]
    ring

theorem dependentNormalRightChartKernelSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalRightChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartRightKernelSyzygy n x) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartRightKernelSyzygy,
      Fin.sum_univ_five, formMul]
    ring
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartRightKernelSyzygy,
      Fin.sum_univ_five, formMul, MvPolynomial.smul_eq_C_mul]
    ring

theorem dependentNormalRightChartTransverseSyzygy_rows
    (c : ℝ) (k₀ k₁ n x y : Form 1) :
    quadraticCofactorRowMap
        (dependentNormalRightChartCofactors c k₀ k₁ n x y)
        (dependentNormalChartRightTransverseSyzygy x y) = 0 := by
  funext j
  fin_cases j
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartRightTransverseSyzygy,
      Fin.sum_univ_five, formMul]
    ring
  · apply Subtype.ext
    simp [quadraticCofactorRowMap, dependentNormalRightChartCofactors,
      dependentNormalChartRightTransverseSyzygy,
      Fin.sum_univ_five, formMul, MvPolynomial.smul_eq_C_mul]
    ring

theorem dependentNormalRightChartCofactors_mem_cofactorKernel
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk₀ : cofactorRightFunctional L k₀ = 0)
    (hk₁ : cofactorRightFunctional L k₁ = 0)
    (hLeft : cofactorLeftFunctional L =
      c • cofactorRightFunctional L) :
    ∀ i : Fin 5,
      dependentNormalRightChartCofactors c k₀ k₁ n x y i ∈
        LinearMap.ker L := by
  intro i
  rw [LinearMap.mem_ker, cofactorFunctional_eq_left_add_right]
  fin_cases i
  · simp [dependentNormalRightChartCofactors, hk₀]
  · simp [dependentNormalRightChartCofactors, hk₁]
  · simp [dependentNormalRightChartCofactors, hLeft]
  · simp [dependentNormalRightChartCofactors, hLeft]
  · simp [dependentNormalRightChartCofactors, hLeft]

theorem exists_dependentNormalRightChartCofactorChangeMatrix
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker L = Submodule.span ℝ (Set.range a))
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk₀ : cofactorRightFunctional L k₀ = 0)
    (hk₁ : cofactorRightFunctional L k₁ = 0)
    (hLeft : cofactorLeftFunctional L =
      c • cofactorRightFunctional L) :
    ∃ D : Matrix (Fin 5) (Fin 5) ℝ,
      ∀ j : Fin 5,
        dependentNormalRightChartCofactors c k₀ k₁ n x y j =
          ∑ i : Fin 5, D j i • a i := by
  have hmem : ∀ j : Fin 5,
      dependentNormalRightChartCofactors c k₀ k₁ n x y j ∈
        Submodule.span ℝ (Set.range a) := by
    intro j
    rw [← hker]
    exact dependentNormalRightChartCofactors_mem_cofactorKernel
      L c k₀ k₁ n x y hk₀ hk₁ hLeft j
  choose D hD using fun j : Fin 5 ↦
    (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hmem j)
  exact ⟨fun j i ↦ D j i, fun j ↦ (hD j).symm⟩

/-- The row-swapped dependent chart also has residue rank at least three. -/
theorem three_le_finrank_rowSyzygySpan_of_dependentNormalRightChart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hkEval : rho k₀ ≠ 0 ∨ rho k₁ ≠ 0)
    (hxEval : rho x ≠ 0)
    (hb : ∀ j : Fin 5,
      dependentNormalRightChartCofactors c k₀ k₁ n x y j =
        ∑ i : Fin 5, D j i • a i) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (z : Fin 5 → Form 1))) := by
  let s := transportedDependentNormalChartSyzygies D k₀ k₁ n x y
  have hD : LinearIndependent ℝ D :=
    cofactorChangeRows_linearIndependent a
      (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalRightChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
  have hDinj : Function.Injective
      (residueGeneratorChange (K := K) D) :=
    residueGeneratorChange_injective D hD
  have hchart : LinearIndependent K
      (dependentNormalChartEvaluationFamily rho k₀ k₁ n x y) :=
    dependentNormalChartEvaluationFamily_linearIndependent
      rho k₀ k₁ n x y hkEval hxEval
  have hmap := hchart.map'
    (residueGeneratorChange (K := K) D)
    ((LinearMap.ker_eq_bot).2 hDinj)
  have hsLI : LinearIndependent K (fun j ↦
      coordinatewiseFormOneEvaluation rho (s j)) := by
    have hfamily : (fun j ↦
        coordinatewiseFormOneEvaluation rho (s j)) =
        (residueGeneratorChange D ∘
          dependentNormalChartEvaluationFamily rho k₀ k₁ n x y) := by
      funext j
      exact coordinatewiseEvaluation_transportedDependentNormalChartSyzygy
        rho D k₀ k₁ n x y j
    rw [hfamily]
    exact hmap
  have hsRows : ∀ j : Fin 3,
      quadraticCofactorRowMap a (s j) = 0 := by
    intro j
    fin_cases j
    · change quadraticCofactorRowMap a
          (cofactorGeneratorChange D
            (dependentNormalChartLeftSyzygy k₀ k₁)) = 0
      rw [quadraticCofactorRowMap_cofactorGeneratorChange
        a (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb,
        dependentNormalRightChartLeftSyzygy_rows]
    · change quadraticCofactorRowMap a
          (cofactorGeneratorChange D
            (dependentNormalChartRightKernelSyzygy n x)) = 0
      rw [quadraticCofactorRowMap_cofactorGeneratorChange
        a (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb,
        dependentNormalRightChartKernelSyzygy_rows]
    · change quadraticCofactorRowMap a
          (cofactorGeneratorChange D
            (dependentNormalChartRightTransverseSyzygy x y)) = 0
      rw [quadraticCofactorRowMap_cofactorGeneratorChange
        a (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb,
        dependentNormalRightChartTransverseSyzygy_rows]
  exact three_le_finrank_rowSyzygySpan_of_rowZeroFamily
    rho q a s hsLI hsRows

/-- If the left normal vanishes and the right normal does not, the
row-swapped dependent chart gives residue rank three.  This is the only
right-normal case needed after splitting on whether the left component of
the cofactor functional vanishes. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal_right
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ kernelGenerator)
    (hLeftZero : cofactorLeftFunctional L = 0)
    (hRight : cofactorRightFunctional L ≠ 0) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (z : Fin 5 → Form 1))) := by
  obtain ⟨k, hk, _hkSpan, hkMem⟩ :=
    exists_basis_kernel_nonzero_functional
      (cofactorRightFunctional L) hRight
  obtain ⟨theta, htheta⟩ :=
    exists_not_mem_range_algebraMap_of_finrank_eq_two hK
  obtain ⟨x, hx⟩ := hrho theta
  obtain ⟨y, hy⟩ := hrho 1
  have hnEval : rho kernelGenerator = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self kernelGenerator
  have hlin : LinearIndependent ℝ
      (![kernelGenerator, x, y] : Fin 3 → Form 1) :=
    linearIndependent_kernel_nonreal_lifts rho kernelGenerator x y
      hkernelGenerator theta htheta hnEval hx hy
  have hkEval : rho (k 0) ≠ 0 ∨ rho (k 1) ≠ 0 :=
    kernelBasis_has_nonzero_evaluation rho kernelGenerator
      hkernelGenerator hker k hk
  have hthetaZero : theta ≠ 0 := by
    intro hzero
    apply htheta
    exact ⟨0, by simp [hzero]⟩
  have hxEval : rho x ≠ 0 := by simpa [hx] using hthetaZero
  have hLeft : cofactorLeftFunctional L =
      (0 : ℝ) • cofactorRightFunctional L := by
    simp [hLeftZero]
  obtain ⟨D, hD⟩ := exists_dependentNormalRightChartCofactorChangeMatrix
    a L hcofactorKernel 0 (k 0) (k 1) kernelGenerator x y
      (hkMem 0) (hkMem 1) hLeft
  have hk' : LinearIndependent ℝ
      (![k 0, k 1] : Fin 2 → Form 1) := by
    have hfamily : (![k 0, k 1] : Fin 2 → Form 1) = k := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily]
    exact hk
  exact three_le_finrank_rowSyzygySpan_of_dependentNormalRightChart
    rho q a D 0 (k 0) (k 1) kernelGenerator x y hk' hlin
      hkEval hxEval hD

end RightDependentNormalChart

section AllNormalConfigurations

/-- Dependent cofactor-normal rows always have residue rank at least
three, provided the full cofactor functional is nonzero. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hL : L ≠ 0)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker : LinearMap.ker rho = ℝ ∙ kernelGenerator)
    (hdep : ¬ LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (z : Fin 5 → Form 1))) := by
  by_cases hLeftZero : cofactorLeftFunctional L = 0
  · have hRight : cofactorRightFunctional L ≠ 0 := by
      intro hRightZero
      apply hL
      apply LinearMap.ext
      intro v
      calc
        L v = cofactorLeftFunctional L (v 0) +
            cofactorRightFunctional L (v 1) :=
          cofactorFunctional_eq_left_add_right L v
        _ = 0 := by rw [hLeftZero, hRightZero]; simp
        _ = (0 : (Fin 2 → Form 1) →ₗ[ℝ] ℝ) v := rfl
    exact three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal_right
      rho hrho hK q a L hcofactorKernel kernelGenerator
        hkernelGenerator hker hLeftZero hRight
  · exact three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal_left
      rho hrho hK q a L hcofactorKernel kernelGenerator
        hkernelGenerator hker hLeftZero hdep

/-- Every nonzero cofactor hyperplane has nonreal honest row--Koszul
residue rank at least three.  Independent normals use the exceptional
quadratic chart, while dependent normals use row-zero charts. -/
theorem three_le_finrank_coprimeRowSyzygySpan_of_nonzeroCofactorFunctional
    {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (rho₁ : Form 1 →ₗ[ℝ] K) (rho₂ : Form 2 →ₗ[ℝ] K)
    (hmul : ∀ f g : Form 1,
      rho₂ (formMul f g) = rho₁ f * rho₁ g)
    (hrho₁ : Function.Surjective rho₁)
    (hrho₂ : Function.Surjective rho₂)
    (hK : Module.finrank ℝ K = 2)
    (q : Fin 2 → Form 2)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q)
    (hqKer : ∀ j : Fin 2, q j ∈ LinearMap.ker rho₂)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hL : L ≠ 0)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (kernelGenerator : Form 1) (hkernelGenerator : kernelGenerator ≠ 0)
    (hker₁ : LinearMap.ker rho₁ = ℝ ∙ kernelGenerator) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho₁
          (z : Fin 5 → Form 1))) := by
  by_cases hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))
  · exact three_le_finrank_coprimeRowSyzygySpan_of_independentNormal
      rho₁ rho₂ hmul hrho₂ hK q hnoCommon hqKer a L
        hcofactorKernel kernelGenerator hkernelGenerator hker₁ hnormalLI
  · exact three_le_finrank_coprimeRowSyzygySpan_of_dependentNormal
      rho₁ hrho₁ hK q a L hL hcofactorKernel kernelGenerator
        hkernelGenerator hker₁ hnormalLI

end AllNormalConfigurations

end TernarySextic
