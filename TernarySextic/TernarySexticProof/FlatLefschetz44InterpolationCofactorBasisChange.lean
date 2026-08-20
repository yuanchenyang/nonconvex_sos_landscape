import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationExceptionalChart
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Transport of the explicit exceptional chart through a change of the
five cofactor generators.

If `b_k = ∑_i D_{ki} a_i`, a coefficient family for the `b`-columns is
transported to the `a`-columns by the transpose matrix

`t_i = ∑_k D_{ki} s_k`.

The quadratic rows are unchanged.  If the `b_k` are linearly independent,
the rows of `D` are linearly independent over `ℝ`, hence remain so after
base change to every residue field.  Consequently this transpose transport
also preserves linear independence of evaluated syzygies. -/

section GeneratorChange

/-- Transpose coefficient transport for cofactor generators. -/
def cofactorGeneratorChange
    (D : Matrix (Fin 5) (Fin 5) ℝ) :
    (Fin 5 → Form 1) →ₗ[ℝ] (Fin 5 → Form 1) where
  toFun s i := ∑ k : Fin 5, D k i • s k
  map_add' := by
    intro s t
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r s
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_smul,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [mul_comm]

@[simp] theorem cofactorGeneratorChange_apply
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (s : Fin 5 → Form 1) (i : Fin 5) :
    cofactorGeneratorChange D s i =
      ∑ k : Fin 5, D k i • s k := rfl

/-- The same transpose transport after extending the matrix entries from
`ℝ` to a residue field. -/
def residueGeneratorChange
    {K : Type*} [Field K] [Algebra ℝ K]
    (D : Matrix (Fin 5) (Fin 5) ℝ) :
    (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  ((D.transpose).map (algebraMap ℝ K)).mulVecLin

@[simp] theorem residueGeneratorChange_apply
    {K : Type*} [Field K] [Algebra ℝ K]
    (D : Matrix (Fin 5) (Fin 5) ℝ)
  (v : Fin 5 → K) (i : Fin 5) :
    residueGeneratorChange D v i =
      ∑ k : Fin 5, algebraMap ℝ K (D k i) * v k := by
  simp [residueGeneratorChange, Matrix.mulVec, dotProduct]

/-- Evaluation commutes with transpose coefficient transport. -/
theorem coordinatewiseEvaluation_cofactorGeneratorChange
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (s : Fin 5 → Form 1) :
    coordinatewiseFormOneEvaluation rho
        (cofactorGeneratorChange D s) =
      residueGeneratorChange D
        (coordinatewiseFormOneEvaluation rho s) := by
  funext i
  simp only [coordinatewiseFormOneEvaluation_apply,
    cofactorGeneratorChange_apply, map_sum, map_smul,
    residueGeneratorChange_apply, Algebra.smul_def]

/-- Replacing the cofactor columns by real linear combinations and
transporting the coefficient vector by the transpose leaves both
quadratic rows unchanged. -/
theorem quadraticCofactorRowMap_cofactorGeneratorChange
    (a b : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hb : ∀ k : Fin 5, b k = ∑ i : Fin 5, D k i • a i)
    (s : Fin 5 → Form 1) :
    quadraticCofactorRowMap a (cofactorGeneratorChange D s) =
      quadraticCofactorRowMap b s := by
  funext j
  change
    ∑ i : Fin 5, formMul (a i j) (∑ k : Fin 5, D k i • s k) =
      ∑ k : Fin 5, formMul (b k j) (s k)
  calc
    _ = ∑ i : Fin 5, ∑ k : Fin 5,
          D k i • formMul (a i j) (s k) := by
      apply Finset.sum_congr rfl
      intro i _hi
      change formMulLeft (a i j) (∑ k : Fin 5, D k i • s k) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [map_smul]
      rfl
    _ = ∑ k : Fin 5, ∑ i : Fin 5,
          D k i • formMul (a i j) (s k) := Finset.sum_comm
    _ = ∑ k : Fin 5,
          formMul (∑ i : Fin 5, D k i • a i j) (s k) := by
      apply Finset.sum_congr rfl
      intro k _hk
      change _ = formMulRight (s k) (∑ i : Fin 5, D k i • a i j)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [map_smul]
      rfl
    _ = ∑ k : Fin 5, formMul (b k j) (s k) := by
      apply Finset.sum_congr rfl
      intro k _hk
      have hbk := congrFun (hb k) j
      simpa only [Finset.sum_apply, Pi.smul_apply] using
        (congrArg (fun z : Form 1 ↦ formMul z (s k)) hbk).symm

/-- A coefficient matrix expressing a linearly independent family in
terms of another family has linearly independent rows. -/
theorem cofactorChangeRows_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : Fin 5 → V) (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hb : ∀ k : Fin 5, b k = ∑ i : Fin 5, D k i • a i)
    (hbLI : LinearIndependent ℝ b) :
    LinearIndependent ℝ D := by
  rw [Fintype.linearIndependent_iff] at hbLI ⊢
  intro c hc k
  apply hbLI c _ k
  calc
    ∑ r : Fin 5, c r • b r =
        ∑ r : Fin 5, c r • (∑ i : Fin 5, D r i • a i) := by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [hb r]
    _ = ∑ r : Fin 5, ∑ i : Fin 5,
          (c r * D r i) • a i := by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [smul_smul]
    _ = ∑ i : Fin 5, ∑ r : Fin 5,
          (c r * D r i) • a i := Finset.sum_comm
    _ = ∑ i : Fin 5, (∑ r : Fin 5, c r * D r i) • a i := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_smul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      have hi := congrFun hc i
      simpa only [Pi.zero_apply, zero_smul] using
        congrArg (fun z : ℝ ↦ z • a i) hi

/-- An independent real coefficient matrix remains injective after
transpose transport over every real residue field. -/
theorem residueGeneratorChange_injective
    {K : Type*} [Field K] [Algebra ℝ K]
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hD : LinearIndependent ℝ D) :
    Function.Injective (residueGeneratorChange (K := K) D) := by
  change Function.Injective
    (((D.transpose).map (algebraMap ℝ K)).mulVecLin)
  change Function.Injective
    (((D.transpose).map (algebraMap ℝ K)).mulVec)
  rw [Matrix.mulVec_injective_iff]
  have hbase : LinearIndependent K
      (fun k : Fin 5 ↦ algebraMap ℝ K ∘ D k) :=
    (linearIndependent_algebraMap_comp_iff (R := ℝ) (S := K)).2 hD
  simpa [Matrix.col_apply, Function.comp_def] using hbase

/-- Any three evaluated-independent honest row-zero syzygies give the
desired row--Koszul residue rank.  This small bridge is reused by the two
orientations of the dependent-normal chart. -/
theorem three_le_finrank_rowSyzygySpan_of_rowZeroFamily
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (s : Fin 3 → (Fin 5 → Form 1))
    (hsLI : LinearIndependent K (fun j ↦
      coordinatewiseFormOneEvaluation rho (s j)))
    (hsRows : ∀ j : Fin 3, quadraticCofactorRowMap a (s j) = 0) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun z :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (z : Fin 5 → Form 1))) := by
  let v : Fin 3 → (Fin 5 → K) := fun j ↦
    coordinatewiseFormOneEvaluation rho (s j)
  let W : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho (z : Fin 5 → Form 1))
  have hvLe : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
        (quadraticCofactorRowMap a) :=
      ⟨s j, by
        rw [Submodule.mem_comap, hsRows j]
        exact Submodule.zero_mem _⟩
    exact ⟨z, rfl⟩
  have hvDim : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hsLI]
    simp
  change 3 ≤ Module.finrank K W
  calc
    3 = Module.finrank K (Submodule.span K (Set.range v)) := hvDim.symm
    _ ≤ Module.finrank K W := Submodule.finrank_mono hvLe

end GeneratorChange

section ExceptionalChartTransport

/-- Transpose transport of the three row-zero chart syzygies. -/
def transportedExceptionalChartRowZeroSyzygies
    (D : Matrix (Fin 5) (Fin 5) ℝ) (n x y : Form 1) :
    Fin 3 → (Fin 5 → Form 1) :=
  ![cofactorGeneratorChange D (exceptionalChartLeftSyzygy n y),
    cofactorGeneratorChange D (exceptionalChartRightSyzygy n x),
    cofactorGeneratorChange D (exceptionalChartBridgeSyzygy n x y)]

/-- Away from the common-normal-kernel fiber, transpose transport
preserves independence of the three row-zero chart evaluations. -/
theorem transportedExceptionalChartRowZeroEvaluations_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (n x y : Form 1) (hn : rho n ≠ 0)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hb : ∀ k : Fin 5, exceptionalChartCofactors n x y k =
      ∑ i : Fin 5, D k i • a i) :
    LinearIndependent K (fun k ↦
      coordinatewiseFormOneEvaluation rho
        (transportedExceptionalChartRowZeroSyzygies D n x y k)) := by
  have hD : LinearIndependent ℝ D :=
    cofactorChangeRows_linearIndependent a
      (exceptionalChartCofactors n x y) D hb
      (exceptionalChartCofactors_linearIndependent n x y hlin)
  have hDinj : Function.Injective
      (residueGeneratorChange (K := K) D) :=
    residueGeneratorChange_injective D hD
  have hchart : LinearIndependent K
      (exceptionalChartRowZeroEvaluationFamily rho n x y) :=
    exceptionalChartRowZeroEvaluationFamily_linearIndependent rho n x y hn
  have hmap := hchart.map'
    (residueGeneratorChange (K := K) D)
    ((LinearMap.ker_eq_bot).2 hDinj)
  have hfamily : (fun k ↦
      coordinatewiseFormOneEvaluation rho
        (transportedExceptionalChartRowZeroSyzygies D n x y k)) =
      (residueGeneratorChange (K := K) D ∘
        exceptionalChartRowZeroEvaluationFamily rho n x y) := by
    funext k
    fin_cases k
    · change coordinatewiseFormOneEvaluation rho
          (cofactorGeneratorChange D (exceptionalChartLeftSyzygy n y)) =
        residueGeneratorChange D
          (coordinatewiseFormOneEvaluation rho
            (exceptionalChartLeftSyzygy n y))
      exact coordinatewiseEvaluation_cofactorGeneratorChange
        rho D (exceptionalChartLeftSyzygy n y)
    · change coordinatewiseFormOneEvaluation rho
          (cofactorGeneratorChange D (exceptionalChartRightSyzygy n x)) =
        residueGeneratorChange D
          (coordinatewiseFormOneEvaluation rho
            (exceptionalChartRightSyzygy n x))
      exact coordinatewiseEvaluation_cofactorGeneratorChange
        rho D (exceptionalChartRightSyzygy n x)
    · change coordinatewiseFormOneEvaluation rho
          (cofactorGeneratorChange D
            (exceptionalChartBridgeSyzygy n x y)) =
        residueGeneratorChange D
          (coordinatewiseFormOneEvaluation rho
            (exceptionalChartBridgeSyzygy n x y))
      exact coordinatewiseEvaluation_cofactorGeneratorChange
        rho D (exceptionalChartBridgeSyzygy n x y)
  rw [hfamily]
  exact hmap

/-- If the common normal-kernel coordinate is visible at the residue,
three honest row-zero syzygies already give the required residue rank. -/
theorem three_le_finrank_rowSyzygySpan_of_chartKernel_ne_zero
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (n x y : Form 1) (hn : rho n ≠ 0)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hb : ∀ k : Fin 5, exceptionalChartCofactors n x y k =
      ∑ i : Fin 5, D k i • a i) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (s : Fin 5 → Form 1))) := by
  let s := transportedExceptionalChartRowZeroSyzygies D n x y
  let v : Fin 3 → (Fin 5 → K) := fun k ↦
    coordinatewiseFormOneEvaluation rho (s k)
  let W : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho (z : Fin 5 → Form 1))
  have hvLI : LinearIndependent K v := by
    exact transportedExceptionalChartRowZeroEvaluations_linearIndependent
      rho a D n x y hn hlin hb
  have hvLe : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.subset_span
    fin_cases k
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 0, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartLeftSyzygy n y)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartLeftSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 1, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartRightSyzygy n x)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartRightSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 2, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartBridgeSyzygy n x y)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartBridgeSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
  have hvDim : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hvLI]
    simp
  change 3 ≤ Module.finrank K W
  calc
    3 = Module.finrank K (Submodule.span K (Set.range v)) := hvDim.symm
    _ ≤ Module.finrank K W := Submodule.finrank_mono hvLe

/-- The three actual coefficient vectors in the normalized exceptional
chart, before evaluation. -/
def exceptionalChartSyzygyFamily
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1) :
    Fin 3 → (Fin 5 → Form 1) :=
  ![exceptionalChartLeftSyzygy n y,
    exceptionalChartRightSyzygy n x,
    exceptionalChartTransverseSyzygy A B r₀ r₁ x y l₀ l₁]

/-- The explicit evaluated chart family is evaluation of the corresponding
actual coefficient vectors. -/
theorem exceptionalChartEvaluationFamily_eq
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1) :
    exceptionalChartEvaluationFamily rho A B r₀ r₁ n x y l₀ l₁ =
      fun k ↦ coordinatewiseFormOneEvaluation rho
        (exceptionalChartSyzygyFamily A B r₀ r₁ n x y l₀ l₁ k) := by
  funext k
  fin_cases k <;> rfl

/-- Transpose transport of the three normalized chart syzygies. -/
def transportedExceptionalChartSyzygies
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1) :
    Fin 3 → (Fin 5 → Form 1) :=
  fun k ↦ cofactorGeneratorChange D
    (exceptionalChartSyzygyFamily A B r₀ r₁ n x y l₀ l₁ k)

/-- The three exceptional-chart evaluations remain independent after a
change to any cofactor generating family which spans the chart basis. -/
theorem transportedExceptionalChartEvaluations_linearIndependent
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (theta eta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (heta : eta ≠ 0)
    (hn : rho n = 0) (hx : rho x = theta * eta) (hy : rho y = eta)
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hb : ∀ k : Fin 5, exceptionalChartCofactors n x y k =
      ∑ i : Fin 5, D k i • a i) :
    LinearIndependent K (fun k ↦
      coordinatewiseFormOneEvaluation rho
        (transportedExceptionalChartSyzygies D
          A B r₀ r₁ n x y l₀ l₁ k)) := by
  have hD : LinearIndependent ℝ D :=
    cofactorChangeRows_linearIndependent a
      (exceptionalChartCofactors n x y) D hb
      (exceptionalChartCofactors_linearIndependent n x y hlin)
  have hDinj : Function.Injective
      (residueGeneratorChange (K := K) D) :=
    residueGeneratorChange_injective D hD
  have hchart : LinearIndependent K
      (exceptionalChartEvaluationFamily rho
        A B r₀ r₁ n x y l₀ l₁) :=
    exceptionalChartEvaluationFamily_scaled_linearIndependent
      rho A B r₀ r₁ n x y l₀ l₁ theta eta htheta heta hn hx hy hr
  have hmap := hchart.map'
    (residueGeneratorChange (K := K) D)
    ((LinearMap.ker_eq_bot).2 hDinj)
  rw [exceptionalChartEvaluationFamily_eq] at hmap
  simpa only [Function.comp_apply, transportedExceptionalChartSyzygies,
    coordinatewiseEvaluation_cofactorGeneratorChange] using hmap

/-- A chart basis inside the span of arbitrary cofactor columns supplies
three independent honest row--Koszul residue vectors. -/
theorem three_le_finrank_rowSyzygySpan_of_exceptionalChartBasis
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (A B r₀ r₁ : ℝ) (n x y : Form 1) (l₀ l₁ : Form 1)
    (theta eta : K) (htheta : theta ∉ Set.range (algebraMap ℝ K))
    (heta : eta ≠ 0)
    (hn : rho n = 0) (hx : rho x = theta * eta) (hy : rho y = eta)
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hb : ∀ k : Fin 5, exceptionalChartCofactors n x y k =
      ∑ i : Fin 5, D k i • a i)
    (hq₀ : q 0 = r₀ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₀)
    (hq₁ : q 1 = r₁ • exceptionalChartBinaryQuadric A B x y +
      formMul n l₁) :
    3 ≤ Module.finrank K
      (Submodule.span K (Set.range fun s :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (s : Fin 5 → Form 1))) := by
  let s := transportedExceptionalChartSyzygies D
    A B r₀ r₁ n x y l₀ l₁
  let v : Fin 3 → (Fin 5 → K) := fun k ↦
    coordinatewiseFormOneEvaluation rho (s k)
  let W : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho (z : Fin 5 → Form 1))
  have hvLI : LinearIndependent K v := by
    exact transportedExceptionalChartEvaluations_linearIndependent
      rho a D A B r₀ r₁ n x y l₀ l₁ theta eta htheta heta
        hn hx hy hr hlin hb
  have hvLe : Submodule.span K (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.subset_span
    fin_cases k
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 0, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartLeftSyzygy n y)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartLeftSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 1, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartRightSyzygy n x)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartRightSyzygy_rows]
          exact Submodule.zero_mem _⟩
      exact ⟨z, rfl⟩
    · let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) :=
        ⟨s 2, by
          rw [Submodule.mem_comap]
          change quadraticCofactorRowMap a
              (cofactorGeneratorChange D
                (exceptionalChartTransverseSyzygy
                  A B r₀ r₁ x y l₀ l₁)) ∈ _
          rw [quadraticCofactorRowMap_cofactorGeneratorChange
            a (exceptionalChartCofactors n x y) D hb,
            exceptionalChartTransverseSyzygy_rows
              q A B r₀ r₁ n x y l₀ l₁ hq₀ hq₁]
          exact Submodule.mem_span_singleton_self _⟩
      exact ⟨z, rfl⟩
  have hvDim : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hvLI]
    simp
  change 3 ≤ Module.finrank K W
  calc
    3 = Module.finrank K (Submodule.span K (Set.range v)) := hvDim.symm
    _ ≤ Module.finrank K W := Submodule.finrank_mono hvLe

end ExceptionalChartTransport

end TernarySextic
