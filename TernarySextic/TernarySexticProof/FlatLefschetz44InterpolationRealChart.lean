import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationDependentNormalChart
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Nonvanishing at real residue fibers.

For the sharp residue criterion, a one-dimensional real residue field only
requires one nonzero evaluated honest syzygy.  The explicit cofactor charts
make this elementary: their row-zero Koszul vectors collectively contain a
basis `n,x,y` of ternary linear forms, so an onto evaluation cannot kill all
of them. -/

/-- A nonzero evaluated row-zero relation remains nonzero after transport
from an independent cofactor basis, and witnesses that the honest
row--Koszul residue span is nontrivial. -/
theorem rowSyzygySpan_ne_bot_of_transportedRowZero
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a b : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (hb : ∀ k : Fin 5, b k = ∑ i : Fin 5, D k i • a i)
    (hbLI : LinearIndependent ℝ b)
    (s : Fin 5 → Form 1)
    (hsRows : quadraticCofactorRowMap b s = 0)
    (hsEval : coordinatewiseFormOneEvaluation rho s ≠ 0) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  let t := cofactorGeneratorChange D s
  have hD : LinearIndependent ℝ D :=
    cofactorChangeRows_linearIndependent a b D hb hbLI
  have hDinj : Function.Injective
      (residueGeneratorChange (K := K) D) :=
    residueGeneratorChange_injective D hD
  have htRows : quadraticCofactorRowMap a t = 0 := by
    change quadraticCofactorRowMap a (cofactorGeneratorChange D s) = 0
    rw [quadraticCofactorRowMap_cofactorGeneratorChange a b D hb,
      hsRows]
  have htEval : coordinatewiseFormOneEvaluation rho t ≠ 0 := by
    rw [show coordinatewiseFormOneEvaluation rho t =
      residueGeneratorChange D
        (coordinatewiseFormOneEvaluation rho s) by
      exact coordinatewiseEvaluation_cofactorGeneratorChange rho D s]
    intro hzero
    apply hsEval
    apply hDinj
    simpa using hzero
  let z : (ℝ ∙ quadraticPairQuadraticKoszul q).comap
      (quadraticCofactorRowMap a) :=
    ⟨t, by
      rw [Submodule.mem_comap, htRows]
      exact Submodule.zero_mem _⟩
  intro hbot
  have hz : coordinatewiseFormOneEvaluation rho
      (z : Fin 5 → Form 1) ∈
      Submodule.span K (Set.range fun w :
          (ℝ ∙ quadraticPairQuadraticKoszul q).comap
            (quadraticCofactorRowMap a) ↦
        coordinatewiseFormOneEvaluation rho
          (w : Fin 5 → Form 1)) :=
    Submodule.subset_span ⟨z, rfl⟩
  rw [hbot] at hz
  apply htEval
  simpa only [Submodule.mem_bot] using hz

/-- The normalized independent-normal chart has a nonzero honest
row-zero evaluation whenever at least one coordinate of its linear-form
basis survives evaluation. -/
theorem rowSyzygySpan_ne_bot_of_exceptionalChart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (n x y : Form 1)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hsurvives : rho n ≠ 0 ∨ rho x ≠ 0 ∨ rho y ≠ 0)
    (hb : ∀ k : Fin 5, exceptionalChartCofactors n x y k =
      ∑ i : Fin 5, D k i • a i) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  rcases hsurvives with hn | hx | hy
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (exceptionalChartCofactors n x y) D hb
      (exceptionalChartCofactors_linearIndependent n x y hlin)
      (exceptionalChartLeftSyzygy n y)
      (exceptionalChartLeftSyzygy_rows n x y)
    intro hzero
    have hi := congrFun hzero (1 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      exceptionalChartLeftSyzygy] at hi
    exact hn hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (exceptionalChartCofactors n x y) D hb
      (exceptionalChartCofactors_linearIndependent n x y hlin)
      (exceptionalChartRightSyzygy n x)
      (exceptionalChartRightSyzygy_rows n x y)
    intro hzero
    have hi := congrFun hzero (2 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      exceptionalChartRightSyzygy] at hi
    exact hx hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (exceptionalChartCofactors n x y) D hb
      (exceptionalChartCofactors_linearIndependent n x y hlin)
      (exceptionalChartLeftSyzygy n y)
      (exceptionalChartLeftSyzygy_rows n x y)
    intro hzero
    have hi := congrFun hzero (0 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      exceptionalChartLeftSyzygy] at hi
    exact hy hi

/-- The left-oriented dependent-normal chart has a nonzero honest
row-zero evaluation whenever one coordinate of `n,x,y` survives. -/
theorem rowSyzygySpan_ne_bot_of_dependentNormalChart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hsurvives : rho n ≠ 0 ∨ rho x ≠ 0 ∨ rho y ≠ 0)
    (hb : ∀ j : Fin 5,
      dependentNormalChartCofactors c k₀ k₁ n x y j =
        ∑ i : Fin 5, D j i • a i) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  rcases hsurvives with hn | hx | hy
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightKernelSyzygy n x)
      (dependentNormalChartRightKernelSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (3 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightKernelSyzygy] at hi
    exact hn hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightKernelSyzygy n x)
      (dependentNormalChartRightKernelSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (2 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightKernelSyzygy] at hi
    exact hx hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightTransverseSyzygy x y)
      (dependentNormalChartRightTransverseSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (3 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightTransverseSyzygy] at hi
    exact hy hi

/-- The row-swapped dependent-normal chart has the same nonvanishing
property. -/
theorem rowSyzygySpan_ne_bot_of_dependentNormalRightChart
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (D : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (k₀ k₁ n x y : Form 1)
    (hk : LinearIndependent ℝ (![k₀, k₁] : Fin 2 → Form 1))
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1))
    (hsurvives : rho n ≠ 0 ∨ rho x ≠ 0 ∨ rho y ≠ 0)
    (hb : ∀ j : Fin 5,
      dependentNormalRightChartCofactors c k₀ k₁ n x y j =
        ∑ i : Fin 5, D j i • a i) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  rcases hsurvives with hn | hx | hy
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalRightChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightKernelSyzygy n x)
      (dependentNormalRightChartKernelSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (3 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightKernelSyzygy] at hi
    exact hn hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalRightChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightKernelSyzygy n x)
      (dependentNormalRightChartKernelSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (2 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightKernelSyzygy] at hi
    exact hx hi
  · apply rowSyzygySpan_ne_bot_of_transportedRowZero rho q a
      (dependentNormalRightChartCofactors c k₀ k₁ n x y) D hb
      (dependentNormalRightChartCofactors_linearIndependent
        c k₀ k₁ n x y hk hlin)
      (dependentNormalChartRightTransverseSyzygy x y)
      (dependentNormalRightChartTransverseSyzygy_rows c k₀ k₁ n x y)
    intro hzero
    have hi := congrFun hzero (3 : Fin 5)
    simp [coordinatewiseFormOneEvaluation_apply,
      dependentNormalChartRightTransverseSyzygy] at hi
    exact hy hi

section StructuralNonvanishing

/-- An onto evaluation cannot kill all three members of a real basis of
ternary linear forms. -/
theorem formOne_basis_coordinate_survives
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (n x y : Form 1)
    (hlin : LinearIndependent ℝ (![n, x, y] : Fin 3 → Form 1)) :
    rho n ≠ 0 ∨ rho x ≠ 0 ∨ rho y ≠ 0 := by
  have hspan : Submodule.span ℝ
      (Set.range (![n, x, y] : Fin 3 → Form 1)) = ⊤ := by
    apply hlin.span_eq_top_of_card_eq_finrank
    simp [finrank_form_one]
  by_contra hzero
  simp only [not_or, not_ne_iff] at hzero
  have hrhoZero : rho = 0 := by
    apply LinearMap.ext_on_range hspan
    intro i
    fin_cases i
    · simpa using hzero.1
    · simpa using hzero.2.1
    · simpa using hzero.2.2
  obtain ⟨v, hv⟩ := hrho 1
  have hfalse : (0 : K) = 1 := by
    rw [hrhoZero] at hv
    exact hv
  exact zero_ne_one hfalse

/-- Independent cofactor-normal rows have a nontrivial honest residue
span over every nonzero residue evaluation. -/
theorem rowSyzygySpan_ne_bot_of_independentNormal
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  obtain ⟨n, x, y, hn, hLeftN, hRightN,
      hLeftX, hRightX, hLeftY, hRightY, hlin⟩ :=
    exists_commonKernel_dual_basis
      (cofactorLeftFunctional L) (cofactorRightFunctional L) hnormalLI
  obtain ⟨D, hD⟩ := exists_exceptionalChartCofactorChangeMatrix
    a L hcofactorKernel n x y hLeftN hRightN
      hLeftX hRightX hLeftY hRightY
  exact rowSyzygySpan_ne_bot_of_exceptionalChart rho q a D n x y hlin
    (formOne_basis_coordinate_survives rho hrho n x y hlin) hD

/-- Dependent normal rows with nonzero left component have a nontrivial
honest residue span. -/
theorem rowSyzygySpan_ne_bot_of_dependentNormal_left
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (hLeft : cofactorLeftFunctional L ≠ 0)
    (hdep : ¬ LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  obtain ⟨c, hRight⟩ := rightFunctional_eq_smul_of_pair_dependent
    (cofactorLeftFunctional L) (cofactorRightFunctional L) hLeft hdep
  obtain ⟨k, hk, _hkSpan, hkMem⟩ :=
    exists_basis_kernel_nonzero_functional (cofactorLeftFunctional L) hLeft
  obtain ⟨y, hlinSnoc⟩ :=
    exists_linearIndependent_snoc_of_lt_finrank hk (by
      rw [finrank_form_one]
      omega)
  have hfamily : Fin.snoc k y =
      (![k 0, k 1, y] : Fin 3 → Form 1) := by
    funext i
    fin_cases i <;> rfl
  have hlin : LinearIndependent ℝ
      (![k 0, k 1, y] : Fin 3 → Form 1) := by
    rw [← hfamily]
    exact hlinSnoc
  obtain ⟨D, hD⟩ := exists_dependentNormalChartCofactorChangeMatrix
    a L hcofactorKernel c (k 0) (k 1) (k 0) (k 1) y
      (hkMem 0) (hkMem 1) hRight
  have hk' : LinearIndependent ℝ
      (![k 0, k 1] : Fin 2 → Form 1) := by
    have hfamily' : (![k 0, k 1] : Fin 2 → Form 1) = k := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily']
    exact hk
  exact rowSyzygySpan_ne_bot_of_dependentNormalChart
    rho q a D c (k 0) (k 1) (k 0) (k 1) y hk' hlin
      (formOne_basis_coordinate_survives
        rho hrho (k 0) (k 1) y hlin) hD

/-- If the left normal vanishes and the right one does not, the
row-swapped dependent chart has a nontrivial honest residue span. -/
theorem rowSyzygySpan_ne_bot_of_dependentNormal_right
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a))
    (hLeftZero : cofactorLeftFunctional L = 0)
    (hRight : cofactorRightFunctional L ≠ 0) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  obtain ⟨k, hk, _hkSpan, hkMem⟩ :=
    exists_basis_kernel_nonzero_functional
      (cofactorRightFunctional L) hRight
  obtain ⟨y, hlinSnoc⟩ :=
    exists_linearIndependent_snoc_of_lt_finrank hk (by
      rw [finrank_form_one]
      omega)
  have hfamily : Fin.snoc k y =
      (![k 0, k 1, y] : Fin 3 → Form 1) := by
    funext i
    fin_cases i <;> rfl
  have hlin : LinearIndependent ℝ
      (![k 0, k 1, y] : Fin 3 → Form 1) := by
    rw [← hfamily]
    exact hlinSnoc
  have hLeft : cofactorLeftFunctional L =
      (0 : ℝ) • cofactorRightFunctional L := by
    simp [hLeftZero]
  obtain ⟨D, hD⟩ := exists_dependentNormalRightChartCofactorChangeMatrix
    a L hcofactorKernel 0 (k 0) (k 1) (k 0) (k 1) y
      (hkMem 0) (hkMem 1) hLeft
  have hk' : LinearIndependent ℝ
      (![k 0, k 1] : Fin 2 → Form 1) := by
    have hfamily' : (![k 0, k 1] : Fin 2 → Form 1) = k := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily']
    exact hk
  exact rowSyzygySpan_ne_bot_of_dependentNormalRightChart
    rho q a D 0 (k 0) (k 1) (k 0) (k 1) y hk' hlin
      (formOne_basis_coordinate_survives
        rho hrho (k 0) (k 1) y hlin) hD

/-- Every nonzero cofactor hyperplane has a nontrivial honest row--Koszul
residue span over any onto field-valued evaluation. -/
theorem coprimeRowSyzygySpan_ne_bot_of_nonzeroCofactorFunctional
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (q : Fin 2 → Form 2)
    (a : Fin 5 → Fin 2 → Form 1)
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (hL : L ≠ 0)
    (hcofactorKernel : LinearMap.ker L =
      Submodule.span ℝ (Set.range a)) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap a) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  by_cases hnormalLI : LinearIndependent ℝ
      (![cofactorLeftFunctional L, cofactorRightFunctional L] :
        Fin 2 → (Form 1 →ₗ[ℝ] ℝ))
  · exact rowSyzygySpan_ne_bot_of_independentNormal
      rho hrho q a L hcofactorKernel hnormalLI
  · by_cases hLeftZero : cofactorLeftFunctional L = 0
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
      exact rowSyzygySpan_ne_bot_of_dependentNormal_right
        rho hrho q a L hcofactorKernel hLeftZero hRight
    · exact rowSyzygySpan_ne_bot_of_dependentNormal_left
        rho hrho q a L hcofactorKernel hLeftZero hnormalLI

/-- The honest row--Koszul residue span of five independent cubics in a
quadratic-pair range is nontrivial over every onto field-valued evaluation.
No coprimality or residue-degree assumption is needed for this
nonvanishing statement. -/
theorem coprimeRowSyzygySpan_ne_bot
    {K : Type*} [Field K] [Algebra ℝ K]
    (rho : Form 1 →ₗ[ℝ] K) (hrho : Function.Surjective rho)
    (q : Fin 2 → Form 2)
    (u : Fin 5 → Form 3)
    (huLI : LinearIndependent ℝ u)
    (huRange : ∀ i, u i ∈
      LinearMap.range (quadraticPairProductMap q)) :
    Submodule.span K (Set.range fun z :
        (ℝ ∙ quadraticPairQuadraticKoszul q).comap
          (quadraticCofactorRowMap
            (quadraticPairCofactors q u huRange)) ↦
      coordinatewiseFormOneEvaluation rho
        (z : Fin 5 → Form 1)) ≠ ⊥ := by
  obtain ⟨L, hL, hkerL⟩ :=
    exists_cofactorHyperplaneFunctional q u huRange huLI
  apply coprimeRowSyzygySpan_ne_bot_of_nonzeroCofactorFunctional
    rho hrho q (quadraticPairCofactors q u huRange) L hL
  simpa only [quadraticPairCofactorSpan] using hkerL

end StructuralNonvanishing

end TernarySextic
