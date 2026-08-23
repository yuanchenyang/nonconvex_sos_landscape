import TernarySextic.TernarySexticProof.QuadraticShadowSevenPersistence
import TernarySextic.TernarySexticProof.BinaryFlat22ColonGrowthBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # The syzygy-prolongation core of five-cubic persistence

If five independent cubics have ten-dimensional linear shadow, their
space of linear syzygies has dimension five.  Multiplying those five rows
by arbitrary linear forms produces quadratic syzygies.  A strong sufficient
route to the desired Gotzmann bound is that this prolongation map have
kernel of dimension at most one.  This matrix assertion may be stronger
than the product bound itself; it is retained as a clean Hilbert--Burch
diagnostic, not asserted here as an equivalent reformulation.

This formulation retains the actual polynomial syzygies, so it does not
mistake a monomial double-shadow count for an upper bound on the true
degree-five product.
-/

/-- Coordinatewise products of five displayed linear-syzygy rows by five
linear coefficients. -/
def fiveLinearSyzygyProductMap
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    (Fin 5 → Form 1) →ₗ[ℝ] (Fin 5 → Form 2) where
  toFun s i := ∑ j : Fin 5, formMul ((r j).1 i) (s j)
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, formMul_add_right]
    rw [← Finset.sum_add_distrib]
  map_smul' c s := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, formMul_smul_right]
    rw [← Finset.smul_sum]

@[simp] theorem fiveLinearSyzygyProductMap_apply
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 5 → Form 1) (i : Fin 5) :
    fiveLinearSyzygyProductMap u r s i =
      ∑ j : Fin 5, formMul ((r j).1 i) (s j) := rfl

/-- Prolonging a linear syzygy by a linear coefficient gives a quadratic
syzygy. -/
theorem fiveLinearSyzygyProductMap_mem_quadraticKernel
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (s : Fin 5 → Form 1) :
    fiveLinearSyzygyProductMap u r s ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp only [indexedFormMulMap_apply, fiveLinearSyzygyProductMap_apply,
    Submodule.coe_sum, formMul_val, Submodule.coe_zero]
  calc
    ∑ i : Fin 5, (u i).1 * ∑ j : Fin 5, ((r j).1 i).1 * (s j).1 =
        ∑ j : Fin 5, (∑ i : Fin 5, (u i).1 * ((r j).1 i).1) * (s j).1 := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _hj
      have hj := congrArg Subtype.val (LinearMap.mem_ker.mp (r j).2)
      simp only [indexedFormMulMap_apply, Submodule.coe_sum, formMul_val,
        Submodule.coe_zero] at hj
      rw [hj, zero_mul]

/-- If the only relation among the five prolonged syzygy rows is at most
one-dimensional, they contribute at least fourteen independent quadratic
syzygies. -/
theorem fourteen_le_finrank_quadraticSyzygyKernel_of_fiveLinearSyzygies
    (u : Fin 5 → Form 3)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (hprolongKernel : Module.finrank ℝ
      (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤ 1) :
    14 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) := by
  let M := fiveLinearSyzygyProductMap u r
  have hMrange : LinearMap.range M ≤
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
    rintro _ ⟨s, rfl⟩
    exact fiveLinearSyzygyProductMap_mem_quadraticKernel u r s
  have hdim := M.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
    rw [Module.finrank_pi_fintype, finrank_form_one]
    norm_num
  rw [hdomain] at hdim
  have hrange : 14 ≤ Module.finrank ℝ (LinearMap.range M) := by
    change Module.finrank ℝ (LinearMap.ker M) ≤ 1 at hprolongKernel
    omega
  exact hrange.trans (Submodule.finrank_mono hMrange)

/-- Basis-level persistence: five independent cubics, five independent
linear syzygies, and the one-dimensional second-syzygy bound force the
degree-five product to have dimension at most sixteen. -/
theorem finrank_fiveCubics_quadraticShadow_le_sixteen_of_syzygyProlongKernel_le_one
    (u : Fin 5 → Form 3) (_hu : LinearIndependent ℝ u)
    (r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u))
    (_hr : LinearIndependent ℝ r)
    (hprolongKernel : Module.finrank ℝ
      (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤ 1) :
    Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 2) u)) ≤ 16 := by
  have hquadKer : 14 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 2) u)) :=
    fourteen_le_finrank_quadraticSyzygyKernel_of_fiveLinearSyzygies
      u r hprolongKernel
  have hdim := (indexedFormMulMap (b := 2) u).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  rw [hdomain] at hdim
  omega

/-- A strong structural statement sufficient for the specialized
five-cubic Gotzmann theorem.  It asserts that a basis of the five-dimensional
linear-syzygy space has at most one linear relation.  Proving the product
bound may require less than this full matrix assertion. -/
def HasGcdFreeFiveCubicLinearSyzygyProlongKernelOne : Prop :=
  ∀ (u : Fin 5 → Form 3),
    LinearIndependent ℝ u →
    ¬ CubicSubspaceHasCommonLinearFactor
      (Submodule.span ℝ (Set.range u)) →
    Module.finrank ℝ
        (LinearMap.range (indexedFormMulMap (b := 1) u)) = 10 →
    ∀ r : Fin 5 → LinearMap.ker (indexedFormMulMap (b := 1) u),
      LinearIndependent ℝ r →
      Module.finrank ℝ
        (LinearMap.ker (fiveLinearSyzygyProductMap u r)) ≤ 1

/-- The sufficient second-syzygy statement implies the ordinary five-cubic
shadow-ten persistence predicate used by the rank-two branch. -/
theorem hasGcdFreeFiveCubicShadowTenPersistence_of_linearSyzygyProlongKernelOne
    (hsecond : HasGcdFreeFiveCubicLinearSyzygyProlongKernelOne) :
    HasGcdFreeFiveCubicShadowTenPersistence := by
  intro L hL hnoCommon hshadow
  obtain ⟨ub, hub⟩ :=
    exists_linearIndependent_of_le_finrank (show 5 ≤ Module.finrank ℝ L by
      omega)
  let u : Fin 5 → Form 3 := fun i ↦ (ub i).1
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcL : ∑ j : Fin 5, c j • ub j = 0 := by
      apply Subtype.ext
      simpa [u] using hc
    exact (Fintype.linearIndependent_iff (R := ℝ) (v := ub)).mp
      hub c hcL i
  have hspan : Submodule.span ℝ (Set.range u) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (ub i).2
    · rw [finrank_span_eq_card hu]
      exact hL.symm
  have hrangeOne : LinearMap.range (indexedFormMulMap (b := 1) u) =
      submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
    rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
    simp only [Submodule.pi_top, Submodule.map_top]
  have hlinearKer : Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) = 5 := by
    have hdim := (indexedFormMulMap (b := 1) u).finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 5 → Form 1) = 15 := by
      rw [Module.finrank_pi_fintype, finrank_form_one]
      norm_num
    rw [hdomain, hrangeOne, hshadow] at hdim
    omega
  obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank
    (show 5 ≤ Module.finrank ℝ
      (LinearMap.ker (indexedFormMulMap (b := 1) u)) by omega)
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 1) u)) = 10 := by
    rw [hrangeOne]
    exact hshadow
  have hprolong := hsecond u hu (by simpa [hspan] using hnoCommon)
    hrangeDim r hr
  have hbound :=
    finrank_fiveCubics_quadraticShadow_le_sixteen_of_syzygyProlongKernel_le_one
      u hu r hr hprolong
  rw [← hspan, ← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  change Module.finrank ℝ
      ((Submodule.pi Set.univ (fun _ : Fin 5 ↦
        (⊤ : Submodule ℝ (Form 2)))).map
          (indexedFormMulMap (b := 2) u)) ≤ 16
  rw [Submodule.pi_top, Submodule.map_top]
  exact hbound

end TernarySextic
