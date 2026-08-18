import TernarySextic.TernarySexticProof.FlatLefschetz
import TernarySextic.TernarySexticProof.QuadraticTriples
import TernarySextic.TernarySexticProof.TaggedHilbertBurch33

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_homogeneousSubmodule_flat33
    (f : HomogeneousPolynomial) (n : ℕ) :
    ((DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) :
      HomogeneousPolynomial) = MvPolynomial.homogeneousComponent n f := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  let D : DirectSum.Decomposition
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) := inferInstance
  have hD : D = MvPolynomial.decomposition := Subsingleton.elim _ _
  change (D.decompose' f n).1 = MvPolynomial.homogeneousComponent n f
  rw [hD]
  exact MvPolynomial.decomposition.decompose'_apply f n

private theorem homogeneousComponent_one_mul_right
    (a q : HomogeneousPolynomial) (hq : q.IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 1 (a * q) =
      MvPolynomial.C (MvPolynomial.coeff 0 a) * q := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := q) hq (by omega : 1 ≤ 1)
  rw [coe_decompose_homogeneousSubmodule_flat33,
    coe_decompose_homogeneousSubmodule_flat33, Nat.sub_self] at h
  simpa only [MvPolynomial.homogeneousComponent_zero] using h

/-- A tagged linear syzygy of a primitive flat `(3,3)` Hilbert--Burch
triple is a real scalar combination of its two chosen linear columns. -/
theorem taggedLinearSyzygy_mem_span_of_primitive
    {q : Fin 3 → Form 2} (hqLI : LinearIndependent ℝ q)
    {s : Fin 2 → Fin 3 → Form 1}
    (hsrel : ∀ j : Fin 2, quadricLinearRelationMap q (s j) = 0)
    (hmNe : koszulCross3
      (fun i ↦ homogenizeForm (s 0 i))
      (fun i ↦ homogenizeForm (s 1 i)) ≠ 0)
    (hqPrimitive : IsPrimitiveVector
      (fun i ↦ homogenizeForm (q i)))
    {w : Fin 3 → Form 1}
    (hw : quadricLinearRelationMap q w = 0) :
    w ∈ Submodule.span ℝ (Set.range s) := by
  let Q : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (q i)
  let u : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 0 i)
  let v : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 1 i)
  let W : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (w i)
  have hQHomogeneous : ∀ i : Fin 3, (Q i).IsHomogeneous 2 :=
    fun i ↦ homogenizeForm_isHomogeneous (q i)
  have huHomogeneous : ∀ i : Fin 3, (u i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 0 i)
  have hvHomogeneous : ∀ i : Fin 3, (v i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 1 i)
  have hWHomogeneous : ∀ i : Fin 3, (W i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (w i)
  have hQNe : Q ≠ 0 := by
    intro hzero
    have hq₀ : q 0 = 0 := by
      apply homogenizeForm_injective 2
      simpa [Q] using congrFun hzero (0 : Fin 3)
    exact LinearIndependent.ne_zero (0 : Fin 3) hqLI hq₀
  have hu : koszulDot3 Q u = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 0)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, u] using h
  have hv : koszulDot3 Q v = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 1)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, v] using h
  have hW : koszulDot3 Q W = 0 := by
    have h := congrArg (@homogenizeForm 3) hw
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, W] using h
  obtain ⟨_c, _hc, _hcross, hExact, _hInjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive
      hqPrimitive hQHomogeneous huHomogeneous hvHomogeneous
      hQNe hmNe hu hv
  obtain ⟨b, hb⟩ := hExact W hW
  let c : Fin 2 → ℝ := fun j ↦ MvPolynomial.coeff 0 (b j)
  have hcoord : ∀ i : Fin 3,
      w i = c 0 • s 0 i + c 1 • s 1 i := by
    intro i
    apply homogenizeForm_injective 1
    have hbi := congrFun hb i
    have hcomponent := congrArg
      (MvPolynomial.homogeneousComponent 1) hbi
    have hWcomponent : MvPolynomial.homogeneousComponent 1 (W i) = W i := by
      simpa using MvPolynomial.homogeneousComponent_of_mem (hWHomogeneous i)
    rw [hWcomponent] at hcomponent
    simp only [hilbertBurchColumnCombination] at hcomponent
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcomponent
    rw [map_add] at hcomponent
    rw [mul_comm (u i), mul_comm (v i)] at hcomponent
    rw [homogeneousComponent_one_mul_right (b 0) (u i) (huHomogeneous i),
      homogeneousComponent_one_mul_right (b 1) (v i) (hvHomogeneous i)]
      at hcomponent
    simpa [Q, u, v, W, c, MvPolynomial.smul_eq_C_mul] using hcomponent.symm
  have heq : w = c 0 • s 0 + c 1 • s 1 := by
    funext i
    exact hcoord i
  rw [heq]
  exact (Submodule.span ℝ (Set.range s)).add_mem
    ((Submodule.span ℝ (Set.range s)).smul_mem (c 0)
      (Submodule.subset_span ⟨0, rfl⟩))
    ((Submodule.span ℝ (Set.range s)).smul_mem (c 1)
      (Submodule.subset_span ⟨1, rfl⟩))

/-- In the essential flat `(3,3)` case, the quadratic apolar kernel
generates the entire cubic apolar kernel. -/
theorem range_quadricLinearRelationMap_eq_apolarKernel_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    LinearMap.range (quadricLinearRelationMap
        (degreeTwoApolarQuadrics33 lambda h2)) =
      leftApolarKernel lambda 3 3 := by
  let q := degreeTwoApolarQuadrics33 lambda h2
  let T := quadricLinearRelationMap q
  obtain ⟨s, hsLI, hsrel, hmNe⟩ :=
    exists_two_independent_linear_syzygies_with_nonzero_cross_33
      lambda h2 h3
  have hkerLe : LinearMap.ker T ≤ Submodule.span ℝ (Set.range s) := by
    intro w hw
    exact taggedLinearSyzygy_mem_span_of_primitive
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
      hsrel hmNe (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2) hw
  have hkerDim : Module.finrank ℝ (LinearMap.ker T) ≤ 2 := by
    calc
      Module.finrank ℝ (LinearMap.ker T) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range s)) :=
        Submodule.finrank_mono hkerLe
      _ = 2 := by rw [finrank_span_eq_card hsLI]; simp
  have hrangeDim : 7 ≤ Module.finrank ℝ (LinearMap.range T) := by
    have hrankNullity := T.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 3 → Form 1) = 9 := by
      rw [Module.finrank_pi_fintype]
      simp [finrank_form_one]
    rw [hdomain] at hrankNullity
    omega
  have hle : LinearMap.range T ≤ leftApolarKernel lambda 3 3 :=
    quadricLinearRelationMap_range_le_apolarKernel
      (degreeTwoApolarQuadrics33_mem lambda h2)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hrangeUpper : Module.finrank ℝ (LinearMap.range T) ≤ 7 :=
    (Submodule.finrank_mono hle).trans_eq
      (finrank_leftApolarKernel_three_of_hilbert_eq_three h3)
  have hrangeEq : Module.finrank ℝ (LinearMap.range T) = 7 := by omega
  rw [hrangeEq, finrank_leftApolarKernel_three_of_hilbert_eq_three h3]

/-- A flat Lefschetz form exists unconditionally in the essential flat
`(3,3)` apolar case. -/
theorem exists_flatLefschetzForm_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  let q := degreeTwoApolarQuadrics33 lambda h2
  obtain ⟨s, _hsLI, hsrel, hmNe⟩ :=
    exists_two_independent_linear_syzygies_with_nonzero_cross_33
      lambda h2 h3
  obtain ⟨ell, hell⟩ :=
    exists_taggedHilbertBurch33_regular_linear_form_of_primitive
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
      s hsrel hmNe (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2)
  have hrange : LinearMap.range (quadricLinearRelationMap q) =
      leftApolarKernel lambda 3 3 := by
    exact range_quadricLinearRelationMap_eq_apolarKernel_33
      lambda h1 h2 h3
  have hcolon : flatApolarColon23 lambda ell =
      leftApolarKernel lambda 2 4 := by
    apply le_antisymm
    · intro f hf
      change formMul f ell ∈ leftApolarKernel lambda 3 3 at hf
      rw [← hrange] at hf
      obtain ⟨a, ha⟩ := hf
      obtain ⟨c, hc⟩ := hell f ⟨a, by simpa [q] using ha.symm⟩
      rw [hc]
      exact Submodule.sum_mem _ fun i _hi ↦
        (leftApolarKernel lambda 2 4).smul_mem (c i)
          (degreeTwoApolarQuadrics33_mem lambda h2 i)
    · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell ?_ hcolon⟩
  exact h2.trans h3.symm

end TernarySextic
