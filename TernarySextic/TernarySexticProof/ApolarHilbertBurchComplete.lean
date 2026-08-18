import TernarySextic.TernarySexticProof.ApolarHilbertBurch
import TernarySextic.TernarySexticProof.LinearMatrixRankOne
import TernarySextic.TernarySexticProof.KoszulSaturationCore

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-- Two real-linearly independent linear syzygy rows on a linearly
independent quadratic triple cannot have all `2 × 2` minors zero. -/
theorem hilbertBurchMinors_ne_zero_of_independent_relations
    {q : Fin 3 → Form 2} (hqLI : LinearIndependent ℝ q)
    {s : Fin 2 → Fin 3 → Form 1}
    (hsLI : LinearIndependent ℝ s)
    (hsrel : ∀ j : Fin 2, quadricLinearRelationMap q (s j) = 0) :
    hilbertBurchMinors s ≠ 0 := by
  intro hminorZero
  have h₁₂ : formMul (s 0 1) (s 1 2) =
      formMul (s 0 2) (s 1 1) := by
    have h := congrFun hminorZero (0 : Fin 3)
    simpa [hilbertBurchMinors] using sub_eq_zero.mp h
  have h₂₀ : formMul (s 0 2) (s 1 0) =
      formMul (s 0 0) (s 1 2) := by
    have h := congrFun hminorZero (1 : Fin 3)
    simpa [hilbertBurchMinors] using sub_eq_zero.mp h
  have h₀₁ : formMul (s 0 0) (s 1 1) =
      formMul (s 0 1) (s 1 0) := by
    have h := congrFun hminorZero (2 : Fin 3)
    simpa [hilbertBurchMinors] using sub_eq_zero.mp h
  have hminors : ∀ i k : Fin 3,
      formMul (s 0 i) (s 1 k) = formMul (s 0 k) (s 1 i) := by
    intro i k
    fin_cases i <;> fin_cases k
    · rfl
    · exact h₀₁
    · exact h₂₀.symm
    · exact h₀₁.symm
    · rfl
    · exact h₁₂
    · exact h₂₀
    · exact h₁₂.symm
    · rfl
  obtain ⟨v, d, hvNe, hdLI, hshape⟩ :=
    exists_rankOne_factorization_of_all_two_by_three_minors_eq_zero
      hsLI hminors
  have hd₀ne : (d 0).1 ≠ 0 := by
    intro hz
    exact LinearIndependent.ne_zero (0 : Fin 2) hdLI
      (Subtype.ext hz)
  have hrelation := hsrel 0
  rw [quadricLinearRelationMap_apply] at hrelation
  have hrelationVal := congrArg Subtype.val hrelation
  have hproduct :
      (∑ i : Fin 3, (v i • q i : Form 2)).1 * (d 0).1 = 0 := by
    rw [Fin.sum_univ_three] at hrelationVal ⊢
    rw [hshape 0 0, hshape 0 1, hshape 0 2] at hrelationVal
    simp only [formMul_val, Submodule.coe_add, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul] at hrelationVal ⊢
    simp only [Submodule.coe_zero] at hrelationVal
    linear_combination hrelationVal
  have hcomb : ∑ i : Fin 3, v i • q i = 0 := by
    apply Subtype.ext
    exact (mul_eq_zero.mp hproduct).resolve_right hd₀ne
  apply hvNe
  funext i
  exact Fintype.linearIndependent_iff.mp hqLI v hcomb i

/-- Homogenizing the two syzygy rows preserves the nonzero cross product. -/
theorem homogenized_syzygy_cross_ne_zero_of_independent_relations
    {q : Fin 3 → Form 2} (hqLI : LinearIndependent ℝ q)
    {s : Fin 2 → Fin 3 → Form 1}
    (hsLI : LinearIndependent ℝ s)
    (hsrel : ∀ j : Fin 2, quadricLinearRelationMap q (s j) = 0) :
    koszulCross3
      (fun i ↦ homogenizeForm (s 0 i))
      (fun i ↦ homogenizeForm (s 1 i)) ≠ 0 := by
  intro hcrossZero
  apply hilbertBurchMinors_ne_zero_of_independent_relations
    hqLI hsLI hsrel
  funext i
  apply homogenizeForm_injective 2
  have hi := congrFun hcrossZero i
  fin_cases i <;>
    simpa [hilbertBurchMinors, koszulCross3] using hi

/-- The flat `(3,3)` apolar dimensions supply two syzygy rows whose true
homogeneous cross product is nonzero. -/
theorem exists_two_independent_linear_syzygies_with_nonzero_cross_33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ s : Fin 2 → Fin 3 → Form 1,
      LinearIndependent ℝ s ∧
      (∀ j : Fin 2,
        quadricLinearRelationMap
          (degreeTwoApolarQuadrics33 lambda h2) (s j) = 0) ∧
      koszulCross3
        (fun i ↦ homogenizeForm (s 0 i))
        (fun i ↦ homogenizeForm (s 1 i)) ≠ 0 := by
  obtain ⟨s, hsLI, hsrel⟩ :=
    exists_two_independent_linear_syzygies_33 lambda h2 h3
  refine ⟨s, hsLI, hsrel, ?_⟩
  exact homogenized_syzygy_cross_ne_zero_of_independent_relations
    (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
    hsLI hsrel

end TernarySextic
