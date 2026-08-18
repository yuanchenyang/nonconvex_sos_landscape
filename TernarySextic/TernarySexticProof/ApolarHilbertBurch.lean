import TernarySextic.TernarySexticProof.Apolar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

/-! Low-degree linear algebra for the flat `(3,3)` apolar Hilbert case. -/

theorem finrank_leftApolarKernel_two_of_hilbert_eq_three
    {lambda : ApolarFunctional}
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.finrank ℝ (leftApolarKernel lambda 2 4) = 3 := by
  have hrank := (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
  rw [finrank_form_two] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 2 4)) = 3 at h2
  rw [h2] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 2 4)) = 3
  omega

theorem finrank_leftApolarKernel_three_of_hilbert_eq_three
    {lambda : ApolarFunctional}
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    Module.finrank ℝ (leftApolarKernel lambda 3 3) = 7 := by
  have hrank := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  rw [finrank_form_three] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 3 3)) = 3 at h3
  rw [h3] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 3 3)) = 7
  omega

def degreeTwoApolarBasis33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.Basis (Fin 3) ℝ (leftApolarKernel lambda 2 4) :=
  Module.finBasisOfFinrankEq ℝ (leftApolarKernel lambda 2 4)
    (finrank_leftApolarKernel_two_of_hilbert_eq_three h2)

def degreeTwoApolarQuadrics33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3) : Fin 3 → Form 2 :=
  fun i ↦ (degreeTwoApolarBasis33 lambda h2 i).1

theorem degreeTwoApolarQuadrics33_mem
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3) (i : Fin 3) :
    degreeTwoApolarQuadrics33 lambda h2 i ∈
      leftApolarKernel lambda 2 4 :=
  (degreeTwoApolarBasis33 lambda h2 i).2

theorem degreeTwoApolarQuadrics33_linearIndependent
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    LinearIndependent ℝ (degreeTwoApolarQuadrics33 lambda h2) := by
  exact (degreeTwoApolarBasis33 lambda h2).linearIndependent.map'
    (leftApolarKernel lambda 2 4).subtype
    (Submodule.ker_subtype _)

def quadricLinearRelationMap (q : Fin 3 → Form 2) :
    (Fin 3 → Form 1) →ₗ[ℝ] Form 3 where
  toFun ell := ∑ i : Fin 3, formMul (q i) (ell i)
  map_add' := by
    intro ell m
    simp only [Pi.add_apply, formMul_add_right, Finset.sum_add_distrib]
  map_smul' := by
    intro r ell
    simp only [Pi.smul_apply, formMul_smul_right, Finset.smul_sum,
      RingHom.id_apply]

@[simp] theorem quadricLinearRelationMap_apply
    (q : Fin 3 → Form 2) (ell : Fin 3 → Form 1) :
    quadricLinearRelationMap q ell =
      ∑ i : Fin 3, formMul (q i) (ell i) := rfl

theorem quadricLinearRelationMap_range_le_apolarKernel
    {lambda : ApolarFunctional} {q : Fin 3 → Form 2}
    (hq : ∀ i, q i ∈ leftApolarKernel lambda 2 4) :
    LinearMap.range (quadricLinearRelationMap q) ≤
      leftApolarKernel lambda 3 3 := by
  rintro _ ⟨ell, rfl⟩
  rw [quadricLinearRelationMap_apply]
  exact Submodule.sum_mem _ fun i _hi ↦
    formMul_mem_leftApolarKernel (q i) (ell i) (hq i)

theorem finrank_ker_quadricLinearRelationMap_ge_two_33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    2 ≤ Module.finrank ℝ
      (LinearMap.ker
        (quadricLinearRelationMap
          (degreeTwoApolarQuadrics33 lambda h2))) := by
  let T := quadricLinearRelationMap (degreeTwoApolarQuadrics33 lambda h2)
  change 2 ≤ Module.finrank ℝ (LinearMap.ker T)
  have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ 7 := by
    have hsub : LinearMap.range T ≤ leftApolarKernel lambda 3 3 :=
      quadricLinearRelationMap_range_le_apolarKernel
        (degreeTwoApolarQuadrics33_mem lambda h2)
    exact (Submodule.finrank_mono hsub).trans_eq
      (finrank_leftApolarKernel_three_of_hilbert_eq_three h3)
  have hrank := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 3 → Form 1) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [finrank_form_one]
  rw [hdomain] at hrank
  omega

theorem exists_two_independent_linear_syzygies_33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (h3 : apolarHilbertValue lambda 3 3 = 3) :
    ∃ s : Fin 2 → (Fin 3 → Form 1),
      LinearIndependent ℝ s ∧
        ∀ j : Fin 2,
          quadricLinearRelationMap
            (degreeTwoApolarQuadrics33 lambda h2) (s j) = 0 := by
  let T := quadricLinearRelationMap (degreeTwoApolarQuadrics33 lambda h2)
  obtain ⟨sK, hsK⟩ := exists_linearIndependent_of_le_finrank
    (finrank_ker_quadricLinearRelationMap_ge_two_33 lambda h2 h3)
  let s : Fin 2 → (Fin 3 → Form 1) := fun j ↦ (sK j).1
  have hlin : LinearIndependent ℝ s := by
    have hmapped := hsK.map' (LinearMap.ker T).subtype
      (LinearMap.ker T).ker_subtype
    simpa [s, Function.comp_def] using hmapped
  refine ⟨s, hlin, ?_⟩
  intro j
  exact (sK j).2

def hilbertBurchMinors
    (s : Fin 2 → Fin 3 → Form 1) : Fin 3 → Form 2 :=
  fun i ↦
    match i with
    | 0 => formMul (s 0 1) (s 1 2) - formMul (s 0 2) (s 1 1)
    | 1 => formMul (s 0 2) (s 1 0) - formMul (s 0 0) (s 1 2)
    | 2 => formMul (s 0 0) (s 1 1) - formMul (s 0 1) (s 1 0)

theorem hilbertBurchMinors_relation
    (s : Fin 2 → Fin 3 → Form 1) (j : Fin 2) :
    quadricLinearRelationMap (hilbertBurchMinors s) (s j) = 0 := by
  apply Subtype.ext
  fin_cases j <;>
    simp [quadricLinearRelationMap, hilbertBurchMinors, formMul,
      Fin.sum_univ_three] <;> ring

def HasHilbertBurchMinors33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧
    ∀ i : Fin 3,
      degreeTwoApolarQuadrics33 lambda h2 i =
        r • hilbertBurchMinors s i

theorem relation_of_hasHilbertBurchMinors33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s) (j : Fin 2) :
    quadricLinearRelationMap
      (degreeTwoApolarQuadrics33 lambda h2) (s j) = 0 := by
  obtain ⟨r, _hr, hq⟩ := hs
  apply Subtype.ext
  have hrel := congrArg Subtype.val (hilbertBurchMinors_relation s j)
  simp only [quadricLinearRelationMap_apply, Submodule.coe_sum,
    formMul_val] at hrel ⊢
  simp_rw [hq, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, hrel]
  simp

end TernarySextic
