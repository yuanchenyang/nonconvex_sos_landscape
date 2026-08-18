import TernarySextic.TernarySexticProof.ApolarSymmetry
import TernarySextic.TernarySexticProof.QuadraticPairs
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

structure GeneratorTriple233 where
  q : Form 2
  f : Form 3
  g : Form 3

def hilbertBurchMinors233
    (quadraticRow : Fin 2 → Form 2)
    (linearRows : Fin 2 → Fin 2 → Form 1) :
    GeneratorTriple233 where
  q := formMul (linearRows 0 0) (linearRows 1 1) -
    formMul (linearRows 0 1) (linearRows 1 0)
  f := formMul (linearRows 0 1) (quadraticRow 1) -
    formMul (quadraticRow 0) (linearRows 1 1)
  g := formMul (quadraticRow 0) (linearRows 1 0) -
    formMul (linearRows 0 0) (quadraticRow 1)

theorem hilbertBurchMinors233_relation
    (quadraticRow : Fin 2 → Form 2)
    (linearRows : Fin 2 → Fin 2 → Form 1) (j : Fin 2) :
    formMul (hilbertBurchMinors233 quadraticRow linearRows).q
        (quadraticRow j) +
      formMul (hilbertBurchMinors233 quadraticRow linearRows).f
        (linearRows j 0) +
      formMul (hilbertBurchMinors233 quadraticRow linearRows).g
        (linearRows j 1) = 0 := by
  apply Subtype.ext
  fin_cases j <;>
    simp [hilbertBurchMinors233, formMul] <;>
    ring

structure GeneratorTriple223 where
  q₀ : Form 2
  q₁ : Form 2
  f : Form 3

def generators223OfCommonFactor
    (ell a b : Form 1) (A B : Form 2) : GeneratorTriple223 where
  q₀ := formMul ell a
  q₁ := formMul ell b
  f := formMul a A + formMul b B

theorem generators223OfCommonFactor_linearRelation
    (ell a b : Form 1) (A B : Form 2) :
    formMul (generators223OfCommonFactor ell a b A B).q₀ b -
      formMul (generators223OfCommonFactor ell a b A B).q₁ a = 0 := by
  apply Subtype.ext
  simp [generators223OfCommonFactor, formMul]
  ring

theorem generators223OfCommonFactor_quadraticRelation
    (ell a b : Form 1) (A B : Form 2) :
    formMul (generators223OfCommonFactor ell a b A B).q₀ A +
      formMul (generators223OfCommonFactor ell a b A B).q₁ B -
      formMul (generators223OfCommonFactor ell a b A B).f ell = 0 := by
  apply Subtype.ext
  simp [generators223OfCommonFactor, formMul]
  ring

theorem finrank_leftApolarKernel_two_of_hilbert_eq_four
    {lambda : ApolarFunctional}
    (h2 : apolarHilbertValue lambda 2 4 = 4) :
    Module.finrank ℝ (leftApolarKernel lambda 2 4) = 2 := by
  have hrank := (apolarPairingAt lambda 2 4).finrank_range_add_finrank_ker
  rw [finrank_form_two] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 2 4)) = 4 at h2
  rw [h2] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 2 4)) = 2
  omega

theorem finrank_leftApolarKernel_three_of_hilbert_eq_four
    {lambda : ApolarFunctional}
    (h3 : apolarHilbertValue lambda 3 3 = 4) :
    Module.finrank ℝ (leftApolarKernel lambda 3 3) = 6 := by
  have hrank := (apolarPairingAt lambda 3 3).finrank_range_add_finrank_ker
  rw [finrank_form_three] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 3 3)) = 4 at h3
  rw [h3] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 3 3)) = 6
  omega

def degreeTwoApolarBasis44
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4) :
    Module.Basis (Fin 2) ℝ (leftApolarKernel lambda 2 4) :=
  Module.finBasisOfFinrankEq ℝ (leftApolarKernel lambda 2 4)
    (finrank_leftApolarKernel_two_of_hilbert_eq_four h2)

def degreeTwoApolarQuadrics44
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4) : Fin 2 → Form 2 :=
  fun i ↦ (degreeTwoApolarBasis44 lambda h2 i).1

theorem degreeTwoApolarQuadrics44_mem
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4) (i : Fin 2) :
    degreeTwoApolarQuadrics44 lambda h2 i ∈
      leftApolarKernel lambda 2 4 :=
  (degreeTwoApolarBasis44 lambda h2 i).2

theorem degreeTwoApolarQuadrics44_linearIndependent
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4) :
    LinearIndependent ℝ (degreeTwoApolarQuadrics44 lambda h2) := by
  exact (degreeTwoApolarBasis44 lambda h2).linearIndependent.map'
    (leftApolarKernel lambda 2 4).subtype
    (Submodule.ker_subtype _)

def quadricPairLinearCombination (q : Fin 2 → Form 2) :
    (Fin 2 → Form 1) →ₗ[ℝ] Form 3 where
  toFun ell := formMul (q 0) (ell 0) + formMul (q 1) (ell 1)
  map_add' := by
    intro ell m
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r ell
    simp [formMul_smul_right]

theorem quadricPairLinearCombination_range_le_apolarKernel
    {lambda : ApolarFunctional} {q : Fin 2 → Form 2}
    (hq : ∀ i, q i ∈ leftApolarKernel lambda 2 4) :
    LinearMap.range (quadricPairLinearCombination q) ≤
      leftApolarKernel lambda 3 3 := by
  rintro _ ⟨ell, rfl⟩
  exact (leftApolarKernel lambda 3 3).add_mem
    (formMul_mem_leftApolarKernel (q 0) (ell 0) (hq 0))
    (formMul_mem_leftApolarKernel (q 1) (ell 1) (hq 1))

theorem range_quadricPairLinearCombination_eq_apolarKernel_44
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (h3 : apolarHilbertValue lambda 3 3 = 4)
    (hcoprime : ¬ QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 lambda h2)) :
    LinearMap.range (quadricPairLinearCombination
        (degreeTwoApolarQuadrics44 lambda h2)) =
      leftApolarKernel lambda 3 3 := by
  let q := degreeTwoApolarQuadrics44 lambda h2
  let T := quadricPairLinearCombination q
  have hTinj : Function.Injective T := by
    exact quadraticPair_linearRelationMap_injective
      (degreeTwoApolarQuadrics44_linearIndependent lambda h2) hcoprime
  have hle : LinearMap.range T ≤ leftApolarKernel lambda 3 3 := by
    exact quadricPairLinearCombination_range_le_apolarKernel
      (fun i ↦ degreeTwoApolarQuadrics44_mem lambda h2 i)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hrange : Module.finrank ℝ (LinearMap.range T) = 6 := by
    rw [LinearMap.finrank_range_of_inj hTinj]
    rw [Module.finrank_pi_fintype]
    simp [finrank_form_one]
  rw [hrange, finrank_leftApolarKernel_three_of_hilbert_eq_four h3]

end TernarySextic
