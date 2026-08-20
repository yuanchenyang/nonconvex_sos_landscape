import TernarySextic.TernarySexticProof.ApolarHilbertBurch44Common
import TernarySextic.TernarySexticProof.QuadraticPairDegreeFour

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace TernarySextic

/-! Relations among the tagged `(2,2,3)` generators in the common-factor
flat `(4,4)` branch. -/

/-- Multiply the two quadratic generators by quadratic coefficients and
the complementary cubic generator by a linear coefficient. -/
def mixedGeneratorRelationMap44Common
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2) :
    ((Fin 2 → Form 2) × Form 1) →ₗ[ℝ] Form 4 where
  toFun x :=
    formMul (degreeTwoApolarQuadrics44 lambda h2 0) (x.1 0) +
      formMul (degreeTwoApolarQuadrics44 lambda h2 1) (x.1 1) +
      formMul D.cubic x.2
  map_add' := by
    intro x y
    apply Subtype.ext
    simp [formMul]
    ring
  map_smul' := by
    intro r x
    apply Subtype.ext
    simp [formMul]

@[simp] theorem mixedGeneratorRelationMap44Common_apply
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (x : (Fin 2 → Form 2) × Form 1) :
    mixedGeneratorRelationMap44Common lambda h2 D x =
      formMul (degreeTwoApolarQuadrics44 lambda h2 0) (x.1 0) +
        formMul (degreeTwoApolarQuadrics44 lambda h2 1) (x.1 1) +
        formMul D.cubic x.2 := rfl

theorem mixedGeneratorRelationMap44Common_range_le_apolarKernel
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2) :
    LinearMap.range (mixedGeneratorRelationMap44Common lambda h2 D) ≤
      leftApolarKernel lambda 4 2 := by
  rintro _ ⟨x, rfl⟩
  apply (leftApolarKernel lambda 4 2).add_mem
  · apply (leftApolarKernel lambda 4 2).add_mem
    · exact formMul_mem_leftApolarKernel
        (degreeTwoApolarQuadrics44 lambda h2 0) (x.1 0)
        (degreeTwoApolarQuadrics44_mem lambda h2 0)
    · exact formMul_mem_leftApolarKernel
        (degreeTwoApolarQuadrics44 lambda h2 1) (x.1 1)
        (degreeTwoApolarQuadrics44_mem lambda h2 1)
  · exact formMul_mem_leftApolarKernel D.cubic x.2 D.cubic_mem

/-- The mixed `(2,2,3)` generators have at least four independent
degree-four relations. -/
theorem finrank_ker_mixedGeneratorRelationMap44Common_ge_four
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2) :
    4 ≤ Module.finrank ℝ
      (LinearMap.ker (mixedGeneratorRelationMap44Common lambda h2 D)) := by
  let T := mixedGeneratorRelationMap44Common lambda h2 D
  change 4 ≤ Module.finrank ℝ (LinearMap.ker T)
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ 11 := by
    exact (Submodule.finrank_mono
      (mixedGeneratorRelationMap44Common_range_le_apolarKernel
        lambda h2 D)).trans_eq
      (finrank_leftApolarKernel_four_of_hilbert_eq_four h2)
  have hranknull := T.finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ ((Fin 2 → Form 2) × Form 1) = 15 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype,
      finrank_form_two, finrank_form_one]
    norm_num
  rw [hdomain] at hranknull
  omega

/-- Some degree-four relation uses the complementary cubic with a nonzero
linear coefficient.  The three relations not involving it are precisely
the degree-one Koszul multiples of the two linear cofactors. -/
theorem exists_mixedRelation44Common_linear_ne_zero
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2) :
    ∃ A : Fin 2 → Form 2, ∃ s : Form 1,
      s ≠ 0 ∧ mixedGeneratorRelationMap44Common lambda h2 D (A, s) = 0 := by
  let T := mixedGeneratorRelationMap44Common lambda h2 D
  by_contra hnone
  push Not at hnone
  have hlinearZero : ∀ x : LinearMap.ker T, x.1.2 = 0 := by
    intro x
    by_contra hs
    exact (hnone x.1.1 x.1.2 hs) x.2
  let J : LinearMap.ker T →ₗ[ℝ]
      LinearMap.ker (linearPairQuadraticProductMap D.cofactor) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [LinearMap.mem_ker]
        apply formMulLeft_injective D.ell_ne_zero
        change formMul D.ell
            (linearPairQuadraticProductMap D.cofactor x.1.1) =
          formMul D.ell (0 : Form 3)
        calc
          formMul D.ell
              (linearPairQuadraticProductMap D.cofactor x.1.1) =
              formMul (degreeTwoApolarQuadrics44 lambda h2 0)
                  (x.1.1 0) +
                formMul (degreeTwoApolarQuadrics44 lambda h2 1)
                  (x.1.1 1) := by
            apply Subtype.ext
            simp [linearPairQuadraticProductMap,
              D.quadratic_factor, formMul]
            ring
          _ = 0 := by
            have hx := x.2
            rw [LinearMap.mem_ker,
              mixedGeneratorRelationMap44Common_apply,
              hlinearZero x] at hx
            simpa using hx
          _ = formMul D.ell (0 : Form 3) := by simp⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  have hJinj : Function.Injective J := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hxy
    · rw [hlinearZero x, hlinearZero y]
  have hdimLe := LinearMap.finrank_le_finrank_of_injective hJinj
  have htarget : Module.finrank ℝ
      (LinearMap.ker (linearPairQuadraticProductMap D.cofactor)) = 3 := by
    rw [linearPairQuadraticProductMap_ker_eq_range_koszul
        D.cofactor_linearIndependent,
      LinearMap.finrank_range_of_inj
        (linearPairQuadraticKoszulMap_injective
          D.cofactor_linearIndependent),
      finrank_form_one]
  rw [htarget] at hdimLe
  have hdimGe :=
    finrank_ker_mixedGeneratorRelationMap44Common_ge_four lambda h2 D
  change 4 ≤ Module.finrank ℝ (LinearMap.ker T) at hdimGe
  omega

end TernarySextic
