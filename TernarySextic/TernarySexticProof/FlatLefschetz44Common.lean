import TernarySextic.TernarySexticProof.FlatLefschetz44CommonRegular
import TernarySextic.TernarySexticProof.FlatLefschetz

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section

namespace TernarySextic

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_homogeneousSubmodule_flat44Common
    (f : HomogeneousPolynomial) (n : ℕ) :
    ((DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) :
      HomogeneousPolynomial) = MvPolynomial.homogeneousComponent n f := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  let E : DirectSum.Decomposition
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) := inferInstance
  have hE : E = MvPolynomial.decomposition := Subsingleton.elim _ _
  change (E.decompose' f n).1 = MvPolynomial.homogeneousComponent n f
  rw [hE]
  exact MvPolynomial.decomposition.decompose'_apply f n

private theorem homogeneousComponent_two_mul_cubic_eq_zero_flat44Common
    (a f : HomogeneousPolynomial) (hf : f.IsHomogeneous 3) :
    MvPolynomial.homogeneousComponent 2 (a * f) = 0 := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_not_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := f) hf (by omega : ¬ 3 ≤ 2)
  rwa [coe_decompose_homogeneousSubmodule_flat44Common] at h

/-- The quadratic piece of the tagged `(2,2,3)` homogeneous ideal is
exactly the real span of its two quadratic generators. -/
theorem eq_sum_C_mul_quadratics_of_mem_flat44Common_homogeneousIdeal
    {q0 q1 f p : HomogeneousPolynomial}
    (hq0 : q0.IsHomogeneous 2) (hq1 : q1.IsHomogeneous 2)
    (hf : f.IsHomogeneous 3) (hp : p.IsHomogeneous 2)
    (hmem : p ∈ homogeneousHilbertBurchIdeal ![q0, q1, f]) :
    ∃ c : Fin 2 → ℝ,
      p = MvPolynomial.C (c 0) * q0 +
        MvPolynomial.C (c 1) * q1 := by
  obtain ⟨a, ha⟩ := mem_homogeneousHilbertBurchIdeal_iff.mp hmem
  let c : Fin 2 → ℝ :=
    ![MvPolynomial.coeff 0 (a 0), MvPolynomial.coeff 0 (a 1)]
  refine ⟨c, ?_⟩
  calc
    p = MvPolynomial.homogeneousComponent 2 p := by
      symm
      simpa using MvPolynomial.homogeneousComponent_of_mem hp
    _ = MvPolynomial.homogeneousComponent 2
        (koszulDot3 ![q0, q1, f] a) := by rw [ha]
    _ = MvPolynomial.homogeneousComponent 2 (a 0 * q0) +
        MvPolynomial.homogeneousComponent 2 (a 1 * q1) +
        MvPolynomial.homogeneousComponent 2 (a 2 * f) := by
      simp [koszulDot3, mul_comm, map_add]
    _ = MvPolynomial.C (c 0) * q0 +
        MvPolynomial.C (c 1) * q1 := by
      rw [homogeneousComponent_two_mul_right_of_isHomogeneous_two
          (a 0) q0 hq0,
        homogeneousComponent_two_mul_right_of_isHomogeneous_two
          (a 1) q1 hq1,
        homogeneousComponent_two_mul_cubic_eq_zero_flat44Common
          (a 2) f hf,
        add_zero]
      rfl

/-- The common-factor flat `(4,4)` branch admits a flat Lefschetz form
once the structural gcd-free hypothesis excludes a common factor of the
whole cubic apolar kernel. -/
theorem exists_flatLefschetzForm_44_commonFactor
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (h3 : apolarHilbertValue lambda 3 3 = 4)
    (hcommon : QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 lambda h2))
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  obtain ⟨D⟩ := exists_flat44CommonGeneratorData lambda h2 h3 hcommon
  obtain ⟨R⟩ :=
    exists_flat44CommonNormalizedRelationData lambda h2 D hnoCommon
  obtain ⟨ellH, hellH⟩ :=
    exists_flat44Common_homogeneous_regular_form D R hnoCommon
  obtain ⟨ell, hell⟩ :=
    exists_form_homogenizeForm_eq_of_isHomogeneous ellH.2
  let q := degreeTwoApolarQuadrics44 lambda h2
  have hcolon : flatApolarColon23 lambda ell =
      leftApolarKernel lambda 2 4 := by
    apply le_antisymm
    · intro p hpColon
      change formMul p ell ∈ leftApolarKernel lambda 3 3 at hpColon
      have hsup : formMul p ell ∈
          LinearMap.range (quadraticPairProductMap q) ⊔
            ℝ ∙ D.cubic := by
        rw [← D.cubicKernel_eq]
        exact hpColon
      rw [Submodule.mem_sup] at hsup
      obtain ⟨y, hy, z, hz, hyz⟩ := hsup
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
      have hgen : formMul p ell =
          quadraticPairProductMap q v + c • D.cubic := by
        rw [← hyz, ← hc]
      have hproductMem : ellH.1 * homogenizeForm p ∈
          homogeneousHilbertBurchIdeal
            (flat44CommonHomogeneousGenerators D) := by
        apply mem_homogeneousHilbertBurchIdeal_iff.mpr
        refine ⟨![homogenizeForm (v 0), homogenizeForm (v 1),
          MvPolynomial.C c], ?_⟩
        have h := congrArg (@homogenizeForm 3) hgen
        rw [homogenizeForm_formMul] at h
        rw [hell] at h
        simpa [flat44CommonHomogeneousGenerators,
          quadraticPairProductMap, koszulDot3,
          MvPolynomial.smul_eq_C_mul, mul_comm, mul_left_comm,
          add_assoc] using h
      have hpMem : homogenizeForm p ∈
          homogeneousHilbertBurchIdeal
            (flat44CommonHomogeneousGenerators D) := by
        exact mem_of_isSMulRegular_quotient_of_smul_mem hellH
          (by simpa [smul_eq_mul] using hproductMem)
      obtain ⟨c, hc⟩ :=
        eq_sum_C_mul_quadratics_of_mem_flat44Common_homogeneousIdeal
          (homogenizeForm_isHomogeneous (q 0))
          (homogenizeForm_isHomogeneous (q 1))
          (homogenizeForm_isHomogeneous D.cubic)
          (homogenizeForm_isHomogeneous p)
          (by simpa [flat44CommonHomogeneousGenerators, q] using hpMem)
      have hpEq : p = c 0 • q 0 + c 1 • q 1 := by
        apply homogenizeForm_injective 2
        rw [homogenizeForm_add, homogenizeForm_smul,
          homogenizeForm_smul]
        simpa [MvPolynomial.smul_eq_C_mul] using hc
      rw [hpEq]
      exact (leftApolarKernel lambda 2 4).add_mem
        ((leftApolarKernel lambda 2 4).smul_mem (c 0)
          (degreeTwoApolarQuadrics44_mem lambda h2 0))
        ((leftApolarKernel lambda 2 4).smul_mem (c 1)
          (degreeTwoApolarQuadrics44_mem lambda h2 1))
    · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell ?_ hcolon⟩
  exact h2.trans h3.symm

/-- The two quadratic-pair cases combine to give a flat Lefschetz form in
every projectively gcd-free flat `(4,4)` apolar algebra. -/
theorem exists_flatLefschetzForm_44_of_no_cubicCommonFactor
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (h3 : apolarHilbertValue lambda 3 3 = 4)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  by_cases hquadraticCommon : QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 lambda h2)
  · exact exists_flatLefschetzForm_44_commonFactor
      lambda h2 h3 hquadraticCommon hnoCommon
  · exact exists_flatLefschetzForm_44 lambda h2 h3 hquadraticCommon

end TernarySextic
