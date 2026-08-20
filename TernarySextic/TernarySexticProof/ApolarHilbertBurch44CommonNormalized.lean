import TernarySextic.TernarySexticProof.ApolarHilbertBurch44CommonRelations
import TernarySextic.TernarySexticProof.FlatLefschetz55

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! Normalization of the second Hilbert--Burch column in the common-factor
flat `(4,4)` branch. -/

private theorem flat44Common_cubic_ne_zero
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2) :
    D.cubic ≠ 0 := by
  intro hzero
  apply D.cubic_not_pairRange
  rw [hzero]
  exact (LinearMap.range
    (quadraticPairProductMap
      (degreeTwoApolarQuadrics44 lambda h2))).zero_mem

/-- If the complementary cubic is also divisible by the common quadratic
factor, then the entire cubic apolar kernel has that common factor. -/
theorem cubicApolarKernel_commonFactor_of_flat44Common_cubicFactor
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (g : Form 2) (hfg : D.cubic = formMul D.ell g) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  refine ⟨D.ell, D.ell_ne_zero, ?_⟩
  intro f hf
  have hsup : f ∈
      LinearMap.range
          (quadraticPairProductMap
            (degreeTwoApolarQuadrics44 lambda h2)) ⊔
        ℝ ∙ D.cubic := by
    rw [← D.cubicKernel_eq]
    exact hf
  rw [Submodule.mem_sup] at hsup
  obtain ⟨y, hy, z, hz, hyz⟩ := hsup
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨linearPairProductMap D.cofactor v + c • g, ?_⟩
  rw [← hyz, ← hc]
  apply Subtype.ext
  simp [quadraticPairProductMap, linearPairProductMap,
    D.quadratic_factor, hfg, formMul,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- In the gcd-free branch, the complementary cubic is not divisible by
the common quadratic factor. -/
theorem flat44Common_cubic_not_dvd_factor
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ¬ homogenizeForm D.ell ∣ homogenizeForm D.cubic := by
  intro hdiv
  obtain ⟨w, hw⟩ := hdiv
  have hLne : homogenizeForm D.ell ≠ 0 := by
    intro hzero
    exact D.ell_ne_zero
      (homogenizeForm_injective 1 (by simpa using hzero))
  have hFne : homogenizeForm D.cubic ≠ 0 := by
    intro hzero
    exact flat44Common_cubic_ne_zero D
      (homogenizeForm_injective 3 (by simpa using hzero))
  have hwne : w ≠ 0 := by
    intro hzero
    apply hFne
    rw [hw, hzero, mul_zero]
  have hwDegree : w.totalDegree = 2 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hLne hwne
    have hLDegree : (homogenizeForm D.ell).totalDegree = 1 :=
      (homogenizeForm_isHomogeneous D.ell).totalDegree hLne
    have hFDegree : (homogenizeForm D.cubic).totalDegree = 3 :=
      (homogenizeForm_isHomogeneous D.cubic).totalDegree hFne
    rw [← hw, hLDegree, hFDegree] at hmul
    omega
  let g : Form 2 := ⟨dehomogenizeHomPoly w,
    (totalDegree_dehomogenizeHomPoly_le w).trans (by omega)⟩
  have hfg : D.cubic = formMul D.ell g := by
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hw
    simp only [map_mul, dehomogenize_homogenizeForm] at h
    simpa [g, formMul] using h
  exact hnoCommon
    (cubicApolarKernel_commonFactor_of_flat44Common_cubicFactor
      lambda h2 D g hfg)

/-- A normalized second column for the tagged `(2,2,3)` presentation. -/
structure Flat44CommonNormalizedRelationData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2) where
  quadraticCoefficient : Fin 2 → Form 2
  relation : mixedGeneratorRelationMap44Common lambda h2 D
    (quadraticCoefficient, -D.ell) = 0

/-- Gcd-freeness forces the nonzero linear coefficient of a mixed relation
to be a scalar multiple of the common factor, after which the relation can
be normalized to have last entry `-ell`. -/
theorem exists_flat44CommonNormalizedRelationData
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    Nonempty (Flat44CommonNormalizedRelationData lambda h2 D) := by
  obtain ⟨A, s, hsne, hrel⟩ :=
    exists_mixedRelation44Common_linear_ne_zero lambda h2 D
  have hsSpan : s ∈ ℝ ∙ D.ell := by
    by_contra hsNotSpan
    let pair : Fin 2 → Form 1 := ![s, D.ell]
    have hpairLI : LinearIndependent ℝ pair := by
      rw [linearIndependent_fin2]
      refine ⟨D.ell_ne_zero, ?_⟩
      intro c hc
      apply hsNotSpan
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c, hc⟩
    have hcoprime : IsRelPrime
        (homogenizeForm D.ell) (homogenizeForm s) := by
      exact (homogenizedLinearPair_isRelPrime hpairLI).symm
    have hdivProduct : homogenizeForm D.ell ∣
        homogenizeForm D.cubic * homogenizeForm s := by
      refine ⟨-(homogenizeForm
        (linearPairQuadraticProductMap D.cofactor A)), ?_⟩
      have h := congrArg (@homogenizeForm 4) hrel
      simp only [mixedGeneratorRelationMap44Common_apply,
        homogenizeForm_add, homogenizeForm_formMul] at h
      have hfactor :
        homogenizeForm D.ell *
              homogenizeForm
                (linearPairQuadraticProductMap D.cofactor A) +
            homogenizeForm D.cubic * homogenizeForm s = 0 := by
        calc
          homogenizeForm D.ell *
                homogenizeForm
                  (linearPairQuadraticProductMap D.cofactor A) +
              homogenizeForm D.cubic * homogenizeForm s =
            homogenizeForm
                (degreeTwoApolarQuadrics44 lambda h2 0) *
                  homogenizeForm (A 0) +
              homogenizeForm
                  (degreeTwoApolarQuadrics44 lambda h2 1) *
                  homogenizeForm (A 1) +
              homogenizeForm D.cubic * homogenizeForm s := by
            simp [linearPairQuadraticProductMap,
              D.quadratic_factor]
            ring
          _ = 0 := by simpa using h
      calc
        homogenizeForm D.cubic * homogenizeForm s =
            -(homogenizeForm D.ell *
              homogenizeForm
                (linearPairQuadraticProductMap D.cofactor A)) := by
          linear_combination hfactor
        _ = homogenizeForm D.ell *
            -homogenizeForm
              (linearPairQuadraticProductMap D.cofactor A) := by ring
    have hdivCubic : homogenizeForm D.ell ∣ homogenizeForm D.cubic :=
      hcoprime.dvd_of_dvd_mul_right hdivProduct
    exact (flat44Common_cubic_not_dvd_factor D hnoCommon) hdivCubic
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsSpan
  have hcne : c ≠ 0 := by
    intro hzero
    apply hsne
    rw [← hc, hzero, zero_smul]
  let A' : Fin 2 → Form 2 := fun i ↦ (-c⁻¹) • A i
  have hpair : (A', -D.ell) =
      (-c⁻¹) • (A, s) := by
    apply Prod.ext
    · funext i
      rfl
    · change -D.ell = (-c⁻¹) • s
      rw [← hc, smul_smul]
      simp [hcne]
  refine ⟨{ quadraticCoefficient := A', relation := ?_ }⟩
  rw [hpair, map_smul, hrel, smul_zero]

end TernarySextic
