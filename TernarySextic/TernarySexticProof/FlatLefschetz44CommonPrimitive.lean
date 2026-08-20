import TernarySextic.TernarySexticProof.ApolarHilbertBurch44CommonNormalized
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurch233

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section

namespace TernarySextic

/-! The primitive homogeneous Hilbert--Burch matrix for the tagged
common-factor `(2,2,3)` branch. -/

private theorem dehomogenize_divisor_ne_zero_flat44Common
    {d : ℕ} {P : HomogeneousPolynomial} {f : Form d}
    (hf : f ≠ 0) (hP : P ∣ homogenizeForm f) :
    dehomogenizeHomPoly P ≠ 0 := by
  intro hzero
  obtain ⟨A, hA⟩ := hP
  apply hf
  apply Subtype.ext
  have h := congrArg dehomogenizeHomPoly hA
  simp only [map_mul, dehomogenize_homogenizeForm] at h
  rw [hzero, zero_mul] at h
  simpa using h

private theorem quotient_totalDegree_eq_flat44Common
    {F P A : HomogeneousPolynomial} (hF : F = P * A)
    (hFne : F ≠ 0) (hPne : P ≠ 0) :
    F.totalDegree = P.totalDegree + A.totalDegree := by
  have hAne : A ≠ 0 := by
    intro hzero
    apply hFne
    simp [hF, hzero]
  rw [hF, MvPolynomial.totalDegree_mul_of_isDomain hPne hAne]

/-- If all three tagged generators have a common linear factor, then so
does every cubic in the flat apolar kernel. -/
theorem cubicApolarKernel_commonFactor_of_flat44Common_generators
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (D : Flat44CommonGeneratorData lambda h2)
    (ell : Form 1) (hell : ell ≠ 0)
    (a : Fin 2 → Form 1) (g : Form 2)
    (hq : ∀ i : Fin 2,
      degreeTwoApolarQuadrics44 lambda h2 i = formMul ell (a i))
    (hf : D.cubic = formMul ell g) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  refine ⟨ell, hell, ?_⟩
  intro f hfk
  have hsup : f ∈
      LinearMap.range
          (quadraticPairProductMap
            (degreeTwoApolarQuadrics44 lambda h2)) ⊔
        ℝ ∙ D.cubic := by
    rw [← D.cubicKernel_eq]
    exact hfk
  rw [Submodule.mem_sup] at hsup
  obtain ⟨y, hy, z, hz, hyz⟩ := hsup
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨linearPairProductMap a v + c • g, ?_⟩
  rw [← hyz, ← hc]
  apply Subtype.ext
  simp [quadraticPairProductMap, linearPairProductMap,
    hq, hf, formMul, MvPolynomial.smul_eq_C_mul]
  ring

/-- The normalized relation identifies the complementary cubic with the
cofactor-weighted sum of its two quadratic coefficients. -/
theorem flat44Common_cubic_eq_cofactorCombination
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    D.cubic =
      formMul (D.cofactor 0) (R.quadraticCoefficient 0) +
        formMul (D.cofactor 1) (R.quadraticCoefficient 1) := by
  apply Subtype.ext
  have hell : D.ell.1 ≠ 0 := by
    intro hzero
    exact D.ell_ne_zero (Subtype.ext hzero)
  have h := congrArg Subtype.val R.relation
  simp only [mixedGeneratorRelationMap44Common_apply] at h
  have hprod : D.ell.1 * D.cubic.1 =
      D.ell.1 *
        ((D.cofactor 0).1 * (R.quadraticCoefficient 0).1 +
          (D.cofactor 1).1 * (R.quadraticCoefficient 1).1) := by
    simp [D.quadratic_factor, formMul] at h
    linear_combination -h
  have hcanceled := mul_left_cancel₀ hell hprod
  simpa [formMul] using hcanceled

def flat44CommonHomogeneousGenerators
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2) :
    Fin 3 → HomogeneousPolynomial :=
  ![homogenizeForm (degreeTwoApolarQuadrics44 lambda h2 0),
    homogenizeForm (degreeTwoApolarQuadrics44 lambda h2 1),
    homogenizeForm D.cubic]

def flat44CommonHomogeneousFirstColumn
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2) :
    Fin 3 → HomogeneousPolynomial :=
  ![homogenizeForm (D.cofactor 1),
    -homogenizeForm (D.cofactor 0), 0]

def flat44CommonHomogeneousSecondColumn
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    Fin 3 → HomogeneousPolynomial :=
  ![homogenizeForm (R.quadraticCoefficient 0),
    homogenizeForm (R.quadraticCoefficient 1),
    -homogenizeForm D.ell]

/-- The maximal minors of the explicit mixed-degree matrix are exactly the
chosen `(2,2,3)` generators. -/
theorem flat44Common_cross_eq_generators
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (R : Flat44CommonNormalizedRelationData lambda h2 D) :
    koszulCross3 (flat44CommonHomogeneousFirstColumn D)
        (flat44CommonHomogeneousSecondColumn D R) =
      flat44CommonHomogeneousGenerators D := by
  funext i
  fin_cases i
  · have hq := congrArg (@homogenizeForm 2) (D.quadratic_factor 0)
    simpa [flat44CommonHomogeneousFirstColumn,
      flat44CommonHomogeneousSecondColumn,
      flat44CommonHomogeneousGenerators, koszulCross3,
      mul_comm] using hq.symm
  · have hq := congrArg (@homogenizeForm 2) (D.quadratic_factor 1)
    simpa [flat44CommonHomogeneousFirstColumn,
      flat44CommonHomogeneousSecondColumn,
      flat44CommonHomogeneousGenerators, koszulCross3,
      mul_comm] using hq.symm
  · have hf := congrArg (@homogenizeForm 3)
      (flat44Common_cubic_eq_cofactorCombination D R)
    simpa [flat44CommonHomogeneousFirstColumn,
      flat44CommonHomogeneousSecondColumn,
      flat44CommonHomogeneousGenerators, koszulCross3,
      add_comm, mul_comm] using hf.symm

/-- Projective gcd-freeness makes the tagged common-factor generator
vector primitive.  A common divisor has degree zero, one, or two; degree
one would factor the whole cubic apolar kernel, and degree two would make
the independent quadratic pair proportional. -/
theorem flat44CommonHomogeneousGenerators_isPrimitive
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 4}
    (D : Flat44CommonGeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    IsPrimitiveVector (flat44CommonHomogeneousGenerators D) := by
  intro P hP
  let q := degreeTwoApolarQuadrics44 lambda h2
  have hqLI : LinearIndependent ℝ q :=
    degreeTwoApolarQuadrics44_linearIndependent lambda h2
  have hq0ne : q 0 ≠ 0 := LinearIndependent.ne_zero 0 hqLI
  have hQ0ne : homogenizeForm (q 0) ≠ 0 := by
    intro hzero
    exact hq0ne (homogenizeForm_injective 2 (by simpa using hzero))
  have hP0 : P ∣ homogenizeForm (q 0) := by
    simpa [flat44CommonHomogeneousGenerators, q] using hP 0
  have hPne : P ≠ 0 := by
    intro hzero
    obtain ⟨A, hA⟩ := hP 0
    apply hQ0ne
    simpa [flat44CommonHomogeneousGenerators, q, hzero] using hA
  have hPdegreeLe : P.totalDegree ≤ 2 := by
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      hP0 hQ0ne
    have hdegree : (homogenizeForm (q 0)).totalDegree = 2 :=
      (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ0ne
    rwa [hdegree] at hle
  rcases (show P.totalDegree = 0 ∨ P.totalDegree = 1 ∨
      P.totalDegree = 2 by omega) with hdeg0 | hdeg1 | hdeg2
  · have hPC : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hcne : P.coeff 0 ≠ 0 := by
      intro hc
      apply hPne
      rw [hPC, hc]
      simp
    rw [hPC]
    exact (isUnit_iff_ne_zero.mpr hcne).map MvPolynomial.C
  · choose A hA using hP
    have hA0 : homogenizeForm (q 0) = P * A 0 := by
      simpa [flat44CommonHomogeneousGenerators, q] using hA 0
    have hA1 : homogenizeForm (q 1) = P * A 1 := by
      simpa [flat44CommonHomogeneousGenerators, q] using hA 1
    have hA2 : homogenizeForm D.cubic = P * A 2 := by
      simpa [flat44CommonHomogeneousGenerators] using hA 2
    have hAdegree0 : (A 0).totalDegree = 1 := by
      have h := quotient_totalDegree_eq_flat44Common hA0 hQ0ne hPne
      rw [(homogenizeForm_isHomogeneous (q 0)).totalDegree hQ0ne,
        hdeg1] at h
      omega
    have hq1ne : q 1 ≠ 0 := LinearIndependent.ne_zero 1 hqLI
    have hQ1ne : homogenizeForm (q 1) ≠ 0 := by
      intro hzero
      exact hq1ne (homogenizeForm_injective 2 (by simpa using hzero))
    have hAdegree1 : (A 1).totalDegree = 1 := by
      have h := quotient_totalDegree_eq_flat44Common hA1 hQ1ne hPne
      rw [(homogenizeForm_isHomogeneous (q 1)).totalDegree hQ1ne,
        hdeg1] at h
      omega
    have hfne : D.cubic ≠ 0 := by
      intro hzero
      apply D.cubic_not_pairRange
      rw [hzero]
      exact (LinearMap.range
        (quadraticPairProductMap q)).zero_mem
    have hFne : homogenizeForm D.cubic ≠ 0 := by
      intro hzero
      exact hfne (homogenizeForm_injective 3 (by simpa using hzero))
    have hAdegree2 : (A 2).totalDegree = 2 := by
      have h := quotient_totalDegree_eq_flat44Common hA2 hFne hPne
      rw [(homogenizeForm_isHomogeneous D.cubic).totalDegree hFne,
        hdeg1] at h
      omega
    let ell : Form 1 := ⟨dehomogenizeHomPoly P,
      (totalDegree_dehomogenizeHomPoly_le P).trans_eq hdeg1⟩
    let a : Fin 2 → Form 1 :=
      ![⟨dehomogenizeHomPoly (A 0),
          (totalDegree_dehomogenizeHomPoly_le (A 0)).trans_eq hAdegree0⟩,
        ⟨dehomogenizeHomPoly (A 1),
          (totalDegree_dehomogenizeHomPoly_le (A 1)).trans_eq hAdegree1⟩]
    let g : Form 2 := ⟨dehomogenizeHomPoly (A 2),
      (totalDegree_dehomogenizeHomPoly_le (A 2)).trans_eq hAdegree2⟩
    have hell : ell ≠ 0 := by
      intro hzero
      exact (dehomogenize_divisor_ne_zero_flat44Common hq0ne
        ⟨A 0, hA0⟩) (congrArg Subtype.val hzero)
    have hqfactor : ∀ i : Fin 2, q i = formMul ell (a i) := by
      intro i
      apply Subtype.ext
      fin_cases i
      · have h := congrArg dehomogenizeHomPoly hA0
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [ell, a, formMul] using h
      · have h := congrArg dehomogenizeHomPoly hA1
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [ell, a, formMul] using h
    have hffactor : D.cubic = formMul ell g := by
      apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hA2
      simp only [map_mul, dehomogenize_homogenizeForm] at h
      simpa [ell, g, formMul] using h
    exact (hnoCommon
      (cubicApolarKernel_commonFactor_of_flat44Common_generators
        lambda h2 D ell hell a g hqfactor hffactor)).elim
  · choose A hA using hP
    have hA0 : homogenizeForm (q 0) = P * A 0 := by
      simpa [flat44CommonHomogeneousGenerators, q] using hA 0
    have hA1 : homogenizeForm (q 1) = P * A 1 := by
      simpa [flat44CommonHomogeneousGenerators, q] using hA 1
    have hA0degree : (A 0).totalDegree = 0 := by
      have h := quotient_totalDegree_eq_flat44Common hA0 hQ0ne hPne
      rw [(homogenizeForm_isHomogeneous (q 0)).totalDegree hQ0ne,
        hdeg2] at h
      omega
    have hq1ne : q 1 ≠ 0 := LinearIndependent.ne_zero 1 hqLI
    have hQ1ne : homogenizeForm (q 1) ≠ 0 := by
      intro hzero
      exact hq1ne (homogenizeForm_injective 2 (by simpa using hzero))
    have hA1degree : (A 1).totalDegree = 0 := by
      have h := quotient_totalDegree_eq_flat44Common hA1 hQ1ne hPne
      rw [(homogenizeForm_isHomogeneous (q 1)).totalDegree hQ1ne,
        hdeg2] at h
      omega
    have hA0C : A 0 = MvPolynomial.C ((A 0).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA0degree
    have hA1C : A 1 = MvPolynomial.C ((A 1).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA1degree
    let c0 : ℝ := (A 0).coeff 0
    let c1 : ℝ := (A 1).coeff 0
    have hc0ne : c0 ≠ 0 := by
      intro hzero
      apply hQ0ne
      rw [hA0, hA0C]
      simp [c0, hzero]
    have hqSmul : q 1 = (c1 / c0) • q 0 := by
      apply homogenizeForm_injective 2
      rw [hA1, homogenizeForm_smul, hA0, hA0C, hA1C]
      change P * MvPolynomial.C c1 =
        MvPolynomial.C (c1 / c0) * (P * MvPolynomial.C c0)
      have hc : c1 / c0 * c0 = c1 := div_mul_cancel₀ c1 hc0ne
      calc
        P * MvPolynomial.C c1 =
            P * MvPolynomial.C (c1 / c0 * c0) := by rw [hc]
        _ = MvPolynomial.C (c1 / c0) *
            (P * MvPolynomial.C c0) := by rw [map_mul]; ring
    let coeff : Fin 2 → ℝ := ![c1 / c0, -1]
    have hrel : ∑ i : Fin 2, coeff i • q i = 0 := by
      rw [Fin.sum_univ_two]
      simp [coeff, hqSmul, smul_smul]
    have hzero :=
      Fintype.linearIndependent_iff.mp hqLI coeff hrel (1 : Fin 2)
    simp [coeff] at hzero

end TernarySextic
