import TernarySextic.TernarySexticProof.GcdFreeApolar55
import TernarySextic.TernarySexticProof.GcdFreeApolar
import TernarySextic.TernarySexticProof.SmallApolarGrowthOne
import TernarySextic.TernarySexticProof.SmallApolarGrowthTwo
import TernarySextic.TernarySexticProof.SmallApolarGrowth33
import TernarySextic.TernarySexticProof.LinearPairProducts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Small numerical and equality cases for the Hilbert function of a
ternary sextic apolar algebra. -/

/-- The four numerical cases left once the degree-two and degree-three
Hilbert values are known to be nondecreasing and bounded by five. -/
theorem small_apolar_hilbert_cases_of_bounds
    {h2 h3 : ℕ} (hlow : 3 ≤ h2) (hmono : h2 ≤ h3)
    (hsmall : h3 ≤ 5) (hflat3 : h2 = 3 → h3 = 3)
    (hnot45 : ¬ (h2 = 4 ∧ h3 = 5)) :
    (h2 = 3 ∧ h3 = 3) ∨
      (h2 = 4 ∧ h3 = 4) ∨
      (h2 = 5 ∧ h3 = 5) := by
  omega

/-- Without excluding the exceptional growth step, the numerical list has
four cases. -/
theorem small_apolar_hilbert_cases_of_bounds_with_exception
    {h2 h3 : ℕ} (hlow : 3 ≤ h2) (hmono : h2 ≤ h3)
    (hsmall : h3 ≤ 5) (hflat3 : h2 = 3 → h3 = 3) :
    (h2 = 3 ∧ h3 = 3) ∨
      (h2 = 4 ∧ h3 = 4) ∨
      (h2 = 4 ∧ h3 = 5) ∨
      (h2 = 5 ∧ h3 = 5) := by
  omega

/-- Essential dimension three supplies the flatness input at the bottom
endpoint, so the numerical classification only needs monotonicity, the
lower bound, the rank-five upper bound, and exclusion of `(4,5)`. -/
theorem small_apolar_hilbert_cases_of_bounds_of_hilbert_one_eq_three
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (hlow : 3 ≤ apolarHilbertValue lambda 2 4)
    (hmono : apolarHilbertValue lambda 2 4 ≤
      apolarHilbertValue lambda 3 3)
    (hsmall : apolarHilbertValue lambda 3 3 ≤ 5)
    (hnot45 : ¬ (apolarHilbertValue lambda 2 4 = 4 ∧
      apolarHilbertValue lambda 3 3 = 5)) :
    (apolarHilbertValue lambda 2 4 = 3 ∧
        apolarHilbertValue lambda 3 3 = 3) ∨
      (apolarHilbertValue lambda 2 4 = 4 ∧
        apolarHilbertValue lambda 3 3 = 4) ∨
      (apolarHilbertValue lambda 2 4 = 5 ∧
        apolarHilbertValue lambda 3 3 = 5) := by
  apply small_apolar_hilbert_cases_of_bounds
    hlow hmono hsmall ?_ hnot45
  intro h2
  have h3le :=
    apolarHilbertValue_three_three_le_three_of_one_five_eq_three_of_two_four_eq_three
      lambda h1 h2
  omega

private theorem linearPairCofactors_independent
    {q : Fin 2 → Form 2} (hqLI : LinearIndependent ℝ q)
    {ell : Form 1}
    {a : Fin 2 → Form 1} (hqa : ∀ i, q i = formMul ell (a i)) :
    LinearIndependent ℝ a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hqcomb : ∑ j : Fin 2, c j • q j = 0 := by
    calc
      ∑ j : Fin 2, c j • q j =
          formMul ell (∑ j : Fin 2, c j • a j) := by
        apply Subtype.ext
        simp only [hqa, Submodule.coe_sum, Submodule.coe_smul,
          formMul_val, MvPolynomial.smul_eq_C_mul]
        simp only [Fin.sum_univ_two]
        ring
      _ = 0 := by rw [hc, formMul_zero_right]
  exact Fintype.linearIndependent_iff.mp hqLI c hqcomb i

private theorem quadricPairKernel_le_cofactorKoszul
    {q : Fin 2 → Form 2} {ell : Form 1} (hell : ell ≠ 0)
    {a : Fin 2 → Form 1} (haLI : LinearIndependent ℝ a)
    (hqa : ∀ i, q i = formMul ell (a i)) :
    LinearMap.ker (quadricPairLinearCombination q) ≤
      ℝ ∙ linearPairKoszul a := by
  intro v hv
  apply linearPairProductMap_ker_le_koszulLine haLI
  rw [LinearMap.mem_ker] at hv ⊢
  apply formMulLeft_injective (b := 2) hell
  calc
    formMul ell (linearPairProductMap a v) =
        quadricPairLinearCombination q v := by
      apply Subtype.ext
      simp only [linearPairProductMap, quadricPairLinearCombination, hqa]
      simp [formMul]
      ring
    _ = 0 := hv
    _ = formMul ell (0 : Form 2) := by simp

/-- The exceptional Hilbert step `(h₂,h₃)=(4,5)` forces the entire
cubic apolar kernel to have a common projective linear factor.  The proof
is elementary: the two quadratic kernel generators must share a factor,
because a coprime pair has six independent linear multiples.  After
factoring them as `ell*a₀, ell*a₁`, the unique Koszul relation of the
independent linear cofactors shows that those multiples have dimension
five, hence fill the five-dimensional cubic kernel. -/
theorem cubicApolarKernel_commonFactor_of_hilbert_four_five
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (h3 : apolarHilbertValue lambda 3 3 = 5) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  let q := degreeTwoApolarQuadrics44 lambda h2
  have hqLI : LinearIndependent ℝ q :=
    degreeTwoApolarQuadrics44_linearIndependent lambda h2
  have hqCommon : QuadraticPairHasCommonLinearFactor q := by
    by_contra hnoCommon
    let T := quadricPairLinearCombination q
    have hTinj : Function.Injective T := by
      intro a b hab
      exact quadraticPair_linearRelationMap_injective hqLI hnoCommon
        (by simpa [T, quadricPairLinearCombination] using hab)
    have hrange : Module.finrank ℝ (LinearMap.range T) = 6 := by
      rw [LinearMap.finrank_range_of_inj hTinj,
        Module.finrank_pi_fintype]
      simp [finrank_form_one]
    have hle : LinearMap.range T ≤ leftApolarKernel lambda 3 3 := by
      exact quadricPairLinearCombination_range_le_apolarKernel
        (fun i ↦ degreeTwoApolarQuadrics44_mem lambda h2 i)
    have hdimLe := Submodule.finrank_mono hle
    rw [hrange, finrank_leftApolarKernel_three_of_hilbert_eq_five h3]
      at hdimLe
    omega
  obtain ⟨ell, hell, a, hqa⟩ := hqCommon
  have haLI : LinearIndependent ℝ a :=
    linearPairCofactors_independent hqLI hqa
  let T := quadricPairLinearCombination q
  have hkerLe : LinearMap.ker T ≤ ℝ ∙ linearPairKoszul a := by
    exact quadricPairKernel_le_cofactorKoszul hell haLI hqa
  have hkerDim : Module.finrank ℝ (LinearMap.ker T) ≤ 1 := by
    calc
      Module.finrank ℝ (LinearMap.ker T) ≤
          Module.finrank ℝ (ℝ ∙ linearPairKoszul a) :=
        Submodule.finrank_mono hkerLe
      _ ≤ 1 := by
        simpa using finrank_span_le_card
          ({linearPairKoszul a} : Set (Fin 2 → Form 1))
  have hrangeLower : 5 ≤ Module.finrank ℝ (LinearMap.range T) := by
    have hrankNullity := T.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 2 → Form 1) = 6 := by
      rw [Module.finrank_pi_fintype]
      simp [finrank_form_one]
    rw [hdomain] at hrankNullity
    omega
  have hle : LinearMap.range T ≤ leftApolarKernel lambda 3 3 := by
    exact quadricPairLinearCombination_range_le_apolarKernel
      (fun i ↦ degreeTwoApolarQuadrics44_mem lambda h2 i)
  have hrangeUpper : Module.finrank ℝ (LinearMap.range T) ≤ 5 := by
    exact (Submodule.finrank_mono hle).trans_eq
      (finrank_leftApolarKernel_three_of_hilbert_eq_five h3)
  have hrangeEq : Module.finrank ℝ (LinearMap.range T) = 5 := by
    omega
  have hrangeKernel : LinearMap.range T =
      leftApolarKernel lambda 3 3 := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [hrangeEq, finrank_leftApolarKernel_three_of_hilbert_eq_five h3]
  refine ⟨ell, hell, ?_⟩
  intro f hf
  have hfRange : f ∈ LinearMap.range T := by
    rw [hrangeKernel]
    exact hf
  obtain ⟨v, hv⟩ := hfRange
  refine ⟨linearPairProductMap a v, ?_⟩
  rw [← hv]
  apply Subtype.ext
  simp only [T, quadricPairLinearCombination, hqa, linearPairProductMap]
  simp [formMul]
  ring

/-- At a first-order critical point, the structural gcd-free hypothesis
therefore rules out the exceptional `(4,5)` Hilbert step. -/
theorem not_hilbert_four_five_of_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    ¬ (apolarHilbertValue (residualFunctional B p u) 2 4 = 4 ∧
      apolarHilbertValue (residualFunctional B p u) 3 3 = 5) := by
  rintro ⟨h2, h3⟩
  exact (no_cubicApolarKernelCommonFactor_of_gcdFree
    hu hfocp hgcdFree)
    (cubicApolarKernel_commonFactor_of_hilbert_four_five
      (residualFunctional B p u) h2 h3)

/-- Excluding a common factor directly excludes the exceptional growth
step and leaves only the three flat Hilbert pairs. -/
theorem small_apolar_hilbert_cases_of_no_commonFactor
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (hlow : 3 ≤ apolarHilbertValue lambda 2 4)
    (hmono : apolarHilbertValue lambda 2 4 ≤
      apolarHilbertValue lambda 3 3)
    (hsmall : apolarHilbertValue lambda 3 3 ≤ 5)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    (apolarHilbertValue lambda 2 4 = 3 ∧
        apolarHilbertValue lambda 3 3 = 3) ∨
      (apolarHilbertValue lambda 2 4 = 4 ∧
        apolarHilbertValue lambda 3 3 = 4) ∨
      (apolarHilbertValue lambda 2 4 = 5 ∧
        apolarHilbertValue lambda 3 3 = 5) := by
  apply small_apolar_hilbert_cases_of_bounds_of_hilbert_one_eq_three
    lambda h1 hlow hmono hsmall
  rintro ⟨h2, h3⟩
  exact hnoCommon
    (cubicApolarKernel_commonFactor_of_hilbert_four_five lambda h2 h3)

/-- Five independent cubic factors in the middle apolar kernel bound the
middle residual Hilbert value by five. -/
theorem residual_apolarHilbertValue_three_three_le_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u) :
    apolarHilbertValue (residualFunctional B p u) 3 3 ≤ 5 := by
  change Module.finrank ℝ
      (LinearMap.range
        (apolarPairingAt (residualFunctional B p u) 3 3)) ≤ 5
  rw [← catalecticantMap_eq_apolarPairingAt]
  exact catalecticantMap_rank_le_five hu hfocp hli

/-- Residual specialization of the small Hilbert classification.  The
rank-five upper bound and exceptional-case exclusion are now discharged
by the first-order critical and gcd-free hypotheses. -/
theorem small_residual_apolar_hilbert_cases_of_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (hlow : 3 ≤
      apolarHilbertValue (residualFunctional B p u) 2 4)
    (hmono : apolarHilbertValue (residualFunctional B p u) 2 4 ≤
      apolarHilbertValue (residualFunctional B p u) 3 3) :
    (apolarHilbertValue (residualFunctional B p u) 2 4 = 3 ∧
        apolarHilbertValue (residualFunctional B p u) 3 3 = 3) ∨
      (apolarHilbertValue (residualFunctional B p u) 2 4 = 4 ∧
        apolarHilbertValue (residualFunctional B p u) 3 3 = 4) ∨
      (apolarHilbertValue (residualFunctional B p u) 2 4 = 5 ∧
        apolarHilbertValue (residualFunctional B p u) 3 3 = 5) := by
  exact small_apolar_hilbert_cases_of_no_commonFactor
    (residualFunctional B p u) h1 hlow hmono
    (residual_apolarHilbertValue_three_three_le_five hu hfocp hli)
    (no_cubicApolarKernelCommonFactor_of_gcdFree
      hu hfocp hgcdFree)

end TernarySextic
