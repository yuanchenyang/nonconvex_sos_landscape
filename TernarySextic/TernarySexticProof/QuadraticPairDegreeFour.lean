import TernarySextic.TernarySexticProof.FlatLefschetz44
import TernarySextic.TernarySexticProof.KoszulSaturationCore

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Degree-four consequences of a coprime pair of ternary quadrics. -/

/-- Multiply a pair of quadrics by a pair of quadratic coefficients. -/
def quadraticPairQuadraticProductMap (q : Fin 2 → Form 2) :
    (Fin 2 → Form 2) →ₗ[ℝ] Form 4 where
  toFun a := formMul (q 0) (a 0) + formMul (q 1) (a 1)
  map_add' := by
    intro a b
    simp [formMul_add_right]
    abel
  map_smul' := by
    intro r a
    simp [formMul_smul_right]

@[simp] theorem quadraticPairQuadraticProductMap_apply
    (q : Fin 2 → Form 2) (a : Fin 2 → Form 2) :
    quadraticPairQuadraticProductMap q a =
      formMul (q 0) (a 0) + formMul (q 1) (a 1) := rfl

/-- The unique degree-two Koszul relation of a coprime quadratic pair. -/
def quadraticPairQuadraticKoszul (q : Fin 2 → Form 2) :
    Fin 2 → Form 2 :=
  ![q 1, -q 0]

theorem quadraticPairQuadraticKoszul_mem_ker (q : Fin 2 → Form 2) :
    quadraticPairQuadraticKoszul q ∈
      LinearMap.ker (quadraticPairQuadraticProductMap q) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  simp [quadraticPairQuadraticProductMap,
    quadraticPairQuadraticKoszul, formMul]
  ring

theorem quadraticPairQuadraticKoszul_ne_zero
    {q : Fin 2 → Form 2} (hqLI : LinearIndependent ℝ q) :
    quadraticPairQuadraticKoszul q ≠ 0 := by
  intro hzero
  have hcoord := congrFun hzero (0 : Fin 2)
  exact LinearIndependent.ne_zero (1 : Fin 2) hqLI (by
    simpa [quadraticPairQuadraticKoszul] using hcoord)

/-- Relative primality forces every degree-two coefficient relation to be
the scalar Koszul relation. -/
theorem quadraticPairQuadraticProductMap_ker_le_koszulLine
    {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q) :
    LinearMap.ker (quadraticPairQuadraticProductMap q) ≤
      ℝ ∙ quadraticPairQuadraticKoszul q := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hvEq : formMul (q 0) (v 0) + formMul (q 1) (v 1) = 0 := hv
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  let V₀ := homogenizeForm (v 0)
  let V₁ := homogenizeForm (v 1)
  have hhom : Q₀ * V₀ + Q₁ * V₁ = 0 := by
    have h := congrArg (@homogenizeForm 4) hvEq
    simpa [Q₀, Q₁, V₀, V₁] using h
  have hQ₁ne : Q₁ ≠ 0 := by
    intro hzero
    exact LinearIndependent.ne_zero (1 : Fin 2) hqLI
      (homogenizeForm_injective 2 (by simpa [Q₁] using hzero))
  obtain ⟨C, hV₀, hV₁⟩ := relPrime_pair_syzygy hQ₁ne
    (homogenizedQuadraticPair_isRelPrime hqLI hnoCommon) hhom
  have hCdegree : C.totalDegree = 0 := by
    by_cases hCzero : C = 0
    · simp [hCzero]
    · have hV₀ne : V₀ ≠ 0 := by
        rw [hV₀]
        exact mul_ne_zero hQ₁ne hCzero
      have hQ₁Degree : Q₁.totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q 1)).totalDegree hQ₁ne
      have hV₀Degree : V₀.totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (v 0)).totalDegree hV₀ne
      have hmul :=
        MvPolynomial.totalDegree_mul_of_isDomain hQ₁ne hCzero
      rw [← hV₀, hQ₁Degree, hV₀Degree] at hmul
      omega
  have hCC : C = MvPolynomial.C (C.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hCdegree
  let c : ℝ := C.coeff 0
  have hv₀ : v 0 = c • q 1 := by
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hV₀
    simp only [map_mul] at h
    rw [hCC] at h
    have hC : dehomogenizeHomPoly (MvPolynomial.C c) =
        MvPolynomial.C c := by
      simp [dehomogenizeHomPoly]
    rw [hC] at h
    simpa [Q₁, V₀, c, MvPolynomial.smul_eq_C_mul, mul_comm] using h
  have hv₁ : v 1 = c • (-q 0) := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hvEq
    change (q 0).1 * (v 0).1 + (q 1).1 * (v 1).1 = 0 at hval
    have hq₁val : (q 1).1 ≠ 0 := by
      intro hzero
      exact LinearIndependent.ne_zero (1 : Fin 2) hqLI (Subtype.ext hzero)
    have hcancel : (q 1).1 * (v 1).1 =
        (q 1).1 * (c • (-q 0) : Form 2).1 := by
      rw [hv₀] at hval
      simp [MvPolynomial.smul_eq_C_mul] at hval ⊢
      linear_combination hval
    exact mul_left_cancel₀ hq₁val hcancel
  rw [Submodule.mem_span_singleton]
  refine ⟨c, ?_⟩
  funext i
  fin_cases i
  · simpa [quadraticPairQuadraticKoszul] using hv₀.symm
  · simpa [quadraticPairQuadraticKoszul] using hv₁.symm

theorem quadraticPairQuadraticProductMap_ker
    {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q) :
    LinearMap.ker (quadraticPairQuadraticProductMap q) =
      ℝ ∙ quadraticPairQuadraticKoszul q := by
  apply le_antisymm
  · exact quadraticPairQuadraticProductMap_ker_le_koszulLine
      hqLI hnoCommon
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (quadraticPairQuadraticKoszul_mem_ker q)

/-- The degree-four part of the ideal of a coprime quadratic pair has
dimension eleven. -/
theorem finrank_range_quadraticPairQuadraticProductMap
    {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q) :
    Module.finrank ℝ
      (LinearMap.range (quadraticPairQuadraticProductMap q)) = 11 := by
  have hkernel : Module.finrank ℝ
      (LinearMap.ker (quadraticPairQuadraticProductMap q)) = 1 := by
    rw [quadraticPairQuadraticProductMap_ker hqLI hnoCommon,
      finrank_span_singleton
        (quadraticPairQuadraticKoszul_ne_zero hqLI)]
  have hdomain : Module.finrank ℝ (Fin 2 → Form 2) = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [finrank_form_two]
  have hrankNullity :=
    (quadraticPairQuadraticProductMap q).finrank_range_add_finrank_ker
  rw [hdomain, hkernel] at hrankNullity
  omega

theorem finrank_leftApolarKernel_four_of_hilbert_eq_four
    {lambda : ApolarFunctional}
    (h2 : apolarHilbertValue lambda 2 4 = 4) :
    Module.finrank ℝ (leftApolarKernel lambda 4 2) = 11 := by
  have h4 : apolarHilbertValue lambda 4 2 = 4 := by
    rw [apolarHilbertValue_comm]
    exact h2
  have hrank := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
  rw [form_finrank_four] at hrank
  change Module.finrank ℝ
      (LinearMap.range (apolarPairingAt lambda 4 2)) = 4 at h4
  rw [h4] at hrank
  change Module.finrank ℝ
    (LinearMap.ker (apolarPairingAt lambda 4 2)) = 11
  omega

/-- In the flat `(4,4)` branch the entire degree-four apolar kernel is the
degree-four part of the ideal generated by its canonical quadratic pair. -/
theorem range_quadraticPairQuadraticProductMap_eq_apolarKernel_44
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 4)
    (hcoprime : ¬ QuadraticPairHasCommonLinearFactor
      (degreeTwoApolarQuadrics44 lambda h2)) :
    LinearMap.range (quadraticPairQuadraticProductMap
        (degreeTwoApolarQuadrics44 lambda h2)) =
      leftApolarKernel lambda 4 2 := by
  let q := degreeTwoApolarQuadrics44 lambda h2
  have hle : LinearMap.range (quadraticPairQuadraticProductMap q) ≤
      leftApolarKernel lambda 4 2 := by
    rintro _ ⟨a, rfl⟩
    exact (leftApolarKernel lambda 4 2).add_mem
      (formMul_mem_leftApolarKernel (q 0) (a 0)
        (degreeTwoApolarQuadrics44_mem lambda h2 0))
      (formMul_mem_leftApolarKernel (q 1) (a 1)
        (degreeTwoApolarQuadrics44_mem lambda h2 1))
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_range_quadraticPairQuadraticProductMap
      (degreeTwoApolarQuadrics44_linearIndependent lambda h2) hcoprime,
    finrank_leftApolarKernel_four_of_hilbert_eq_four h2]

end TernarySextic
