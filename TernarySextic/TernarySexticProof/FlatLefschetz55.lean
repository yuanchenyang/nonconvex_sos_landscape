import TernarySextic.TernarySexticProof.ApolarHilbertBurch55
import TernarySextic.TernarySexticProof.FlatLefschetz
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurch233
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurch33

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! The flat `(5,5)` apolar case and its `(2,3,3)` Hilbert--Burch matrix. -/

/-- The entire cubic apolar kernel has a common projective linear factor. -/
def CubicApolarKernelHasCommonLinearFactor
    (lambda : ApolarFunctional) : Prop :=
  ∃ ell : Form 1, ell ≠ 0 ∧
    ∀ f : Form 3, f ∈ leftApolarKernel lambda 3 3 →
      ∃ h : Form 2, f = formMul ell h

/-- The chosen `(2,3,3)` generators have a common projective linear
factor, with degree-correct cofactors. -/
def Flat55GeneratorsHaveCommonLinearFactor
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2) : Prop :=
  ∃ ell a : Form 1, ell ≠ 0 ∧
    degreeTwoApolarQuadric55 lambda h2 = formMul ell a ∧
    ∃ b : Fin 2 → Form 2,
      ∀ i : Fin 2, D.cubic i = formMul ell (b i)

theorem cubicApolarKernel_commonFactor_of_flat55Generators
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2)
    (hcommon : Flat55GeneratorsHaveCommonLinearFactor D) :
    CubicApolarKernelHasCommonLinearFactor lambda := by
  obtain ⟨ell, a, hell, hq, b, hb⟩ := hcommon
  refine ⟨ell, hell, ?_⟩
  intro f hf
  let z : leftApolarKernel lambda 3 3 := ⟨f, hf⟩
  obtain ⟨x, hx⟩ := D.generatorMap_bijective.2 z
  let h : Form 2 := formMul a x.1 + ∑ i : Fin 2, x.2 i • b i
  refine ⟨h, ?_⟩
  have hgen : formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
      ∑ i : Fin 2, x.2 i • D.cubic i = f := by
    calc
      formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
          ∑ i : Fin 2, x.2 i • D.cubic i =
          (D.generatorMap x).1 := (D.generatorMap_apply x).symm
      _ = f := congrArg Subtype.val hx
  apply Subtype.ext
  have hgenVal := congrArg Subtype.val hgen
  simp only [hq, hb, h, formMul_val, Submodule.coe_add,
    Submodule.coe_sum, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul] at hgenVal ⊢
  rw [Fin.sum_univ_two] at hgenVal ⊢
  rw [← hgenVal]
  ring

private theorem flat55_cubic_ne_zero
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2) (i : Fin 2) :
    D.cubic i ≠ 0 := by
  have hLI : LinearIndependent ℝ D.cubic := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hmap : D.generatorMap (0, c) = 0 := by
      apply Subtype.ext
      rw [D.generatorMap_apply]
      simpa using hc
    have hx : (0, c) =
        (0 : Form 1 × (Fin 2 → ℝ)) :=
      D.generatorMap_bijective.1 (by simpa using hmap)
    have hj := congrArg
      (fun y : Form 1 × (Fin 2 → ℝ) ↦ y.2 j) hx
    simpa using hj
  exact LinearIndependent.ne_zero i hLI

private theorem dehomogenize_divisor_ne_zero_55
    {d : ℕ} {D : HomPoly} {f : Form d}
    (hf : f ≠ 0) (hD : D ∣ homogenizeForm f) :
    dehomogenizeHomPoly D ≠ 0 := by
  intro hzero
  obtain ⟨A, hA⟩ := hD
  apply hf
  apply Subtype.ext
  have h := congrArg dehomogenizeHomPoly hA
  simp only [map_mul, dehomogenize_homogenizeForm] at h
  rw [hzero, zero_mul] at h
  simpa using h

private theorem quotient_totalDegree_eq_55
    {F D A : HomPoly} (hF : F = D * A)
    (hFne : F ≠ 0) (hDne : D ≠ 0) :
    F.totalDegree = D.totalDegree + A.totalDegree := by
  have hAne : A ≠ 0 := by
    intro hzero
    apply hFne
    simp [hF, hzero]
  rw [hF, MvPolynomial.totalDegree_mul_of_isDomain hDne hAne]

def flat55HomogeneousGenerators
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2) :
    Fin 3 → HomogeneousPolynomial :=
  ![homogenizeForm (degreeTwoApolarQuadric55 lambda h2),
    homogenizeForm (D.cubic 0), homogenizeForm (D.cubic 1)]

/-- Under the projective gcd-free hypothesis, the mixed `(2,3,3)`
generator vector is primitive in the homogeneous UFD. -/
theorem flat55HomogeneousGenerators_isPrimitive
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    IsPrimitiveVector (flat55HomogeneousGenerators D) := by
  intro P hP
  let q := degreeTwoApolarQuadric55 lambda h2
  have hqNe : q ≠ 0 := degreeTwoApolarQuadric55_ne_zero lambda h2
  have hQNe : homogenizeForm q ≠ 0 := by
    intro hz
    exact hqNe (homogenizeForm_injective 2 (by simpa using hz))
  have hPne : P ≠ 0 := by
    intro hz
    obtain ⟨A, hA⟩ := hP 0
    apply hQNe
    simpa [flat55HomogeneousGenerators, hz] using hA
  have hPdegreeLe : P.totalDegree ≤ 2 := by
    have hPq : P ∣ homogenizeForm q := by
      simpa [flat55HomogeneousGenerators] using hP 0
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      hPq hQNe
    have hdegree : (homogenizeForm q).totalDegree = 2 :=
      (homogenizeForm_isHomogeneous q).totalDegree hQNe
    rw [hdegree] at hle
    exact hle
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
    have hA₀ : homogenizeForm q = P * A 0 := by
      simpa [flat55HomogeneousGenerators] using hA 0
    have hA₁ : homogenizeForm (D.cubic 0) = P * A 1 := by
      simpa [flat55HomogeneousGenerators] using hA 1
    have hA₂ : homogenizeForm (D.cubic 1) = P * A 2 := by
      simpa [flat55HomogeneousGenerators] using hA 2
    have hA₀deg : (A 0).totalDegree = 1 := by
      have h := quotient_totalDegree_eq_55 hA₀ hQNe hPne
      rw [(homogenizeForm_isHomogeneous q).totalDegree hQNe, hdeg1] at h
      omega
    have hA₁deg : (A 1).totalDegree = 2 := by
      have hfNe := flat55_cubic_ne_zero D 0
      have hFNe : homogenizeForm (D.cubic 0) ≠ 0 := by
        intro hz
        exact hfNe (homogenizeForm_injective 3 (by simpa using hz))
      have h := quotient_totalDegree_eq_55 hA₁ hFNe hPne
      rw [(homogenizeForm_isHomogeneous (D.cubic 0)).totalDegree hFNe,
        hdeg1] at h
      omega
    have hA₂deg : (A 2).totalDegree = 2 := by
      have hfNe := flat55_cubic_ne_zero D 1
      have hFNe : homogenizeForm (D.cubic 1) ≠ 0 := by
        intro hz
        exact hfNe (homogenizeForm_injective 3 (by simpa using hz))
      have h := quotient_totalDegree_eq_55 hA₂ hFNe hPne
      rw [(homogenizeForm_isHomogeneous (D.cubic 1)).totalDegree hFNe,
        hdeg1] at h
      omega
    let ell : Form 1 := ⟨dehomogenizeHomPoly P,
      (totalDegree_dehomogenizeHomPoly_le P).trans_eq hdeg1⟩
    let a : Form 1 := ⟨dehomogenizeHomPoly (A 0),
      (totalDegree_dehomogenizeHomPoly_le (A 0)).trans_eq hA₀deg⟩
    let b : Fin 2 → Form 2 := ![
      ⟨dehomogenizeHomPoly (A 1),
        (totalDegree_dehomogenizeHomPoly_le (A 1)).trans_eq hA₁deg⟩,
      ⟨dehomogenizeHomPoly (A 2),
        (totalDegree_dehomogenizeHomPoly_le (A 2)).trans_eq hA₂deg⟩]
    have hellNe : ell ≠ 0 := by
      intro hz
      apply dehomogenize_divisor_ne_zero_55 hqNe ⟨A 0, hA₀⟩
      exact congrArg Subtype.val hz
    have hqFactor : q = formMul ell a := by
      apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hA₀
      simp only [map_mul, dehomogenize_homogenizeForm] at h
      simpa [ell, a, formMul] using h
    have hbFactor : ∀ i : Fin 2, D.cubic i = formMul ell (b i) := by
      intro i
      fin_cases i
      · apply Subtype.ext
        have h := congrArg dehomogenizeHomPoly hA₁
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [ell, b, formMul] using h
      · apply Subtype.ext
        have h := congrArg dehomogenizeHomPoly hA₂
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [ell, b, formMul] using h
    exact (hnoCommon (cubicApolarKernel_commonFactor_of_flat55Generators
      D ⟨ell, a, hellNe, hqFactor, b, hbFactor⟩)).elim
  · choose A hA using hP
    have hA₀ : homogenizeForm q = P * A 0 := by
      simpa [flat55HomogeneousGenerators] using hA 0
    have hA₁ : homogenizeForm (D.cubic 0) = P * A 1 := by
      simpa [flat55HomogeneousGenerators] using hA 1
    have hA₂ : homogenizeForm (D.cubic 1) = P * A 2 := by
      simpa [flat55HomogeneousGenerators] using hA 2
    have hA₀deg : (A 0).totalDegree = 0 := by
      have h := quotient_totalDegree_eq_55 hA₀ hQNe hPne
      rw [(homogenizeForm_isHomogeneous q).totalDegree hQNe, hdeg2] at h
      omega
    have hA₁deg : (A 1).totalDegree = 1 := by
      have hfNe := flat55_cubic_ne_zero D 0
      have hFNe : homogenizeForm (D.cubic 0) ≠ 0 := by
        intro hz
        exact hfNe (homogenizeForm_injective 3 (by simpa using hz))
      have h := quotient_totalDegree_eq_55 hA₁ hFNe hPne
      rw [(homogenizeForm_isHomogeneous (D.cubic 0)).totalDegree hFNe,
        hdeg2] at h
      omega
    have hA₂deg : (A 2).totalDegree = 1 := by
      have hfNe := flat55_cubic_ne_zero D 1
      have hFNe : homogenizeForm (D.cubic 1) ≠ 0 := by
        intro hz
        exact hfNe (homogenizeForm_injective 3 (by simpa using hz))
      have h := quotient_totalDegree_eq_55 hA₂ hFNe hPne
      rw [(homogenizeForm_isHomogeneous (D.cubic 1)).totalDegree hFNe,
        hdeg2] at h
      omega
    let d : Form 2 := ⟨dehomogenizeHomPoly P,
      (totalDegree_dehomogenizeHomPoly_le P).trans_eq hdeg2⟩
    let c₀ : ℝ := (A 0).coeff 0
    let b : Fin 2 → Form 1 := ![
      ⟨dehomogenizeHomPoly (A 1),
        (totalDegree_dehomogenizeHomPoly_le (A 1)).trans_eq hA₁deg⟩,
      ⟨dehomogenizeHomPoly (A 2),
        (totalDegree_dehomogenizeHomPoly_le (A 2)).trans_eq hA₂deg⟩]
    have hdNe : d ≠ 0 := by
      intro hz
      apply dehomogenize_divisor_ne_zero_55 hqNe ⟨A 0, hA₀⟩
      exact congrArg Subtype.val hz
    have hA₀C : A 0 = MvPolynomial.C c₀ := by
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA₀deg
    have hqFactor : q = c₀ • d := by
      apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hA₀
      simp only [map_mul, dehomogenize_homogenizeForm] at h
      rw [hA₀C] at h
      have hC : dehomogenizeHomPoly (MvPolynomial.C c₀) =
          MvPolynomial.C c₀ := by simp [dehomogenizeHomPoly]
      rw [hC] at h
      simpa [d, c₀, MvPolynomial.smul_eq_C_mul, mul_comm] using h
    have hbFactor : ∀ i : Fin 2, D.cubic i = formMul d (b i) := by
      intro i
      fin_cases i
      · apply Subtype.ext
        have h := congrArg dehomogenizeHomPoly hA₁
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [d, b, formMul] using h
      · apply Subtype.ext
        have h := congrArg dehomogenizeHomPoly hA₂
        simp only [map_mul, dehomogenize_homogenizeForm] at h
        simpa [d, b, formMul] using h
    let Qd : Submodule ℝ (Form 3) :=
      LinearMap.range (formMulLeft (b := 1) d)
    have hKle : leftApolarKernel lambda 3 3 ≤ Qd := by
      intro f hf
      let z : leftApolarKernel lambda 3 3 := ⟨f, hf⟩
      obtain ⟨x, hx⟩ := D.generatorMap_bijective.2 z
      let y : Form 1 := c₀ • x.1 + ∑ i : Fin 2, x.2 i • b i
      refine ⟨y, ?_⟩
      have hgen : formMul q x.1 + ∑ i : Fin 2, x.2 i • D.cubic i = f := by
        calc
          formMul q x.1 + ∑ i : Fin 2, x.2 i • D.cubic i =
              (D.generatorMap x).1 := (D.generatorMap_apply x).symm
          _ = f := congrArg Subtype.val hx
      apply Subtype.ext
      have hgenVal := congrArg Subtype.val hgen
      simp only [hqFactor, hbFactor, formMul_val, Submodule.coe_add,
        Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_eq_C_mul] at hgenVal
      rw [Fin.sum_univ_two] at hgenVal
      change d.1 * y.1 = f.1
      simp only [y, Submodule.coe_add, Submodule.coe_sum,
        Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      rw [Fin.sum_univ_two]
      rw [← hgenVal]
      ring
    have hQdim : Module.finrank ℝ Qd = 3 := by
      calc
        Module.finrank ℝ Qd = Module.finrank ℝ (Form 1) := by
          exact finrank_range_formMulLeft (b := 1) hdNe
        _ = 3 := finrank_form_one
    let e : (Form 1 × (Fin 2 → ℝ)) ≃ₗ[ℝ]
        leftApolarKernel lambda 3 3 :=
      LinearEquiv.ofBijective D.generatorMap D.generatorMap_bijective
    have hKdim : Module.finrank ℝ
        (leftApolarKernel lambda 3 3) = 5 := by
      rw [← LinearEquiv.finrank_eq e]
      norm_num [Module.finrank_prod, Module.finrank_fin_fun,
        finrank_form_one]
    have hdim := Submodule.finrank_mono hKle
    rw [hKdim, hQdim] at hdim
    omega

def flat55HomogeneousColumns
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    {D : Flat55GeneratorData lambda h2}
    (R : Flat55RelationData lambda h2 D) :
    Fin 2 → Fin 3 → HomogeneousPolynomial :=
  fun j ↦ ![homogenizeForm (R.quadraticRow j),
    homogenizeForm (R.linearRows j 0),
    homogenizeForm (R.linearRows j 1)]

theorem flat55HomogeneousColumns_relation
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    {D : Flat55GeneratorData lambda h2}
    (R : Flat55RelationData lambda h2 D) (j : Fin 2) :
    koszulDot3 (flat55HomogeneousGenerators D)
      (flat55HomogeneousColumns R j) = 0 := by
  have h := R.relation j
  rw [mixedGeneratorRelationMap55_apply] at h
  have hh := congrArg (@homogenizeForm 4) h
  simpa [flat55HomogeneousGenerators, flat55HomogeneousColumns,
    koszulDot3, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc] using hh

theorem flat55HomogeneousColumns_cross_zero_ne
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    {D : Flat55GeneratorData lambda h2}
    (R : Flat55RelationData lambda h2 D) :
    koszulCross3 (flat55HomogeneousColumns R 0)
      (flat55HomogeneousColumns R 1) 0 ≠ 0 := by
  have heq : koszulCross3 (flat55HomogeneousColumns R 0)
      (flat55HomogeneousColumns R 1) 0 =
      homogenizeForm (linearRowsDeterminant R.linearRows) := by
    simp [flat55HomogeneousColumns, koszulCross3,
      linearRowsDeterminant]
  rw [heq]
  intro hz
  apply linearRowsDeterminant_ne_zero_of_flat55Relations
    lambda h2 D R
  apply homogenizeForm_injective 2
  exact hz

/-- The mixed primitive descent supplies a coordinate-saturated homogeneous
Hilbert--Burch ideal and hence a projectively regular linear form. -/
theorem exists_flat55_homogeneous_regular_form
    {lambda : ApolarFunctional}
    {h2 : apolarHilbertValue lambda 2 4 = 5}
    (D : Flat55GeneratorData lambda h2)
    (R : Flat55RelationData lambda h2 D)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ∃ ell : homogeneousLinearSystem,
      IsSMulRegular
        (HomogeneousPolynomial ⧸
          homogeneousHilbertBurchIdeal (flat55HomogeneousGenerators D))
        ell.1 := by
  let Q := flat55HomogeneousGenerators D
  let u := flat55HomogeneousColumns R 0
  let v := flat55HomogeneousColumns R 1
  have hq₀Homogeneous : (Q 0).IsHomogeneous 2 := by
    simpa [Q, flat55HomogeneousGenerators] using
      homogenizeForm_isHomogeneous (degreeTwoApolarQuadric55 lambda h2)
  have hm₀Homogeneous : (koszulCross3 u v 0).IsHomogeneous 2 := by
    simp only [u, v, flat55HomogeneousColumns, koszulCross3,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((homogenizeForm_isHomogeneous (R.linearRows 0 0)).mul
      (homogenizeForm_isHomogeneous (R.linearRows 1 1))).sub
      ((homogenizeForm_isHomogeneous (R.linearRows 0 1)).mul
        (homogenizeForm_isHomogeneous (R.linearRows 1 0)))
  have hq₀Ne : Q 0 ≠ 0 := by
    intro hz
    apply degreeTwoApolarQuadric55_ne_zero lambda h2
    apply homogenizeForm_injective 2
    simpa [Q, flat55HomogeneousGenerators] using hz
  have hm₀Ne : koszulCross3 u v 0 ≠ 0 := by
    exact flat55HomogeneousColumns_cross_zero_ne R
  have hu : koszulDot3 Q u = 0 :=
    flat55HomogeneousColumns_relation R 0
  have hv : koszulDot3 Q v = 0 :=
    flat55HomogeneousColumns_relation R 1
  obtain ⟨_c, _hc, _hcross, hExact, hInjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive_at_zero
      (flat55HomogeneousGenerators_isPrimitive D hnoCommon)
      hq₀Homogeneous hm₀Homogeneous hq₀Ne hm₀Ne hu hv
  have hcolumns : HilbertBurchColumnsAreSyzygies Q ![u, v] := by
    intro j
    fin_cases j
    · exact hu
    · exact hv
  exact exists_homogeneousHilbertBurch_regular_linear_form
    hcolumns hExact hInjective

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_homogeneousSubmodule_flat55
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

private theorem homogeneousComponent_two_mul_cubic_eq_zero
    (a f : HomogeneousPolynomial) (hf : f.IsHomogeneous 3) :
    MvPolynomial.homogeneousComponent 2 (a * f) = 0 := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_not_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := f) hf (by omega : ¬ 3 ≤ 2)
  rwa [coe_decompose_homogeneousSubmodule_flat55] at h

/-- The quadratic piece of a mixed `(2,3,3)` homogeneous ideal is exactly
the scalar line generated by its quadratic generator. -/
theorem eq_C_mul_quadratic_of_mem_flat55_homogeneousIdeal
    {q f g p : HomogeneousPolynomial}
    (hq : q.IsHomogeneous 2)
    (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous 3)
    (hp : p.IsHomogeneous 2)
    (hmem : p ∈ homogeneousHilbertBurchIdeal ![q, f, g]) :
    ∃ c : ℝ, p = MvPolynomial.C c * q := by
  obtain ⟨a, ha⟩ := mem_homogeneousHilbertBurchIdeal_iff.mp hmem
  let c := MvPolynomial.coeff 0 (a 0)
  refine ⟨c, ?_⟩
  calc
    p = MvPolynomial.homogeneousComponent 2 p := by
      symm
      simpa using MvPolynomial.homogeneousComponent_of_mem hp
    _ = MvPolynomial.homogeneousComponent 2
        (koszulDot3 ![q, f, g] a) := by rw [ha]
    _ = MvPolynomial.homogeneousComponent 2 (a 0 * q) +
        MvPolynomial.homogeneousComponent 2 (a 1 * f) +
        MvPolynomial.homogeneousComponent 2 (a 2 * g) := by
      simp [koszulDot3, mul_comm, map_add]
    _ = MvPolynomial.C c * q := by
      rw [homogeneousComponent_two_mul_right_of_isHomogeneous_two
          (a 0) q hq,
        homogeneousComponent_two_mul_cubic_eq_zero (a 1) f hf,
        homogeneousComponent_two_mul_cubic_eq_zero (a 2) g hg,
        add_zero, add_zero]

/-- A flat Lefschetz form exists in the projectively gcd-free flat `(5,5)`
apolar case. -/
theorem exists_flatLefschetzForm_55
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 5)
    (h3 : apolarHilbertValue lambda 3 3 = 5)
    (hnoCommon : ¬ CubicApolarKernelHasCommonLinearFactor lambda) :
    ∃ ell : Form 1, IsFlatLefschetzForm lambda ell := by
  obtain ⟨D⟩ := exists_flat55GeneratorData lambda h2 h3
  obtain ⟨R⟩ := exists_flat55RelationData lambda h2 D
  obtain ⟨ellH, hellH⟩ :=
    exists_flat55_homogeneous_regular_form D R hnoCommon
  obtain ⟨ell, hell⟩ :=
    exists_form_homogenizeForm_eq_of_isHomogeneous ellH.2
  have hcolon : flatApolarColon23 lambda ell =
      leftApolarKernel lambda 2 4 := by
    apply le_antisymm
    · intro p hpColon
      change formMul p ell ∈ leftApolarKernel lambda 3 3 at hpColon
      let z : leftApolarKernel lambda 3 3 :=
        ⟨formMul p ell, hpColon⟩
      obtain ⟨x, hx⟩ := D.generatorMap_bijective.2 z
      have hgen : formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
          ∑ i : Fin 2, x.2 i • D.cubic i = formMul p ell := by
        calc
          formMul (degreeTwoApolarQuadric55 lambda h2) x.1 +
              ∑ i : Fin 2, x.2 i • D.cubic i =
              (D.generatorMap x).1 := (D.generatorMap_apply x).symm
          _ = formMul p ell := congrArg Subtype.val hx
      have hproductMem : ellH.1 * homogenizeForm p ∈
          homogeneousHilbertBurchIdeal
            (flat55HomogeneousGenerators D) := by
        apply mem_homogeneousHilbertBurchIdeal_iff.mpr
        refine ⟨![homogenizeForm x.1, MvPolynomial.C (x.2 0),
          MvPolynomial.C (x.2 1)], ?_⟩
        rw [Fin.sum_univ_two] at hgen
        have hh := congrArg (@homogenizeForm 3) hgen
        simp only [homogenizeForm_add, homogenizeForm_formMul,
          homogenizeForm_smul] at hh
        rw [hell] at hh
        simpa [flat55HomogeneousGenerators, koszulDot3,
          Fin.sum_univ_two, Fin.sum_univ_three,
          MvPolynomial.smul_eq_C_mul, mul_comm, mul_left_comm,
          add_assoc] using hh.symm
      have hpMem : homogenizeForm p ∈
          homogeneousHilbertBurchIdeal
            (flat55HomogeneousGenerators D) := by
        exact mem_of_isSMulRegular_quotient_of_smul_mem hellH
          (by simpa [smul_eq_mul] using hproductMem)
      obtain ⟨c, hc⟩ :=
        eq_C_mul_quadratic_of_mem_flat55_homogeneousIdeal
          (homogenizeForm_isHomogeneous
            (degreeTwoApolarQuadric55 lambda h2))
          (homogenizeForm_isHomogeneous (D.cubic 0))
          (homogenizeForm_isHomogeneous (D.cubic 1))
          (homogenizeForm_isHomogeneous p) hpMem
      have hpEq : p = c • degreeTwoApolarQuadric55 lambda h2 := by
        apply homogenizeForm_injective 2
        rw [homogenizeForm_smul]
        simpa [flat55HomogeneousGenerators,
          MvPolynomial.smul_eq_C_mul] using hc
      rw [hpEq]
      exact (leftApolarKernel lambda 2 4).smul_mem c
        (degreeTwoApolarQuadric55_mem lambda h2)
    · exact leftApolarKernel_two_le_flatApolarColon23 lambda ell
  refine ⟨ell, isFlatLefschetzForm_of_colon_eq lambda ell ?_ hcolon⟩
  exact h2.trans h3.symm

end TernarySextic
