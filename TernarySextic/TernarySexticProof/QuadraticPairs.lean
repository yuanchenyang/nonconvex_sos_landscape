import TernarySextic.TernarySexticProof.LinearPairProducts

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Coprime pairs of degree-tagged quadrics. -/

/-- A projective common linear factor, represented in the affine chart by a
tagged linear form.  Constants are allowed: their degree-one homogenizations
are powers of the chart coordinate, so this also detects factors at infinity. -/
def QuadraticPairHasCommonLinearFactor (q : Fin 2 → Form 2) : Prop :=
  ∃ ell : Form 1, ell ≠ 0 ∧
    ∃ a : Fin 2 → Form 1, ∀ i : Fin 2, q i = formMul ell (a i)

private theorem dehomogenizeHomPoly_ne_zero_of_dvd_homogenizeForm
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

private theorem quotient_totalDegree_eq
    {F D A : HomPoly} (hF : F = D * A)
    (hFne : F ≠ 0) (hDne : D ≠ 0) :
    F.totalDegree = D.totalDegree + A.totalDegree := by
  have hAne : A ≠ 0 := by
    intro hzero
    apply hFne
    simp [hF, hzero]
  rw [hF, MvPolynomial.totalDegree_mul_of_isDomain hDne hAne]

/-- A linearly independent tagged quadratic pair with no common tagged
linear factor becomes relatively prime in the true homogeneous ring. -/
theorem homogenizedQuadraticPair_isRelPrime
    {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q) :
    IsRelPrime (homogenizeForm (q 0)) (homogenizeForm (q 1)) := by
  intro D hD₀ hD₁
  have hq₀ne : q 0 ≠ 0 := LinearIndependent.ne_zero 0 hqLI
  have hq₁ne : q 1 ≠ 0 := LinearIndependent.ne_zero 1 hqLI
  have hQ₀ne : homogenizeForm (q 0) ≠ 0 := by
    intro hzero
    exact hq₀ne (homogenizeForm_injective 2 (by simpa using hzero))
  have hQ₁ne : homogenizeForm (q 1) ≠ 0 := by
    intro hzero
    exact hq₁ne (homogenizeForm_injective 2 (by simpa using hzero))
  have hDne : D ≠ 0 := by
    intro hzero
    obtain ⟨A, hA⟩ := hD₀
    apply hQ₀ne
    simpa [hzero] using hA
  have hDdegreeLe : D.totalDegree ≤ 2 := by
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hD₀ hQ₀ne
    have hdegree : (homogenizeForm (q 0)).totalDegree = 2 :=
      (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ₀ne
    rwa [hdegree] at hle
  rcases (show D.totalDegree = 0 ∨ D.totalDegree = 1 ∨
      D.totalDegree = 2 by omega) with hdeg0 | hdeg1 | hdeg2
  · have hDC : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hcne : D.coeff 0 ≠ 0 := by
      intro hc
      apply hDne
      rw [hDC, hc]
      simp
    rw [hDC]
    exact (isUnit_iff_ne_zero.mpr hcne).map MvPolynomial.C
  · obtain ⟨A₀, hA₀⟩ := hD₀
    obtain ⟨A₁, hA₁⟩ := hD₁
    have hA₀deg : A₀.totalDegree = 1 := by
      have hdegree := quotient_totalDegree_eq hA₀ hQ₀ne hDne
      have hQdeg : (homogenizeForm (q 0)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ₀ne
      rw [hQdeg, hdeg1] at hdegree
      omega
    have hA₁deg : A₁.totalDegree = 1 := by
      have hdegree := quotient_totalDegree_eq hA₁ hQ₁ne hDne
      have hQdeg : (homogenizeForm (q 1)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q 1)).totalDegree hQ₁ne
      rw [hQdeg, hdeg1] at hdegree
      omega
    let ell : Form 1 := ⟨dehomogenizeHomPoly D,
      (totalDegree_dehomogenizeHomPoly_le D).trans_eq hdeg1⟩
    let a : Fin 2 → Form 1 := fun i ↦
      if hi : i = 0 then
        ⟨dehomogenizeHomPoly A₀,
          (totalDegree_dehomogenizeHomPoly_le A₀).trans_eq hA₀deg⟩
      else
        ⟨dehomogenizeHomPoly A₁,
          (totalDegree_dehomogenizeHomPoly_le A₁).trans_eq hA₁deg⟩
    have hellne : ell ≠ 0 := by
      intro hzero
      apply dehomogenizeHomPoly_ne_zero_of_dvd_homogenizeForm hq₀ne ⟨A₀, hA₀⟩
      exact congrArg Subtype.val hzero
    apply (hnoCommon ⟨ell, hellne, a, ?_⟩).elim
    intro i
    fin_cases i
    · apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hA₀
      simp only [map_mul, dehomogenize_homogenizeForm] at h
      simpa [ell, a, formMul] using h
    · apply Subtype.ext
      have h := congrArg dehomogenizeHomPoly hA₁
      simp only [map_mul, dehomogenize_homogenizeForm] at h
      simpa [ell, a, formMul] using h
  · obtain ⟨A₀, hA₀⟩ := hD₀
    obtain ⟨A₁, hA₁⟩ := hD₁
    have hA₀ne : A₀ ≠ 0 := by
      intro hzero
      apply hQ₀ne
      simp [hA₀, hzero]
    have hA₁ne : A₁ ≠ 0 := by
      intro hzero
      apply hQ₁ne
      simp [hA₁, hzero]
    have hA₀deg : A₀.totalDegree = 0 := by
      have hdegree := quotient_totalDegree_eq hA₀ hQ₀ne hDne
      have hQdeg : (homogenizeForm (q 0)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q 0)).totalDegree hQ₀ne
      rw [hQdeg, hdeg2] at hdegree
      omega
    have hA₁deg : A₁.totalDegree = 0 := by
      have hdegree := quotient_totalDegree_eq hA₁ hQ₁ne hDne
      have hQdeg : (homogenizeForm (q 1)).totalDegree = 2 :=
        (homogenizeForm_isHomogeneous (q 1)).totalDegree hQ₁ne
      rw [hQdeg, hdeg2] at hdegree
      omega
    have hA₀C : A₀ = MvPolynomial.C (A₀.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA₀deg
    have hA₁C : A₁ = MvPolynomial.C (A₁.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hA₁deg
    let c₀ : ℝ := A₀.coeff 0
    let c₁ : ℝ := A₁.coeff 0
    have hc₀ne : c₀ ≠ 0 := by
      intro hzero
      apply hA₀ne
      rw [hA₀C]
      simp [c₀, hzero]
    have hqSmul : q 1 = (c₁ / c₀) • q 0 := by
      apply Subtype.ext
      have h₀ := congrArg dehomogenizeHomPoly hA₀
      have h₁ := congrArg dehomogenizeHomPoly hA₁
      simp only [map_mul, dehomogenize_homogenizeForm] at h₀ h₁
      rw [hA₀C] at h₀
      rw [hA₁C] at h₁
      have hC₀ : dehomogenizeHomPoly (MvPolynomial.C c₀) =
          MvPolynomial.C c₀ := by simp [dehomogenizeHomPoly]
      have hC₁ : dehomogenizeHomPoly (MvPolynomial.C c₁) =
          MvPolynomial.C c₁ := by simp [dehomogenizeHomPoly]
      rw [hC₀] at h₀
      rw [hC₁] at h₁
      change (q 0).1 = dehomogenizeHomPoly D * MvPolynomial.C c₀ at h₀
      change (q 1).1 = dehomogenizeHomPoly D * MvPolynomial.C c₁ at h₁
      change (q 1).1 = (c₁ / c₀) • (q 0).1
      rw [h₀, h₁]
      simp only [MvPolynomial.smul_eq_C_mul]
      have hc : c₁ / c₀ * c₀ = c₁ := div_mul_cancel₀ c₁ hc₀ne
      have hC : (MvPolynomial.C c₁ : Poly) =
          MvPolynomial.C (c₁ / c₀) * MvPolynomial.C c₀ := by
        rw [← map_mul, hc]
      rw [hC]
      ring
    let coeff : Fin 2 → ℝ := ![c₁ / c₀, -1]
    have hrel : ∑ i : Fin 2, coeff i • q i = 0 := by
      rw [Fin.sum_univ_two]
      simp [coeff, hqSmul, smul_smul]
    have hzero := Fintype.linearIndependent_iff.mp hqLI coeff hrel (1 : Fin 2)
    simp [coeff] at hzero

/-- The quadratic-pair degree-one coefficient map has no kernel when the
quadrics are independent and have no projective common linear factor. -/
theorem quadraticPair_linearRelationMap_injective
    {q : Fin 2 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (hnoCommon : ¬ QuadraticPairHasCommonLinearFactor q) :
    Function.Injective (fun ell : Fin 2 → Form 1 ↦
      formMul (q 0) (ell 0) + formMul (q 1) (ell 1)) := by
  intro a b hab
  let v : Fin 2 → Form 1 := fun i ↦ a i - b i
  have hv : formMul (q 0) (v 0) + formMul (q 1) (v 1) = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hab
    simp [v, formMul] at hval ⊢
    linear_combination hval
  let Q₀ := homogenizeForm (q 0)
  let Q₁ := homogenizeForm (q 1)
  let V₀ := homogenizeForm (v 0)
  let V₁ := homogenizeForm (v 1)
  have hhom : Q₀ * V₀ + Q₁ * V₁ = 0 := by
    have h := congrArg (@homogenizeForm 3) hv
    simpa [Q₀, Q₁, V₀, V₁] using h
  have hQ₁dvdV₀ : Q₁ ∣ V₀ := by
    apply (homogenizedQuadraticPair_isRelPrime hqLI hnoCommon).symm.dvd_of_dvd_mul_left
    refine ⟨-V₁, ?_⟩
    linear_combination hhom
  have hQ₁ne : Q₁ ≠ 0 := by
    intro hzero
    exact LinearIndependent.ne_zero (1 : Fin 2) hqLI
      (homogenizeForm_injective 2 (by simpa [Q₁] using hzero))
  have hV₀zero : V₀ = 0 := by
    by_contra hV₀ne
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      hQ₁dvdV₀ hV₀ne
    have hQdeg : Q₁.totalDegree = 2 :=
      (homogenizeForm_isHomogeneous (q 1)).totalDegree hQ₁ne
    have hVdeg : V₀.totalDegree = 1 :=
      (homogenizeForm_isHomogeneous (v 0)).totalDegree hV₀ne
    rw [hQdeg, hVdeg] at hle
    omega
  have hv₀ : v 0 = 0 := by
    apply homogenizeForm_injective 1
    simpa [V₀] using hV₀zero
  have hV₁zero : V₁ = 0 := by
    apply mul_left_cancel₀ hQ₁ne
    have hzero : Q₁ * V₁ = 0 := by
      rw [hV₀zero, mul_zero, zero_add] at hhom
      exact hhom
    simpa using hzero
  have hv₁ : v 1 = 0 := by
    apply homogenizeForm_injective 1
    simpa [V₁] using hV₁zero
  funext i
  fin_cases i
  · exact sub_eq_zero.mp hv₀
  · exact sub_eq_zero.mp hv₁

end TernarySextic
