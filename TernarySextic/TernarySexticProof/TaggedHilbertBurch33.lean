import TernarySextic.TernarySexticProof.ApolarHilbertBurch
import TernarySextic.TernarySexticProof.HomogeneousHilbertBurchDescent
import TernarySextic.TernarySexticProof.TaggedHomogenization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

private def taggedFormOfHomogeneous
    {d : ℕ} (p : HomogeneousPolynomial) (hp : p.IsHomogeneous d) :
    Form d :=
  ⟨dehomogenizeHomPoly p,
    (totalDegree_dehomogenizeHomPoly_le p).trans hp.totalDegree_le⟩

private theorem homogenize_taggedFormOfHomogeneous
    {d : ℕ} (p : HomogeneousPolynomial) (hp : p.IsHomogeneous d) :
    homogenizeForm (taggedFormOfHomogeneous p hp) = p := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous _
  · exact hp
  · simp [taggedFormOfHomogeneous]

/-- Tagged form of the homogeneous Hilbert--Burch regular-element
construction.  It reduces the desired degree-`2` colon statement to the
coordinate-saturated projective quotient, and then dehomogenizes the
quadratic coefficient extraction. -/
theorem exists_taggedHilbertBurch33_regular_linear_form_of_primitive
    {q : Fin 3 → Form 2}
    (hqLI : LinearIndependent ℝ q)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsrel : ∀ j : Fin 2, quadricLinearRelationMap q (s j) = 0)
    (hmNe : koszulCross3
      (fun i ↦ homogenizeForm (s 0 i))
      (fun i ↦ homogenizeForm (s 1 i)) ≠ 0)
    (hqPrimitive : IsPrimitiveVector
      (fun i ↦ homogenizeForm (q i))) :
    ∃ ell : Form 1,
      ∀ f : Form 2,
        (∃ a : Fin 3 → Form 1,
          formMul f ell =
            ∑ i : Fin 3, formMul (q i) (a i)) →
        ∃ c : Fin 3 → ℝ, f = ∑ i : Fin 3, c i • q i := by
  let Q : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (q i)
  let u : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 0 i)
  let v : Fin 3 → HomogeneousPolynomial :=
    fun i ↦ homogenizeForm (s 1 i)
  have hQHomogeneous : ∀ i : Fin 3, (Q i).IsHomogeneous 2 :=
    fun i ↦ homogenizeForm_isHomogeneous (q i)
  have huHomogeneous : ∀ i : Fin 3, (u i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 0 i)
  have hvHomogeneous : ∀ i : Fin 3, (v i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 1 i)
  have hQNe : Q ≠ 0 := by
    intro hzero
    have hq₀ : q 0 = 0 := by
      apply homogenizeForm_injective 2
      have hz := congrFun hzero (0 : Fin 3)
      simpa [Q] using hz
    exact LinearIndependent.ne_zero (0 : Fin 3) hqLI hq₀
  have hu : koszulDot3 Q u = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 0)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, u] using h
  have hv : koszulDot3 Q v = 0 := by
    have h := congrArg (@homogenizeForm 3) (hsrel 1)
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, v] using h
  obtain ⟨_c₀, _hc₀, _hQCross, hExact, hColumnInjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive
      hqPrimitive hQHomogeneous huHomogeneous hvHomogeneous
      hQNe hmNe hu hv
  have hcolumns : HilbertBurchColumnsAreSyzygies Q ![u, v] := by
    intro j
    fin_cases j
    · exact hu
    · exact hv
  obtain ⟨ellH, hellH⟩ :=
    exists_homogeneousHilbertBurch_regular_linear_form
      hcolumns hExact hColumnInjective
  let ell : Form 1 := taggedFormOfHomogeneous ellH.1 ellH.2
  have hellHomogenize : homogenizeForm ell = ellH.1 :=
    homogenize_taggedFormOfHomogeneous ellH.1 ellH.2
  refine ⟨ell, ?_⟩
  intro f hf
  obtain ⟨a, ha⟩ := hf
  have hproductMem :
      ellH.1 * homogenizeForm f ∈ homogeneousHilbertBurchIdeal Q := by
    apply mem_homogeneousHilbertBurchIdeal_iff.mpr
    refine ⟨fun i ↦ homogenizeForm (a i), ?_⟩
    have h := congrArg (@homogenizeForm 3) ha
    rw [homogenizeForm_formMul] at h
    simp [Fin.sum_univ_three] at h
    rw [hellHomogenize] at h
    simpa [koszulDot3, Fin.sum_univ_three, Q, mul_comm] using h
  have hfMem :
      homogenizeForm f ∈ homogeneousHilbertBurchIdeal Q := by
    exact mem_of_isSMulRegular_quotient_of_smul_mem hellH
      (by simpa [smul_eq_mul] using hproductMem)
  obtain ⟨c, hc⟩ :=
    eq_sum_C_mul_of_isHomogeneous_two_of_mem_hilbertBurchIdeal
      hQHomogeneous (homogenizeForm_isHomogeneous f) hfMem
  refine ⟨c, ?_⟩
  apply Subtype.ext
  have hdehom := congrArg dehomogenizeHomPoly hc
  simp only [map_sum, map_mul, dehomogenize_homogenizeForm] at hdehom
  have hC : ∀ r : ℝ,
      dehomogenizeHomPoly (MvPolynomial.C r) = MvPolynomial.C r := by
    intro r
    simp [dehomogenizeHomPoly]
  simp_rw [hC] at hdehom
  simpa [Q, MvPolynomial.smul_eq_C_mul] using hdehom

end TernarySextic
