import TernarySextic.TernarySexticProof.GcdFreeFlatInterpolationRankThree
import TernarySextic.TernarySexticProof.FlatApolarAlgebraProducts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! # Fixed-degree Hilbert--Burch exactness in the flat `(3,3)` branch

The primitive homogeneous Hilbert--Burch theorem already proves exactness
over the entire polynomial ring.  This file extracts the degree needed by
the essential cubic restriction problem: a relation with quartic
coefficients on the three quadratic minors has cubic coefficients on the
two linear Hilbert--Burch columns.

This is not a regularity hypothesis.  It is an unconditional consequence of
the flat Hilbert function and primitivity, and removes the quadratic-minor
syzygy module from the remaining degree-six correction obstruction. -/

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem coe_decompose_homogeneousSubmodule_degreeFourHB
    (f : HomogeneousPolynomial) (n : ℕ) :
    ((DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) f n :
        MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n) :
      HomogeneousPolynomial) = MvPolynomial.homogeneousComponent n f := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  let D : DirectSum.Decomposition
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ) := inferInstance
  have hD : D = MvPolynomial.decomposition := Subsingleton.elim _ _
  change (D.decompose' f n).1 = MvPolynomial.homogeneousComponent n f
  rw [hD]
  exact MvPolynomial.decomposition.decompose'_apply f n

private theorem homogeneousComponent_four_mul_right_one
    (a q : HomogeneousPolynomial) (hq : q.IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 4 (a * q) =
      MvPolynomial.homogeneousComponent 3 a * q := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := q) hq (by omega : 1 ≤ 4)
  rw [coe_decompose_homogeneousSubmodule_degreeFourHB,
    coe_decompose_homogeneousSubmodule_degreeFourHB] at h
  simpa using h

private theorem homogeneousComponent_two_mul_right_one_degreeFourHB
    (a q : HomogeneousPolynomial) (hq : q.IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 2 (a * q) =
      MvPolynomial.homogeneousComponent 1 a * q := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ)
    (a := a) (b := q) hq (by omega : 1 ≤ 2)
  rw [coe_decompose_homogeneousSubmodule_degreeFourHB,
    coe_decompose_homogeneousSubmodule_degreeFourHB] at h
  simpa using h

/-- A literal quartic relation remains a relation after restricting its
cubic coefficients and linear factors to the flat operator algebra. -/
theorem sum_flatRhoThree_mul_flatRhoOne_eq_zero_of_sum_formMul_eq_zero
    {n : ℕ} {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Fin n → Form 3) (x : Fin n → Form 1)
    (hzero : ∑ i : Fin n, formMul (f i) (x i) = 0) :
    ∑ i : Fin n,
      flatRhoThree hflat (f i) * flatRhoOne hflat (x i) = 0 := by
  let z := ∑ i : Fin n,
    flatRhoThree hflat (f i) * flatRhoOne hflat (x i)
  have hfour : apolarMul34 lambda ell
      (flatLefschetzMap lambda ell
        (flatOperatorEvaluation hflat z)) = 0 := by
    calc
      apolarMul34 lambda ell
          (flatLefschetzMap lambda ell
            (flatOperatorEvaluation hflat z)) =
          ∑ i : Fin n,
            apolarPieceFourMk lambda (formMul (f i) (x i)) := by
        simp only [z, map_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        rw [mul_comm]
        exact apolarMul34_flatOperatorProduct hflat (f i) (x i)
      _ = apolarPieceFourMk lambda
          (∑ i : Fin n, formMul (f i) (x i)) := by simp
      _ = 0 := by rw [hzero]; simp
  have hflatZero : flatLefschetzMap lambda ell
      (flatOperatorEvaluation hflat z) = 0 :=
    apolarMul34_injective_of_flat hflat (by simpa using hfour)
  have hevalZero : flatOperatorEvaluation hflat z = 0 :=
    hflat.1 (by simpa using hflatZero)
  exact flatOperatorEvaluation_injective hflat (by simpa [z] using hevalZero)

/-- Converse compatibility: a flat relation with cubic coefficients gives a
degree-four apolar relation. -/
theorem sum_formMul_mem_leftApolarKernel_four_of_flat_relation_fin
    {n : ℕ} {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (f : Fin n → Form 3) (x : Fin n → Form 1)
    (hzero : ∑ i : Fin n,
      flatRhoThree hflat (f i) * flatRhoOne hflat (x i) = 0) :
    (∑ i : Fin n, formMul (f i) (x i)) ∈
      leftApolarKernel lambda 4 2 := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change apolarPieceFourMk lambda
      (∑ i : Fin n, formMul (f i) (x i)) = 0
  rw [map_sum]
  calc
    (∑ i : Fin n, apolarPieceFourMk lambda (formMul (f i) (x i))) =
        ∑ i : Fin n,
          apolarMul34 lambda ell
            (flatLefschetzMap lambda ell
              (flatOperatorEvaluation hflat
                (flatRhoOne hflat (x i) * flatRhoThree hflat (f i)))) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (apolarMul34_flatOperatorProduct hflat (f i) (x i)).symm
    _ = apolarMul34 lambda ell
        (flatLefschetzMap lambda ell
          (flatOperatorEvaluation hflat
            (∑ i : Fin n,
              flatRhoOne hflat (x i) * flatRhoThree hflat (f i)))) := by simp
    _ = 0 := by
      rw [show (∑ i : Fin n,
          flatRhoOne hflat (x i) * flatRhoThree hflat (f i)) = 0 by
        simpa [mul_comm] using hzero]
      simp

/-- Every quartic-coefficient relation on a primitive flat `(3,3)` quadratic
triple is generated, in exactly the required degree, by cubic multiples of
the two Hilbert--Burch rows. -/
theorem exists_cubic_hilbertBurch_coefficients_of_quartic_relation_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s)
    (r : Fin 3 → Form 4)
    (hr : indexedFormMulMap
      (degreeTwoApolarQuadrics33 lambda h2) r = 0) :
    ∃ b : Fin 2 → Form 3, ∀ i : Fin 3,
      r i = formMul (s 0 i) (b 0) + formMul (s 1 i) (b 1) := by
  let q : Fin 3 → Form 2 := degreeTwoApolarQuadrics33 lambda h2
  let Q : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (q i)
  let u : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (s 0 i)
  let v : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (s 1 i)
  let R : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (r i)
  have hQHomogeneous : ∀ i : Fin 3, (Q i).IsHomogeneous 2 :=
    fun i ↦ homogenizeForm_isHomogeneous (q i)
  have huHomogeneous : ∀ i : Fin 3, (u i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 0 i)
  have hvHomogeneous : ∀ i : Fin 3, (v i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 1 i)
  have hRHomogeneous : ∀ i : Fin 3, (R i).IsHomogeneous 4 :=
    fun i ↦ homogenizeForm_isHomogeneous (r i)
  have hQNe : Q ≠ 0 := by
    intro hzero
    have hqzero : q 0 = 0 := by
      apply homogenizeForm_injective 2
      simpa [Q] using congrFun hzero (0 : Fin 3)
    exact LinearIndependent.ne_zero (0 : Fin 3)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2) hqzero
  have huRel : koszulDot3 Q u = 0 := by
    have hrel := relation_of_hasHilbertBurchMinors33 lambda h2 s hs 0
    have h := congrArg (@homogenizeForm 3) hrel
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, u] using h
  have hvRel : koszulDot3 Q v = 0 := by
    have hrel := relation_of_hasHilbertBurchMinors33 lambda h2 s hs 1
    have h := congrArg (@homogenizeForm 3) hrel
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, v] using h
  have hcrossNe : koszulCross3 u v ≠ 0 := by
    obtain ⟨c, hc, hq⟩ := hs
    intro hcross
    have hminorZero : hilbertBurchMinors s = 0 := by
      funext i
      apply homogenizeForm_injective 2
      have hi := congrFun hcross i
      fin_cases i <;>
        simpa [u, v, hilbertBurchMinors, koszulCross3] using hi
    have hqzero : degreeTwoApolarQuadrics33 lambda h2 = 0 := by
      funext i
      rw [hq i, hminorZero]
      simp
    exact LinearIndependent.ne_zero (0 : Fin 3)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
      (by simpa using congrFun hqzero (0 : Fin 3))
  obtain ⟨_c, _hc, _hcross, hExact, _hInjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive
      (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2)
      hQHomogeneous huHomogeneous hvHomogeneous hQNe hcrossNe huRel hvRel
  have hRRel : koszulDot3 Q R = 0 := by
    rw [indexedFormMulMap_apply, Fin.sum_univ_three] at hr
    have h := congrArg (@homogenizeForm 6) hr
    simpa [koszulDot3, Fin.sum_univ_three, Q, q, R,
      homogenizeForm_add, homogenizeForm_formMul] using h
  obtain ⟨beta, hbeta⟩ := hExact R hRRel
  let beta3 : Fin 2 → HomogeneousPolynomial :=
    fun j ↦ MvPolynomial.homogeneousComponent 3 (beta j)
  have hbeta3 : ∀ j : Fin 2, (beta3 j).IsHomogeneous 3 :=
    fun j ↦ MvPolynomial.homogeneousComponent_isHomogeneous 3 (beta j)
  choose b hb using fun j ↦
    exists_form_homogenizeForm_eq_of_isHomogeneous (hbeta3 j)
  refine ⟨b, ?_⟩
  intro i
  apply homogenizeForm_injective 4
  have hi := congrFun hbeta i
  have hi4 := congrArg (MvPolynomial.homogeneousComponent 4) hi
  have hRi : MvPolynomial.homogeneousComponent 4 (R i) = R i := by
    simpa using MvPolynomial.homogeneousComponent_of_mem (hRHomogeneous i)
  rw [hRi] at hi4
  simp only [hilbertBurchColumnCombination] at hi4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi4
  rw [map_add] at hi4
  rw [mul_comm (u i), mul_comm (v i)] at hi4
  rw [homogeneousComponent_four_mul_right_one
      (beta 0) (u i) (huHomogeneous i),
    homogeneousComponent_four_mul_right_one
      (beta 1) (v i) (hvHomogeneous i)] at hi4
  simpa [R, u, v, beta3, hb, homogenizeForm_add,
    homogenizeForm_formMul, mul_comm] using hi4.symm

/-- Degree-two companion: quadratic coefficient relations on the three
quadratic minors are linear multiples of the two Hilbert--Burch rows. -/
theorem exists_linear_hilbertBurch_coefficients_of_quadratic_relation_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s)
    (r : Fin 3 → Form 2)
    (hr : indexedFormMulMap
      (degreeTwoApolarQuadrics33 lambda h2) r = 0) :
    ∃ b : Fin 2 → Form 1, ∀ i : Fin 3,
      r i = formMul (s 0 i) (b 0) + formMul (s 1 i) (b 1) := by
  let q : Fin 3 → Form 2 := degreeTwoApolarQuadrics33 lambda h2
  let Q : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (q i)
  let u : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (s 0 i)
  let v : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (s 1 i)
  let R : Fin 3 → HomogeneousPolynomial := fun i ↦ homogenizeForm (r i)
  have hQHomogeneous : ∀ i : Fin 3, (Q i).IsHomogeneous 2 :=
    fun i ↦ homogenizeForm_isHomogeneous (q i)
  have huHomogeneous : ∀ i : Fin 3, (u i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 0 i)
  have hvHomogeneous : ∀ i : Fin 3, (v i).IsHomogeneous 1 :=
    fun i ↦ homogenizeForm_isHomogeneous (s 1 i)
  have hRHomogeneous : ∀ i : Fin 3, (R i).IsHomogeneous 2 :=
    fun i ↦ homogenizeForm_isHomogeneous (r i)
  have hQNe : Q ≠ 0 := by
    intro hzero
    have hqzero : q 0 = 0 := by
      apply homogenizeForm_injective 2
      simpa [Q] using congrFun hzero (0 : Fin 3)
    exact LinearIndependent.ne_zero (0 : Fin 3)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2) hqzero
  have huRel : koszulDot3 Q u = 0 := by
    have hrel := relation_of_hasHilbertBurchMinors33 lambda h2 s hs 0
    have h := congrArg (@homogenizeForm 3) hrel
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, u] using h
  have hvRel : koszulDot3 Q v = 0 := by
    have hrel := relation_of_hasHilbertBurchMinors33 lambda h2 s hs 1
    have h := congrArg (@homogenizeForm 3) hrel
    simpa [quadricLinearRelationMap, koszulDot3,
      Fin.sum_univ_three, Q, q, v] using h
  have hcrossNe : koszulCross3 u v ≠ 0 := by
    obtain ⟨c, _hc, hq⟩ := hs
    intro hcross
    have hminorZero : hilbertBurchMinors s = 0 := by
      funext i
      apply homogenizeForm_injective 2
      have hi := congrFun hcross i
      fin_cases i <;>
        simpa [u, v, hilbertBurchMinors, koszulCross3] using hi
    have hqzero : degreeTwoApolarQuadrics33 lambda h2 = 0 := by
      funext i
      rw [hq i, hminorZero]
      simp
    exact LinearIndependent.ne_zero (0 : Fin 3)
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2)
      (by simpa using congrFun hqzero (0 : Fin 3))
  obtain ⟨_c, _hc, _hcross, hExact, _hInjective⟩ :=
    homogeneousHilbertBurch_descent_of_primitive
      (degreeTwoApolarQuadrics33_isPrimitive lambda h1 h2)
      hQHomogeneous huHomogeneous hvHomogeneous hQNe hcrossNe huRel hvRel
  have hRRel : koszulDot3 Q R = 0 := by
    rw [indexedFormMulMap_apply, Fin.sum_univ_three] at hr
    have h := congrArg (@homogenizeForm 4) hr
    simpa [koszulDot3, Fin.sum_univ_three, Q, q, R,
      homogenizeForm_add, homogenizeForm_formMul] using h
  obtain ⟨beta, hbeta⟩ := hExact R hRRel
  let beta1 : Fin 2 → HomogeneousPolynomial :=
    fun j ↦ MvPolynomial.homogeneousComponent 1 (beta j)
  have hbeta1 : ∀ j : Fin 2, (beta1 j).IsHomogeneous 1 :=
    fun j ↦ MvPolynomial.homogeneousComponent_isHomogeneous 1 (beta j)
  choose b hb using fun j ↦
    exists_form_homogenizeForm_eq_of_isHomogeneous (hbeta1 j)
  refine ⟨b, ?_⟩
  intro i
  apply homogenizeForm_injective 2
  have hi := congrFun hbeta i
  have hi2 := congrArg (MvPolynomial.homogeneousComponent 2) hi
  have hRi : MvPolynomial.homogeneousComponent 2 (R i) = R i := by
    simpa using MvPolynomial.homogeneousComponent_of_mem (hRHomogeneous i)
  rw [hRi] at hi2
  simp only [hilbertBurchColumnCombination] at hi2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi2
  rw [map_add] at hi2
  rw [mul_comm (u i), mul_comm (v i)] at hi2
  rw [homogeneousComponent_two_mul_right_one_degreeFourHB
      (beta 0) (u i) (huHomogeneous i),
    homogeneousComponent_two_mul_right_one_degreeFourHB
      (beta 1) (v i) (hvHomogeneous i)] at hi2
  simpa [R, u, v, beta1, hb, homogenizeForm_add,
    homogenizeForm_formMul, mul_comm] using hi2.symm

/-- In the flat `(3,3)` case the quadratic apolar generators generate the
whole degree-four apolar kernel. -/
theorem range_quadricQuadraticProductMap_eq_apolarKernel_four_33
    (lambda : ApolarFunctional)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s) :
    LinearMap.range (indexedFormMulMap (b := 2)
      (degreeTwoApolarQuadrics33 lambda h2)) =
        leftApolarKernel lambda 4 2 := by
  let q := degreeTwoApolarQuadrics33 lambda h2
  let T := indexedFormMulMap (b := 2) q
  have hrangeLe : LinearMap.range T ≤ leftApolarKernel lambda 4 2 := by
    rintro _ ⟨r, rfl⟩
    rw [indexedFormMulMap_apply]
    exact Submodule.sum_mem _ fun i _hi ↦
      formMul_mem_leftApolarKernel (q i) (r i)
        (degreeTwoApolarQuadrics33_mem lambda h2 i)
  have hkerLe : Module.finrank ℝ (LinearMap.ker T) ≤ 6 := by
    let G : (Fin 2 → Form 1) →ₗ[ℝ] (Fin 3 → Form 2) := {
      toFun b i := formMul (s 0 i) (b 0) + formMul (s 1 i) (b 1)
      map_add' := by
        intro b c
        funext i
        simp [formMul_add_right]
        abel
      map_smul' := by
        intro x b
        funext i
        simp [formMul_smul_right] }
    have hkerRange : LinearMap.ker T ≤ LinearMap.range G := by
      intro r hr
      obtain ⟨b, hb⟩ :=
        exists_linear_hilbertBurch_coefficients_of_quadratic_relation_33
          lambda h1 h2 s hs r (LinearMap.mem_ker.mp hr)
      exact ⟨b, funext fun i ↦ (hb i).symm⟩
    calc
      Module.finrank ℝ (LinearMap.ker T) ≤
          Module.finrank ℝ (LinearMap.range G) :=
        Submodule.finrank_mono hkerRange
      _ ≤ Module.finrank ℝ (Fin 2 → Form 1) :=
        LinearMap.finrank_range_le G
      _ = 6 := by rw [Module.finrank_pi_fintype]; simp [finrank_form_one]
  have hrangeDim : 12 ≤ Module.finrank ℝ (LinearMap.range T) := by
    have hrankNullity := T.finrank_range_add_finrank_ker
    have hdomain : Module.finrank ℝ (Fin 3 → Form 2) = 18 := by
      rw [Module.finrank_pi_fintype]
      simp [finrank_form_two]
    rw [hdomain] at hrankNullity
    omega
  change LinearMap.range T = leftApolarKernel lambda 4 2
  apply Submodule.eq_of_le_of_finrank_eq hrangeLe
  have hkerFour : Module.finrank ℝ (leftApolarKernel lambda 4 2) = 12 := by
    have hrank := (apolarPairingAt lambda 4 2).finrank_range_add_finrank_ker
    rw [finrank_form_four] at hrank
    have h4 : apolarHilbertValue lambda 4 2 = 3 := by
      rw [apolarHilbertValue_comm lambda 4 2]
      exact h2
    change Module.finrank ℝ
        (LinearMap.range (apolarPairingAt lambda 4 2)) = 3 at h4
    rw [h4] at hrank
    change Module.finrank ℝ
      (LinearMap.ker (apolarPairingAt lambda 4 2)) = 12
    omega
  have hrangeUpper : Module.finrank ℝ (LinearMap.range T) ≤ 12 :=
    (Submodule.finrank_mono hrangeLe).trans_eq hkerFour
  have hrangeEq : Module.finrank ℝ (LinearMap.range T) = 12 := by omega
  rw [hrangeEq, hkerFour]

end TernarySextic
