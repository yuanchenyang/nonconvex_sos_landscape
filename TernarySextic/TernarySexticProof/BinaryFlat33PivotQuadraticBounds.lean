import TernarySextic.TernarySexticProof.BinaryFlat33QuadraticCorrectionCokernel
import TernarySextic.TernarySexticProof.BinaryFlat33SaturatedMinorObstruction
import TernarySextic.TernarySexticProof.FlatEssential33Obstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Unconditional dimensions in the binary `(3,3)` pivot problem

The correction cokernel has a fifty-dimensional coefficient domain.  In a
flat `(3,3)` algebra the coordinatewise restriction kernel has dimension
thirty-five, while the kernel of a single evaluated quadratic row has
dimension at least forty-seven.  A genuine scalar pivot also supplies a
nonzero pivot quadric, forcing at least seven dimensions in the invisible
degree-five product image.
-/

/-- A degree-three flat restriction onto a three-dimensional flat algebra
has a seven-dimensional kernel. -/
theorem finrank_ker_flatRhoThree_eq_seven_of_hilbert_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.finrank ℝ (LinearMap.ker (flatRhoThree hflat)) = 7 := by
  have hrange : LinearMap.range (flatRhoThree hflat) = ⊤ :=
    LinearMap.range_eq_top.mpr (flatRhoThree_surjective hflat)
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (flatRhoThree hflat)) = 3 := by
    have h := congrArg
      (fun S : Submodule ℝ (FlatOperatorAlgebra hflat) ↦
        Module.finrank ℝ S) hrange
    calc
      Module.finrank ℝ (LinearMap.range (flatRhoThree hflat)) =
          Module.finrank ℝ
            (⊤ : Submodule ℝ (FlatOperatorAlgebra hflat)) := h
      _ = Module.finrank ℝ (FlatOperatorAlgebra hflat) :=
        finrank_top ℝ (FlatOperatorAlgebra hflat)
      _ = 3 := by rw [finrank_flatOperatorAlgebra hflat, h2]
  have hnullity := (flatRhoThree hflat).finrank_range_add_finrank_ker
  have hEq : 3 + Module.finrank ℝ
      (LinearMap.ker (flatRhoThree hflat)) = 10 := by
    calc
      _ = Module.finrank ℝ (LinearMap.range (flatRhoThree hflat)) +
          Module.finrank ℝ (LinearMap.ker (flatRhoThree hflat)) := by
        rw [hrangeDim]
      _ = Module.finrank ℝ (Form 3) := hnullity
      _ = 10 := finrank_form_three
  omega

/-- Degree-two flat restriction has a three-dimensional kernel in the flat
`(3,3)` case. -/
theorem finrank_ker_flatRhoTwo_eq_three_of_hilbert_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.finrank ℝ (LinearMap.ker (flatRhoTwo hflat)) = 3 := by
  have hrange : LinearMap.range (flatRhoTwo hflat) = ⊤ :=
    LinearMap.range_eq_top.mpr (flatRhoTwo_surjective hflat)
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (flatRhoTwo hflat)) = 3 := by
    have h := congrArg
      (fun S : Submodule ℝ (FlatOperatorAlgebra hflat) ↦
        Module.finrank ℝ S) hrange
    calc
      Module.finrank ℝ (LinearMap.range (flatRhoTwo hflat)) =
          Module.finrank ℝ
            (⊤ : Submodule ℝ (FlatOperatorAlgebra hflat)) := h
      _ = Module.finrank ℝ (FlatOperatorAlgebra hflat) :=
        finrank_top ℝ (FlatOperatorAlgebra hflat)
      _ = 3 := by rw [finrank_flatOperatorAlgebra hflat, h2]
  have hnullity := (flatRhoTwo hflat).finrank_range_add_finrank_ker
  have hEq : 3 + Module.finrank ℝ
      (LinearMap.ker (flatRhoTwo hflat)) = 6 := by
    calc
      _ = Module.finrank ℝ (LinearMap.range (flatRhoTwo hflat)) +
          Module.finrank ℝ (LinearMap.ker (flatRhoTwo hflat)) := by
        rw [hrangeDim]
      _ = Module.finrank ℝ (Form 2) := hnullity
      _ = 6 := finrank_form_two
  omega

/-- Coordinatewise restriction of five cubic coefficients has the exact
kernel dimension `5 * (10 - 3) = 35`. -/
theorem finrank_ker_flatRhoThreeVector_eq_thirtyFive_of_hilbert_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    Module.finrank ℝ (LinearMap.ker (flatRhoThreeVector hflat)) = 35 := by
  have hrangeDim : Module.finrank ℝ
      (LinearMap.range (flatRhoThreeVector hflat)) = 15 := by
    exact finrank_range_flatRhoThreeVector_eq_fifteen_of_hilbert_three
      hflat h2
  have hdomain : Module.finrank ℝ (Fin 5 → Form 3) = 50 := by
    rw [Module.finrank_pi_fintype, finrank_form_three]
    norm_num
  have hnullity :=
    (flatRhoThreeVector hflat).finrank_range_add_finrank_ker
  have hEq : 15 + Module.finrank ℝ
      (LinearMap.ker (flatRhoThreeVector hflat)) = 50 := by
    calc
      _ = Module.finrank ℝ
            (LinearMap.range (flatRhoThreeVector hflat)) +
          Module.finrank ℝ
            (LinearMap.ker (flatRhoThreeVector hflat)) := by
        rw [hrangeDim]
      _ = Module.finrank ℝ (Fin 5 → Form 3) := hnullity
      _ = 50 := hdomain
  omega

/-- An evaluated row of five quadrics takes values in a three-dimensional
algebra, so its fifty-dimensional coefficient kernel has dimension at least
forty-seven. -/
theorem fortySeven_le_finrank_ker_flatQuadraticProductEvaluationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 5 → Form 2) :
    47 ≤ Module.finrank ℝ
      (LinearMap.ker (flatQuadraticProductEvaluationMap hflat q)) := by
  have hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  have hrange : Module.finrank ℝ
      (LinearMap.range (flatQuadraticProductEvaluationMap hflat q)) ≤ 3 := by
    exact (LinearMap.range
      (flatQuadraticProductEvaluationMap hflat q)).finrank_le.trans_eq hR
  have h :=
    (flatQuadraticProductEvaluationMap hflat q).finrank_range_add_finrank_ker
  have hdomain : Module.finrank ℝ (Fin 5 → Form 3) = 50 := by
    rw [Module.finrank_pi_fintype, finrank_form_three]
    norm_num
  rw [hdomain] at h
  have hEq : Module.finrank ℝ
        (LinearMap.range (flatQuadraticProductEvaluationMap hflat q)) +
      Module.finrank ℝ
        (LinearMap.ker (flatQuadraticProductEvaluationMap hflat q)) = 50 :=
    h
  omega

/-- The product by one nonzero member of the quadratic row embeds the
seven-dimensional cubic restriction kernel into the allowed correction
image. -/
theorem seven_le_finrank_flatQuadraticInvisibleProductImage
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (q : Fin 5 → Form 2) (i : Fin 5) (hqi : q i ≠ 0) :
    7 ≤ Module.finrank ℝ
      ((LinearMap.ker (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) q)) := by
  let K := LinearMap.ker (flatRhoThree hflat)
  let P := K.map (formMulLeft (b := 3) (q i))
  have hP_le : P ≤
      (LinearMap.ker (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) q) := by
    rintro _ ⟨z, hz, rfl⟩
    let v : Fin 5 → Form 3 := Pi.single i z
    refine ⟨v, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext j
      by_cases hji : j = i
      · subst j
        change flatRhoThree hflat (v i) = 0
        rw [show v i = z by simp [v]]
        exact LinearMap.mem_ker.mp hz
      · change flatRhoThree hflat (v j) = 0
        rw [show v j = 0 by simp [v, hji]]
        exact map_zero _
    · classical
      rw [indexedFormMulMap_apply, Fintype.sum_eq_single i]
      · rw [show v i = z by simp [v]]
        exact (formMulLeft_apply (q i) z).symm
      · intro j hji
        simp [v, Pi.single_eq_of_ne hji]
  have hinj : Function.Injective (formMulLeft (b := 3) (q i)) :=
    formMulLeft_injective hqi
  have hPK : Module.finrank ℝ P = Module.finrank ℝ K := by
    let f := (formMulLeft (b := 3) (q i)).domRestrict K
    have hfInj : Function.Injective f := by
      intro x y hxy
      exact Subtype.ext (hinj hxy)
    have hrange : LinearMap.range f = P := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.1, z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    rw [← hrange, LinearMap.finrank_range_of_inj hfInj]
  have hK : Module.finrank ℝ K = 7 := by
    exact finrank_ker_flatRhoThree_eq_seven_of_hilbert_three hflat h2
  calc
    7 = Module.finrank ℝ P := by omega
    _ ≤ _ := Submodule.finrank_mono hP_le

/-- One nonzero quadratic already contributes an injective ten-dimensional
copy of all cubic coefficients to the unrestricted degree-five product
space. -/
theorem ten_le_finrank_range_indexedFormMulMap_of_entry_ne_zero
    (q : Fin 5 → Form 2) (i : Fin 5) (hqi : q i ≠ 0) :
    10 ≤ Module.finrank ℝ
      (LinearMap.range (indexedFormMulMap (b := 3) q)) := by
  have hle : LinearMap.range (formMulLeft (b := 3) (q i)) ≤
      LinearMap.range (indexedFormMulMap (b := 3) q) := by
    rintro _ ⟨z, rfl⟩
    classical
    refine ⟨Pi.single i z, ?_⟩
    rw [indexedFormMulMap_apply, Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same]
      exact (formMulLeft_apply (q i) z).symm
    · intro j hji
      simp [Pi.single_eq_of_ne hji]
  have hdim := finrank_range_formMulLeft (b := 3) hqi
  rw [finrank_form_three] at hdim
  calc
    10 = Module.finrank ℝ
        (LinearMap.range (formMulLeft (b := 3) (q i))) := hdim.symm
    _ ≤ _ := Submodule.finrank_mono hle

/-- The pivoted cubic difference is multiplication of its pivot quadric by
the complete-intersection linear generator. -/
theorem scalarPivotCubicDifference_eq_formMul
    {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k i : Fin 5) :
    c k • admissiblePointCubics u hu i -
        c i • admissiblePointCubics u hu k =
      formMul e (flat33ScalarPivotQuadrics a c k i) := by
  apply Subtype.ext
  simp [hdecomp, flat33ScalarPivotQuadrics, formMul,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- Away from a nonzero scalar pivot, every pivot quadric is nonzero.  This
uses only independence of the five factor cubics and the genuine
complete-intersection presentation. -/
theorem flat33ScalarPivotQuadrics_ne_zero_of_ne
    {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k i : Fin 5) (hk : c k ≠ 0) (hik : i ≠ k) :
    flat33ScalarPivotQuadrics a c k i ≠ 0 := by
  intro hq
  have hdifference : c k • u i - c i • u k = 0 := by
    have h := scalarPivotCubicDifference_eq_formMul
      hu e g a c hdecomp k i
    have hval := congrArg Subtype.val h
    simpa [admissiblePointCubics, hq] using hval
  rw [Fintype.linearIndependent_iff] at hli
  let r : Fin 5 → ℝ := Pi.single i (c k) - Pi.single k (c i)
  have hrsum : ∑ j : Fin 5, r j • u j = 0 := by
    classical
    have hsingle : ∀ (j : Fin 5) (x : ℝ),
        (∑ t : Fin 5, (Pi.single j x : Fin 5 → ℝ) t • u t) =
          x • u j := by
      intro j x
      rw [Fintype.sum_eq_single j]
      · simp
      · intro t htj
        simp [Pi.single_eq_of_ne htj]
    dsimp only [r]
    simp_rw [Pi.sub_apply, sub_smul]
    rw [Finset.sum_sub_distrib, hsingle i (c k), hsingle k (c i),
      hdifference]
  have hrzero := hli r hrsum
  have hi := hrzero i
  simp [r, hik] at hi
  exact hk hi

/-- Four independent pivot quadrics cannot all disappear under a quotient
map whose polynomial kernel has dimension three.  This is the fixed-pivot
form needed to obtain a nonzero evaluated quadratic coefficient. -/
theorem exists_flatRhoTwo_pivotQuadric_ne_zero_at_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hc : c 4 ≠ 0)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g) :
    ∃ i : Fin 4,
      flatRhoTwo hflat (quadraticScalarPivotMinorFamily a c i) ≠ 0 := by
  have hminorLI : LinearIndependent ℝ
      (quadraticScalarPivotMinorFamily a c) :=
    quadraticScalarPivotMinorFamily_linearIndependent
      (admissiblePointCubics u hu) e g a c
        (by
          rw [Fintype.linearIndependent_iff] at hli ⊢
          intro r hr i
          apply hli r _ i
          have hrVal := congrArg Subtype.val hr
          simpa [admissiblePointCubics] using hrVal)
        hc hdecomp
  by_contra hzero
  push Not at hzero
  have hspanLe : Submodule.span ℝ
      (Set.range (quadraticScalarPivotMinorFamily a c)) ≤
      LinearMap.ker (flatRhoTwo hflat) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hzero i)
  have hspanDim : Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range (quadraticScalarPivotMinorFamily a c))) = 4 := by
    rw [finrank_span_eq_card hminorLI]
    simp
  have hkerDim : Module.finrank ℝ
      (LinearMap.ker (flatRhoTwo hflat)) = 3 :=
    finrank_ker_flatRhoTwo_eq_three_of_hilbert_three hflat h2
  have hle := Submodule.finrank_mono hspanLe
  rw [hspanDim, hkerDim] at hle
  omega

/-- At a nonzero fourth scalar pivot the evaluated quadratic row has
nonzero range, so its kernel has dimension at most forty-nine. -/
theorem finrank_ker_flatQuadraticProductEvaluationMap_le_fortyNine_at_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hc : c 4 ≠ 0)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g) :
    Module.finrank ℝ
      (LinearMap.ker
        (flatQuadraticProductEvaluationMap hflat
          (flat33ScalarPivotQuadrics a c 4))) ≤ 49 := by
  obtain ⟨i, hi⟩ := exists_flatRhoTwo_pivotQuadric_ne_zero_at_four
    hu hli ell hflat h2 e g a c hc hdecomp
  let j : Fin 5 := Fin.castSucc i
  have hqj : quadraticScalarPivotMinorFamily a c i =
      flat33ScalarPivotQuadrics a c 4 j := by
    fin_cases i <;>
      rfl
  obtain ⟨w, hw⟩ := flatRhoThree_surjective hflat 1
  let v : Fin 5 → Form 3 := Pi.single j w
  have hvalue : flatQuadraticProductEvaluationMap hflat
      (flat33ScalarPivotQuadrics a c 4) v =
      flatRhoTwo hflat (quadraticScalarPivotMinorFamily a c i) := by
    classical
    rw [flatQuadraticProductEvaluationMap_apply,
      Fintype.sum_eq_single j]
    · rw [show v j = w by simp [v], hw]
      calc
        1 * flatRhoTwo hflat (flat33ScalarPivotQuadrics a c 4 j) =
            flatRhoTwo hflat (flat33ScalarPivotQuadrics a c 4 j) :=
          (instCommRingFlatOperatorAlgebra hflat).one_mul _
        _ = flatRhoTwo hflat
            (quadraticScalarPivotMinorFamily a c i) := by rw [hqj]
    · intro t htj
      rw [show v t = 0 by simp [v, htj], map_zero]
      exact (instCommRingFlatOperatorAlgebra hflat).zero_mul _
  have hvNotKer : v ∉ LinearMap.ker
      (flatQuadraticProductEvaluationMap hflat
        (flat33ScalarPivotQuadrics a c 4)) := by
    intro hv
    have hvzero := LinearMap.mem_ker.mp hv
    rw [hvalue] at hvzero
    exact hi hvzero
  have hkerLt : LinearMap.ker
      (flatQuadraticProductEvaluationMap hflat
        (flat33ScalarPivotQuadrics a c 4)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hvNotKer
    rw [htop]
    trivial
  have hdimLt := Submodule.finrank_lt_finrank_of_lt hkerLt
  have hdomain : Module.finrank ℝ (Fin 5 → Form 3) = 50 := by
    rw [Module.finrank_pi_fintype, finrank_form_three]
    norm_num
  rw [finrank_top, hdomain] at hdimLt
  omega

/-- Every genuine nonzero scalar pivot therefore gives a seven-dimensional
unconditional lower bound for the allowed side of the correction cokernel. -/
theorem seven_le_finrank_pivotQuadraticInvisibleProductImage
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g)
    (k i : Fin 5) (hk : c k ≠ 0) (hik : i ≠ k) :
    7 ≤ Module.finrank ℝ
      ((LinearMap.ker (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3)
          (flat33ScalarPivotQuadrics a c k))) := by
  apply seven_le_finrank_flatQuadraticInvisibleProductImage
    hflat h2 (flat33ScalarPivotQuadrics a c k) i
  exact flat33ScalarPivotQuadrics_ne_zero_of_ne
    hu hli e g a c hdecomp k i hk hik

/-- Gcd-freeness supplies a nonzero scalar pivot.  At that pivot all three
unconditional dimension facts needed before the Tor/correction step hold:
the coefficient restriction kernel has dimension thirty-five, the evaluated
relation kernel has dimension at least forty-seven, and the invisible and
unrestricted polynomial product images have dimensions at least seven and
ten respectively. -/
theorem exists_scalarPivot_with_unconditional_quadraticCorrectionBounds
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (he : e ≠ 0)
    (hdecomp : ∀ t : Fin 5,
      admissiblePointCubics u hu t = formMul e (a t) + c t • g) :
    ∃ k : Fin 5,
      c k ≠ 0 ∧
      Module.finrank ℝ
          (LinearMap.ker (flatRhoThreeVector hflat)) = 35 ∧
      47 ≤ Module.finrank ℝ
          (LinearMap.ker
            (flatQuadraticProductEvaluationMap hflat
              (flat33ScalarPivotQuadrics a c k))) ∧
      7 ≤ Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (flat33ScalarPivotQuadrics a c k))) ∧
      10 ≤ Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 3)
              (flat33ScalarPivotQuadrics a c k))) := by
  have heVal : e.1 ≠ 0 := by
    intro heVal
    apply he
    exact Subtype.ext heVal
  obtain ⟨k, hk⟩ := exists_scalarCofactor_ne_zero_of_gcdFree
    hu e g a c heVal hdecomp hgcdFree
  obtain ⟨i, hik⟩ := Fintype.exists_ne_of_one_lt_card (by norm_num) k
  have hqi : flat33ScalarPivotQuadrics a c k i ≠ 0 :=
    flat33ScalarPivotQuadrics_ne_zero_of_ne
      hu hli e g a c hdecomp k i hk hik
  refine ⟨k, hk,
    finrank_ker_flatRhoThreeVector_eq_thirtyFive_of_hilbert_three hflat h2,
    fortySeven_le_finrank_ker_flatQuadraticProductEvaluationMap
      hflat h2 (flat33ScalarPivotQuadrics a c k), ?_, ?_⟩
  · exact seven_le_finrank_flatQuadraticInvisibleProductImage
      hflat h2 (flat33ScalarPivotQuadrics a c k) i hqi
  · exact ten_le_finrank_range_indexedFormMulMap_of_entry_ne_zero
      (flat33ScalarPivotQuadrics a c k) i hqi

end TernarySextic
