import TernarySextic.TernarySexticProof.FlatRankOneInterpolationObstruction

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # A coarse product-space bound for the rank-one obstruction

The kernel of coordinatewise flat evaluation consists exactly of coefficient
vectors whose entries lie in `ker flatRhoThree`.  Its image under the indexed
factor-product map is therefore the product of the factor span with that
kernel.  A sufficiently large degree-six product space gives a convenient
upper bound on the *ambient* obstruction quotient.  This criterion is only
sufficient: the sharp rank-one statement bounds the range of the
obstruction map, and does not require the product dimension below. -/

@[simp] theorem indexedFormMulMap_piSingle_apply
    {a b n : ℕ} (q : Fin n → Form a) (i : Fin n) (f : Form b) :
    indexedFormMulMap q (Pi.single i f) = formMul (q i) f := by
  classical
  rw [indexedFormMulMap_apply, Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j hji
    rw [Pi.single_eq_of_ne hji, formMul_zero_right]

/-- The image of coefficient vectors in a fixed subspace is the product of
that coefficient subspace with the span of the indexed factors. -/
theorem map_indexedFormMulMap_piSubmodule_eq_submoduleProduct
    {a b n : ℕ} (q : Fin n → Form a)
    (K : Submodule ℝ (Form b)) :
    (Submodule.pi Set.univ (fun _ : Fin n ↦ K)).map
        (indexedFormMulMap q) =
      submoduleProduct (Submodule.span ℝ (Set.range q)) K := by
  apply le_antisymm
  · rintro y ⟨v, hv, rfl⟩
    rw [indexedFormMulMap_apply]
    apply Submodule.sum_mem
    intro i _hi
    apply formMul_mem_submoduleProduct
    · exact Submodule.subset_span (Set.mem_range_self i)
    · exact hv i (Set.mem_univ i)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    let M := (Submodule.pi Set.univ (fun _ : Fin n ↦ K)).map
      (indexedFormMulMap q)
    change formMul (x.1 : Form a) (x.2 : Form b) ∈ M
    refine Submodule.span_induction
      (p := fun f _hf ↦ formMul f (x.2 : Form b) ∈ M)
      ?_ ?_ ?_ ?_ x.1.2
    · rintro f ⟨i, rfl⟩
      refine ⟨Pi.single i (x.2 : Form b), ?_, ?_⟩
      · intro j _hj
        by_cases hji : j = i
        · subst j
          rw [Pi.single_eq_same]
          exact x.2.2
        · rw [Pi.single_eq_of_ne hji]
          exact K.zero_mem
      · exact indexedFormMulMap_piSingle_apply q i (x.2 : Form b)
    · change formMul (0 : Form a) (x.2 : Form b) ∈ M
      rw [formMul_zero_left]
      exact M.zero_mem
    · intro f g _hf _hg hf hg
      rw [formMul_add_left]
      exact M.add_mem hf hg
    · intro r f _hf hf
      rw [formMul_smul_left]
      exact M.smul_mem r hf

/-- Coordinatewise flat-kernel vectors are the corresponding pi-submodule. -/
theorem ker_flatRhoThreeVector_eq_pi
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    LinearMap.ker (flatRhoThreeVector hflat) =
      Submodule.pi Set.univ
        (fun _ : Fin 5 ↦ LinearMap.ker (flatRhoThree hflat)) := by
  ext v
  constructor
  · intro hv i _hi
    rw [LinearMap.mem_ker] at hv
    change flatRhoThree hflat (v i) = 0
    exact congrFun hv i
  · intro hv
    rw [LinearMap.mem_ker]
    funext i
    exact LinearMap.mem_ker.mp (hv i (Set.mem_univ i))

/-- Exact identification of the rank-one obstruction subspace with a
degree-six product space. -/
theorem map_rankOneCoefficientKernel_eq_product
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    (LinearMap.ker (flatRhoThreeVector hflat)).map
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) =
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)) := by
  rw [ker_flatRhoThreeVector_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct
    (admissiblePointCubics u hu) (LinearMap.ker (flatRhoThree hflat))

/-- A `24`-dimensional product lower bound is strong enough to close the
rank-one local obstruction through its ambient quotient. -/
theorem rankOne_obstruction_finrank_le_four_of_product_ge_twentyFour
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (hproduct : 24 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    Module.finrank ℝ
      (Form 6 ⧸
        (LinearMap.ker (flatRhoThreeVector hflat)).map
          (indexedFormMulMap (b := 3)
            (admissiblePointCubics u hu))) ≤ 4 := by
  rw [map_rankOneCoefficientKernel_eq_product hflat u hu]
  have hdim :=
    (submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))).finrank_quotient_add_finrank
  have hsix : Module.finrank ℝ (Form (3 + 3)) = 28 := by
    simpa using finrank_form_six
  rw [hsix] at hdim
  change Module.finrank ℝ
    (Form (3 + 3) ⧸
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))) ≤ 4
  omega

/-- Product dimension at least `24` supplies the full rank-one interpolation
package. -/
theorem nonempty_flatSyzygyInterpolationData_of_rankOne_product_ge_twentyFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 1)
    (hproduct : 24 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))) :
    Nonempty (FlatSyzygyInterpolationData B p u ell hflat) := by
  apply nonempty_flatSyzygyInterpolationData_of_rankOne_obstruction_bound
    hu ell hflat h2
  exact rankOne_obstruction_finrank_le_four_of_product_ge_twentyFour
    hflat u hu hproduct

end TernarySextic
