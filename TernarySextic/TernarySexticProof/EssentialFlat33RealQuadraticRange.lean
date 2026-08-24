import TernarySextic.TernarySexticProof.FlatRankOneStandardPointGrowthContradiction
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticProductRangeLoss
import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroLocalCoordinates
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowElevenBudget
import TernarySextic.TernarySexticProof.EssentialFlat33NonrealQuadraticRangeFiber
import TernarySextic.TernarySexticProof.EssentialFlat33RangeFiberCriterion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The real point quadratic range bound

The standard-point visible-growth calculation is invariant under a
projective linear change of coordinates.  We package that transport here
and apply it to the real maximal fibers of an essential flat `(3,3)`
algebra.  Maximal quadratic obstruction rank five would force the full
quintic factor shadow to have dimension at least twenty, contradicting its
containment in the eighteen-dimensional degree-five apolar kernel.
-/

/-- A projective change transports a product of two homogeneous subspaces
to the product of their transported subspaces. -/
theorem map_submoduleProduct_projectiveLinearBasisChangeForm
    (source target : Module.Basis (Fin 3) ℝ (Form 1))
    {a b : ℕ} (H : Submodule ℝ (Form a))
    (K : Submodule ℝ (Form b)) :
    (submoduleProduct H K).map
        (projectiveLinearBasisChangeForm source target (a + b)) =
      submoduleProduct
        (H.map (projectiveLinearBasisChangeForm source target a))
        (K.map (projectiveLinearBasisChangeForm source target b)) := by
  let C := fun d ↦ projectiveLinearBasisChangeForm source target d
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine Submodule.span_induction
      (p := fun z _hz ↦ C (a + b) z ∈
        submoduleProduct (H.map (C a)) (K.map (C b))) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, rfl⟩
      have hx : C a x.1 ∈ H.map (C a) := ⟨x.1, x.1.2, rfl⟩
      have hy : C b x.2 ∈ K.map (C b) := ⟨x.2, x.2.2, rfl⟩
      rw [projectiveLinearBasisChangeForm_formMul]
      exact formMul_mem_submoduleProduct hx hy
    · simp
    · intro x y _hx _hy hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _hx hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨h, hh, hx⟩ := x.1.2
    obtain ⟨k, hk, hy⟩ := x.2.2
    refine ⟨formMul h k, formMul_mem_submoduleProduct hh hk, ?_⟩
    rw [projectiveLinearBasisChangeForm_formMul, hx, hy]

/-- The degree-one standard-point kernel is the span of the two visible
coordinate forms. -/
theorem ker_standardPointEvaluation_one_eq_span_variables :
    LinearMap.ker (standardPointEvaluation 1) =
      Submodule.span ℝ (Set.range fun i : Fin 2 ↦ variableLinearForm i) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr
      (standardPointEvaluation_variableLinearForm i)
  · rw [finrank_span_eq_card variableLinearForms_linearIndependent]
    have hrange : LinearMap.range (standardPointEvaluation 1) = ⊤ :=
      LinearMap.range_eq_top.mpr (standardPointEvaluation_surjective 1)
    have hnullity := (standardPointEvaluation 1).finrank_range_add_finrank_ker
    rw [hrange, finrank_top, finrank_form_one] at hnullity
    norm_num at hnullity ⊢
    omega

/-- Any two-dimensional plane of linear forms is the image of the standard
point plane under a projective linear change. -/
theorem exists_projectiveBasisChange_map_standardPointLinearKernel
    (N : Submodule ℝ (Form 1)) (hN : Module.finrank ℝ N = 2) :
    ∃ source : Module.Basis (Fin 3) ℝ (Form 1),
      (LinearMap.ker (standardPointEvaluation 1)).map
          (projectiveLinearBasisChangeForm
            source taggedStandardLinearBasis 1) = N := by
  obtain ⟨d, hd, hspan⟩ :=
    exists_independent_linearPair_span_eq_of_finrank_two N hN
  obtain ⟨x, hdx⟩ := exists_linearIndependent_snoc_of_lt_finrank hd (by
    rw [finrank_form_one]
    norm_num)
  let family : Fin 3 → Form 1 := Fin.snoc d x
  have hfamily : LinearIndependent ℝ family := by
    exact hdx
  let source : Module.Basis (Fin 3) ℝ (Form 1) :=
    basisOfLinearIndependentOfCardEqFinrank hfamily (by
      rw [Fintype.card_fin, finrank_form_one])
  refine ⟨source, ?_⟩
  have hsource (i : Fin 3) : source i = family i := by
    exact congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank hfamily
        (by rw [Fintype.card_fin, finrank_form_one])) i
  have hchange (i : Fin 2) :
      projectiveLinearBasisChangeForm source taggedStandardLinearBasis 1
          (variableLinearForm i) = d i := by
    apply homogenizeForm_injective 1
    rw [homogenizeForm_projectiveLinearBasisChangeForm]
    have hvar : homogenizeForm (variableLinearForm i) =
        MvPolynomial.X i.castSucc := by
      simpa [taggedStandardLinearFamily] using
        (homogenizeForm_taggedStandardLinearFamily i.castSucc)
    rw [hvar, projectiveLinearBasisChange_toStandard_X, hsource]
    simp [family]
  rw [ker_standardPointEvaluation_one_eq_span_variables]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction
      (p := fun f _hf ↦
        projectiveLinearBasisChangeForm source taggedStandardLinearBasis 1 f
          ∈ N) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      rw [hchange]
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    · simp
    · intro f g _hf _hg hfmem hgmem
      rw [map_add]
      exact N.add_mem hfmem hgmem
    · intro r f _hf hfmem
      rw [map_smul]
      exact N.smul_mem r hfmem
  · let C := projectiveLinearBasisChangeFormEquiv
        source taggedStandardLinearBasis 1
    change Module.finrank ℝ
        ((Submodule.span ℝ (Set.range fun i : Fin 2 ↦
          variableLinearForm i)).map C.toLinearMap) = Module.finrank ℝ N
    rw [LinearEquiv.finrank_map_eq,
      finrank_span_eq_card variableLinearForms_linearIndependent, hN]
    norm_num

/-- Coordinate-invariant form of the standard visible growth bound in
degree three. -/
theorem finrank_pointPlaneVisibleProduct_degree_three_ge_seven
    (Q : Submodule ℝ (Form 3)) (N : Submodule ℝ (Form 1))
    (hQ : 5 ≤ Module.finrank ℝ Q)
    (hN : Module.finrank ℝ N = 2) :
    7 ≤ Module.finrank ℝ (submoduleProduct Q N) := by
  obtain ⟨source, hsource⟩ :=
    exists_projectiveBasisChange_map_standardPointLinearKernel N hN
  let C1 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 1
  let C3 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 3
  let C4 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 4
  let Q0 := Q.map C3.symm.toLinearMap
  have hQ0 : 5 ≤ Module.finrank ℝ Q0 := by
    rw [show Q0 = Q.map C3.symm.toLinearMap by rfl,
      LinearEquiv.finrank_map_eq]
    exact hQ
  have hstd :=
    finrank_standardPointVisibleProduct_degree_three_ge_seven Q0 hQ0
  have hmap := map_submoduleProduct_projectiveLinearBasisChangeForm
    source taggedStandardLinearBasis Q0
      (LinearMap.ker (standardPointEvaluation 1))
  have hQmap : Q0.map C3.toLinearMap = Q := by
    ext q
    constructor
    · rintro ⟨q0, ⟨q', hq', rfl⟩, rfl⟩
      simpa [C3] using hq'
    · intro hq
      refine ⟨C3.symm q, ⟨q, hq, rfl⟩, ?_⟩
      exact C3.apply_symm_apply q
  have hproductMap :
      (submoduleProduct Q0
          (LinearMap.ker (standardPointEvaluation 1))).map C4.toLinearMap =
        submoduleProduct Q N := by
    change
      (submoduleProduct Q0
          (LinearMap.ker (standardPointEvaluation 1))).map C4.toLinearMap =
        submoduleProduct (Q0.map C3.toLinearMap)
          ((LinearMap.ker (standardPointEvaluation 1)).map C1.toLinearMap)
      at hmap
    have hsource' :
        (LinearMap.ker (standardPointEvaluation 1)).map C1.toLinearMap = N := by
      simpa only [C1] using hsource
    rw [hQmap, hsource'] at hmap
    exact hmap
  rw [← hproductMap, LinearEquiv.finrank_map_eq]
  exact hstd

/-- Coordinate-invariant form of the standard visible growth bound in
degree four. -/
theorem finrank_pointPlaneVisibleProduct_degree_four_ge_fifteen
    (Q : Submodule ℝ (Form 4)) (N : Submodule ℝ (Form 1))
    (hQ : 12 ≤ Module.finrank ℝ Q)
    (hN : Module.finrank ℝ N = 2) :
    15 ≤ Module.finrank ℝ (submoduleProduct Q N) := by
  obtain ⟨source, hsource⟩ :=
    exists_projectiveBasisChange_map_standardPointLinearKernel N hN
  let C1 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 1
  let C4 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 4
  let C5 := projectiveLinearBasisChangeFormEquiv
    source taggedStandardLinearBasis 5
  let Q0 := Q.map C4.symm.toLinearMap
  have hQ0 : 12 ≤ Module.finrank ℝ Q0 := by
    rw [show Q0 = Q.map C4.symm.toLinearMap by rfl,
      LinearEquiv.finrank_map_eq]
    exact hQ
  have hstd :=
    finrank_standardPointVisibleProduct_degree_four_ge_fifteen Q0 hQ0
  have hmap := map_submoduleProduct_projectiveLinearBasisChangeForm
    source taggedStandardLinearBasis Q0
      (LinearMap.ker (standardPointEvaluation 1))
  have hQmap : Q0.map C4.toLinearMap = Q := by
    ext q
    constructor
    · rintro ⟨q0, ⟨q', hq', rfl⟩, rfl⟩
      simpa [C4] using hq'
    · intro hq
      refine ⟨C4.symm q, ⟨q, hq, rfl⟩, ?_⟩
      exact C4.apply_symm_apply q
  have hproductMap :
      (submoduleProduct Q0
          (LinearMap.ker (standardPointEvaluation 1))).map C5.toLinearMap =
        submoduleProduct Q N := by
    change
      (submoduleProduct Q0
          (LinearMap.ker (standardPointEvaluation 1))).map C5.toLinearMap =
        submoduleProduct (Q0.map C4.toLinearMap)
          ((LinearMap.ker (standardPointEvaluation 1)).map C1.toLinearMap)
      at hmap
    have hsource' :
        (LinearMap.ker (standardPointEvaluation 1)).map C1.toLinearMap = N := by
      simpa only [C1] using hsource
    rw [hQmap, hsource'] at hmap
    exact hmap
  rw [← hproductMap, LinearEquiv.finrank_map_eq]
  exact hstd

/-! ## The real maximal fiber -/

/-- Coordinatewise degree-one restriction modulo the underlying real
maximal-ideal subspace. -/
def flatLinearMaximalRealQuotientVectorMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    (Fin 5 → Form 1) →ₗ[ℝ]
      (Fin 5 → (FlatOperatorAlgebra hflat ⧸
        maximalIdealRealSubmodule m)) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact ((Submodule.mkQ (maximalIdealRealSubmodule m)).comp
    (flatRhoOne hflat)).compLeft (Fin 5)

theorem flatLinearMaximalRealQuotientVectorMap_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Function.Surjective (flatLinearMaximalRealQuotientVectorMap m) := by
  intro d
  choose r hr using fun i : Fin 5 ↦
    Submodule.mkQ_surjective (maximalIdealRealSubmodule m) (d i)
  choose f hf using fun i : Fin 5 ↦
    (flatRhoOneEquivOfHilbertThreeThree hflat h1 h2).surjective (r i)
  refine ⟨f, ?_⟩
  funext i
  have hfi : flatRhoOne hflat (f i) = r i := by
    exact hf i
  change Submodule.mkQ (maximalIdealRealSubmodule m)
    (flatRhoOne hflat (f i)) = d i
  rw [hfi, hr i]

theorem ker_flatLinearMaximalRealQuotientVectorMap_eq_pi
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    LinearMap.ker (flatLinearMaximalRealQuotientVectorMap m) =
      Submodule.pi Set.univ (fun _ : Fin 5 ↦
        essentialFlat33MaximalLinearSubspace hflat m) := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro hf i _hi
    have hi := congrFun hf i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoOne hflat (f i)) = 0 at hi
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
    exact hi
  · intro hf
    funext i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoOne hflat (f i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hf i (Set.mem_univ i)

theorem map_ker_flatLinearMaximalRealQuotientVectorMap_eq_product
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (q : Fin 5 → Form 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    (LinearMap.ker (flatLinearMaximalRealQuotientVectorMap m)).map
        (indexedFormMulMap (b := 1) q) =
      submoduleProduct (Submodule.span ℝ (Set.range q))
        (essentialFlat33MaximalLinearSubspace hflat m) := by
  rw [ker_flatLinearMaximalRealQuotientVectorMap_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct q
    (essentialFlat33MaximalLinearSubspace hflat m)

/-- A visible exact linear-coefficient syzygy pads by the flat unit to a
visible exact quadratic-coefficient syzygy. -/
theorem exists_visible_quadraticSyzygy_of_visible_linearSyzygy
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (q : Fin 5 → Form 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hlin : ∃ c : Fin 5 → Form 1,
      indexedFormMulMap q c = 0 ∧
        flatLinearMaximalRealQuotientVectorMap m c ≠ 0) :
    ∃ d : Fin 5 → Form 2,
      indexedFormMulMap q d = 0 ∧
        flatQuadraticMaximalRealQuotientVectorMap m d ≠ 0 := by
  obtain ⟨c, hc, hcVisible⟩ := hlin
  let d : Fin 5 → Form 2 := fun i ↦ formMul (c i) ell
  refine ⟨d, ?_, ?_⟩
  · change ∑ i : Fin 5, formMul (q i) (formMul (c i) ell) = 0
    calc
      (∑ i : Fin 5, formMul (q i) (formMul (c i) ell)) =
          ∑ i : Fin 5, formMul (formMul (q i) (c i)) ell := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply Subtype.ext
        exact (formMul_assoc _ _ _).symm
      _ = formMul (indexedFormMulMap q c) ell := by
        change (∑ i : Fin 5,
            (formMulRight (a := 4) ell) (formMul (q i) (c i))) =
          (formMulRight (a := 4) ell)
            (∑ i : Fin 5, formMul (q i) (c i))
        rw [map_sum]
      _ = 0 := by rw [hc]; simp
  · intro hdzero
    apply hcVisible
    funext i
    have hi := congrFun hdzero i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat (d i)) = 0 at hi
    change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoOne hflat (c i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi ⊢
    change flatRhoTwo hflat (formMul (c i) ell) ∈ m.asIdeal at hi
    rw [flatRhoTwo_formMul, flatRhoOne_ell] at hi
    simpa using hi

/-- Multiplying the full linear factor shadow by the real maximal linear
plane lands in the quadratic maximal-coefficient product. -/
theorem essentialFlat33_linearShadow_mul_maximalPlane_le_quadraticProduct
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (U : Submodule ℝ (Form 3))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form 1)))
        (essentialFlat33MaximalLinearSubspace hflat m) ≤
      submoduleProduct U (flatQuadraticMaximalIdealSubmodule m) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.span_induction
    (p := fun f _hf ↦ formMul f (x.2 : Form 1) ∈
      submoduleProduct U (flatQuadraticMaximalIdealSubmodule m))
    ?_ ?_ ?_ ?_ x.1.2
  · rintro _ ⟨y, rfl⟩
    have hcoeff : formMul (y.2 : Form 1) (x.2 : Form 1) ∈
        flatQuadraticMaximalIdealSubmodule m := by
      change flatRhoTwo hflat (formMul (y.2 : Form 1) (x.2 : Form 1)) ∈
        m.asIdeal
      rw [flatRhoTwo_formMul]
      exact m.asIdeal.mul_mem_left _ x.2.2
    have hmem := formMul_mem_submoduleProduct y.1.2 hcoeff
    convert hmem using 1
    apply Subtype.ext
    simp [formMul, mul_assoc]
  · simp
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_left]
    exact Submodule.add_mem _ hfmem hgmem
  · intro r f _hf hfmem
    rw [formMul_smul_left]
    exact Submodule.smul_mem _ r hfmem

/-- At a real essential residue, each coordinate of the degree-one
coefficient evaluation contributes one real dimension. -/
theorem finrank_range_flatLinearMaximalRealQuotientVectorMap_eq_five_of_real
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
      (LinearMap.range (flatLinearMaximalRealQuotientVectorMap m)) = 5 := by
  letI moduleFlat : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI finiteFlat : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let qReal := Submodule.mkQ (maximalIdealRealSubmodule m)
  letI : Module.Finite ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) :=
    Module.Finite.of_surjective
      (hM := finiteFlat) qReal
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  have hquotOne : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 1 := by
    simpa only [maximalIdealRealSubmodule] using hresidue
  have hrange : LinearMap.range
      (flatLinearMaximalRealQuotientVectorMap m) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (flatLinearMaximalRealQuotientVectorMap_surjective h1 h2 m)
  rw [hrange, finrank_top, Module.finrank_pi_fintype, hquotOne]
  norm_num

/-- At a real essential maximal component there is an exact quadratic
coefficient syzygy whose residue is nonzero. -/
theorem essentialFlat33_exists_visible_quadraticSyzygy_of_real
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    ∃ f : Fin 5 → Form 2,
      f ∈ LinearMap.ker
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0 := by
  let q := admissiblePointCubics u hu
  let U := Submodule.span ℝ (Set.range q)
  let N := essentialFlat33MaximalLinearSubspace hflat m
  let T₁ := indexedFormMulMap (b := 1) q
  let E₁ := flatLinearMaximalRealQuotientVectorMap m
  let T₂ := indexedFormMulMap (b := 2) q
  let E₂ := flatQuadraticMaximalRealQuotientVectorMap m
  by_contra hno
  have hno₂ : ¬ ∃ f : Fin 5 → Form 2,
      indexedFormMulMap q f = 0 ∧ E₂ f ≠ 0 := by
    rintro ⟨f, hf, hfE⟩
    apply hno
    refine ⟨f, LinearMap.mem_ker.mpr hf, ?_⟩
    intro hresidue
    apply hfE
    funext i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoTwo hflat (f i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hi := congrFun hresidue i
    letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
      instCommRingFlatOperatorAlgebra hflat
    letI twoSided : m.asIdeal.IsTwoSided :=
      Ideal.instIsTwoSided m.asIdeal
    exact (@Ideal.Quotient.eq_zero_iff_mem
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
      (flatRhoTwo hflat (f i)) twoSided).mp hi
  have hno₁ : ¬ ∃ c : Fin 5 → Form 1, T₁ c = 0 ∧ E₁ c ≠ 0 := by
    intro hlin
    exact hno₂
      (exists_visible_quadraticSyzygy_of_visible_linearSyzygy
        hflat q m hlin)
  let O₁ := rangeKernelEvaluationObstruction T₁ E₁
  have hE₁ : Module.finrank ℝ (LinearMap.range E₁) = 5 := by
    simpa [E₁] using
      finrank_range_flatLinearMaximalRealQuotientVectorMap_eq_five_of_real
        hflat h1 h2 m hreal
  have hO₁le : Module.finrank ℝ (LinearMap.range O₁) ≤ 5 := by
    have hle := LinearMap.finrank_range_le O₁
    simpa [O₁, hE₁] using hle
  have hO₁ : Module.finrank ℝ (LinearMap.range O₁) = 5 := by
    apply Nat.le_antisymm hO₁le
    by_contra hnot
    have hlt : Module.finrank ℝ (LinearMap.range O₁) <
        Module.finrank ℝ (LinearMap.range E₁) := by omega
    obtain ⟨c, hc, hcE⟩ :=
      exists_ker_with_nonzero_evaluation_of_obstruction_range_finrank_lt
        T₁ E₁ (by simpa [O₁] using hlt)
    exact hno₁ ⟨c, hc, hcE⟩
  have hdim₁ :=
    finrank_obstruction_add_finrank_map_ker_eq_finrank_range T₁ E₁
  have hker₁ : (LinearMap.ker E₁).map T₁ =
      submoduleProduct U N := by
    simpa [T₁, E₁, q, U, N] using
      map_ker_flatLinearMaximalRealQuotientVectorMap_eq_product q m
  have hrange₁ : LinearMap.range T₁ =
      submoduleProduct U (⊤ : Submodule ℝ (Form 1)) := by
    simpa [T₁, q, U] using
      (range_indexedFormMulMap_degree_eq_product (d := 1) q)
  rw [hO₁, hker₁, hrange₁] at hdim₁
  have hU : Module.finrank ℝ U = 5 := by
    dsimp only [U, q]
    rw [finrank_span_eq_card (admissiblePointCubics_linearIndependent hu hli)]
    norm_num
  have hN : Module.finrank ℝ N = 2 := by
    simpa [N] using
      finrank_essentialFlat33MaximalLinearSubspace_eq_two
        hflat h1 h2 m hreal
  have hP₁ : 7 ≤ Module.finrank ℝ (submoduleProduct U N) :=
    finrank_pointPlaneVisibleProduct_degree_three_ge_seven U N hU.ge hN
  have hA₁ : 12 ≤ Module.finrank ℝ
      (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) := by omega
  have hvisible : 15 ≤ Module.finrank ℝ
      (submoduleProduct
        (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) N) :=
    finrank_pointPlaneVisibleProduct_degree_four_ge_fifteen
      (submoduleProduct U (⊤ : Submodule ℝ (Form 1))) N hA₁ hN
  have hinclusion :=
    essentialFlat33_linearShadow_mul_maximalPlane_le_quadraticProduct
      hflat U m
  have hker₂ : (LinearMap.ker E₂).map T₂ =
      submoduleProduct U (flatQuadraticMaximalIdealSubmodule m) := by
    simpa [T₂, E₂, q, U] using
      map_ker_flatQuadraticMaximalRealQuotientVectorMap_eq_product u hu m
  have hTE₂ : 15 ≤ Module.finrank ℝ ((LinearMap.ker E₂).map T₂) := by
    rw [hker₂]
    exact hvisible.trans (Submodule.finrank_mono hinclusion)
  have hT₂ : Module.finrank ℝ (LinearMap.range T₂) ≤ 18 := by
    simpa [T₂, q] using
      finrank_range_essentialFlat33_quadraticProduct_le_eighteen
        hu hfocp h1
  have hE₂ : Module.finrank ℝ (LinearMap.range E₂) = 5 := by
    letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    have hsurj : LinearMap.range E₂ = ⊤ :=
      LinearMap.range_eq_top.mpr (by
        simpa [E₂] using flatQuadraticMaximalRealQuotientVectorMap_surjective m)
    letI : Module.Finite ℝ
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) :=
      Module.Finite.of_surjective
        (hM := instModuleFiniteFlatOperatorAlgebra hflat)
        (Submodule.mkQ (maximalIdealRealSubmodule m))
        (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
    have hquot : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 1 := by
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        flatOperatorMaximalResidueAlgebra m
      simpa only [maximalIdealRealSubmodule] using
        (show Module.finrank ℝ
          (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 by
            simpa [IsNonrealFlatOperatorMaximalResidue] using hreal)
    rw [hsurj, finrank_top, Module.finrank_pi_fintype, hquot]
    norm_num
  have hstrict : Module.finrank ℝ (LinearMap.range T₂) <
      Module.finrank ℝ ((LinearMap.ker E₂).map T₂) +
        Module.finrank ℝ (LinearMap.range E₂) := by omega
  obtain ⟨f, hf, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_range_loss_lt T₂ E₂ hstrict
  exact hno₂ ⟨f, hf, hfE⟩

/-- The real visible quadratic syzygy is a universal honest class and hence
gives a nonzero universal residue. -/
theorem essentialFlat33_exists_nonzeroUniversalResidue_of_real
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧ d ≠ 0 := by
  obtain ⟨f, hfKernel, hfResidue⟩ :=
    essentialFlat33_exists_visible_quadraticSyzygy_of_real
      hu hfocp hli ell hflat h1 h2 m hreal
  let c := flatRhoTwoVector hflat f
  have hcClass : c ∈ flatQuadraticSyzygyClassSpace hflat u hu := by
    exact ⟨f, hfKernel, rfl⟩
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, hfResidue⟩
  apply Submodule.subset_span
  exact ⟨⟨c, hcUniversal⟩, rfl⟩

/-- Independent gcd-free essential flat `(3,3)` data have a nonzero honest
universal cubic-syzygy residue at every maximal component. -/
theorem essentialFlat33_nonzeroUniversalResidues_of_independent_gcdFree
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  by_cases hnonreal : IsNonrealFlatOperatorMaximalResidue m
  · exact essentialFlat33_exists_nonzeroUniversalResidue_of_nonreal
      hu hfocp hli hgcdFree ell hflat h1 h2 m hnonreal
  · exact essentialFlat33_exists_nonzeroUniversalResidue_of_real
      hu hfocp hli ell hflat h1 h2 m hnonreal

/-- The unconditional rank-level nonzero-universal-residue theorem for the
genuine independent gcd-free essential branch. -/
theorem gcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues :
    HasGcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues := by
  intro B p u hu hfocp hli hgcdFree _hrank h1 ell hflat h2 _h3
  exact essentialFlat33_nonzeroUniversalResidues_of_independent_gcdFree
    hu hfocp hli hgcdFree ell hflat h1 h2

/-- Consequently the corrected blueprint-facing suitable-selected
regularity boundary is unconditional in the essential branch. -/
theorem gcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity :
    HasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity :=
  hasGcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity_of_nonzeroUniversalResidues
    gcdFreeRankThreeEssentialNonzeroUniversalCubicSyzygyResidues

/-- Assembly-facing visible-good endpoint, now discharged from the genuine
rank-three hypotheses without an auxiliary regularity axiom. -/
theorem gcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation :
    HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation :=
  hasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation_of_suitableSelectedGlobalRegularity
    gcdFreeRankThreeEssentialSuitableSelectedGlobalRegularity

end TernarySextic
