import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionImage
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowReduction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # A strong relative degree-six saturation condition

For the five-plane `L` of factor cubics and the cubic ideal piece `K` of the
length-three Hilbert--Burch scheme, one tempting finite strengthening of the
base-locus regularity argument is

`(L * S₃) ∩ (K * K) = L * K`.

This condition is sufficient but not necessary, and it is false in general
even for gcd-free monomial five-planes in the reduced coordinate-three-point
chart.  The correct regularity theorem must retain the augmented-row image
constraint instead of enlarging it to the whole ambient intersection.  The
lemmas below remain useful because they prove that the actual augmented
product image lands in that intersection. -/

/-- A strong finite degree-six relative saturation statement.  It is a
sufficient hypothesis only and is false for some gcd-free monomial
five-planes. -/
def HasStrongEssentialFlat33RelativeDegreeSixSaturation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) : Prop :=
  let L := Submodule.span ℝ (Set.range (admissiblePointCubics u hu))
  let K := LinearMap.ker (flatRhoThree hflat)
  submoduleProduct L (⊤ : Submodule ℝ (Form 3)) ⊓
      submoduleProduct K K =
    submoduleProduct L K

/-- The existing five-dimensional Gotzmann theorem already supplies the
finite length bound: gcd-freeness forces the quartic shadow quotient to have
dimension at most five.  The remaining relative saturation theorem is the
subsequent persistence/Tor step, not this numerical bound. -/
theorem finrank_rankFiveFactor_quarticShadowQuotient_le_five_of_gcdFree
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    Module.finrank ℝ
      (Form 4 ⧸
        submoduleProduct (rankFiveFactorCubicSpan u hu)
          (⊤ : Submodule ℝ (Form 1))) ≤ 5 := by
  let P := submoduleProduct (rankFiveFactorCubicSpan u hu)
    (⊤ : Submodule ℝ (Form 1))
  change Module.finrank ℝ (Form (3 + 1) ⧸ P) ≤ 5
  have hP : 10 ≤ Module.finrank ℝ P :=
    ten_le_finrank_rankFiveFactorCubicLinearShadow hu hli hgcdFree
  have hdim := P.finrank_quotient_add_finrank
  rw [finrank_form_four] at hdim
  omega

/-- A product of two quadratic Hilbert--Burch generators with an arbitrary
quadratic coefficient lies in the square of the cubic ideal piece. -/
theorem quadraticHB_product_mem_cubicApolarKernelSquare
    {lambda : ApolarFunctional}
    (q : Fin 3 → Form 2)
    (hq : ∀ i : Fin 3, q i ∈ leftApolarKernel lambda 2 4)
    (j k : Fin 3) (d : Form 2) :
    (formMul (q j) (formMul (q k) d : Form 4) : Form 6) ∈
      submoduleProduct (leftApolarKernel lambda 3 3)
        (leftApolarKernel lambda 3 3) := by
  have hd : d ∈ submoduleProduct (⊤ : Submodule ℝ (Form 1))
      (⊤ : Submodule ℝ (Form 1)) := by
    rw [submoduleProduct_top_linears_eq_top]
    simp
  refine Submodule.span_induction
    (p := fun d _ ↦
      (formMul (q j) (formMul (q k) d : Form 4) : Form 6) ∈
      submoduleProduct (leftApolarKernel lambda 3 3)
        (leftApolarKernel lambda 3 3)) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨xy, rfl⟩
    have hj : formMul (q j) (xy.1 : Form 1) ∈
        leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel (q j) (xy.1 : Form 1) (hq j)
    have hk : formMul (q k) (xy.2 : Form 1) ∈
        leftApolarKernel lambda 3 3 :=
      formMul_mem_leftApolarKernel (q k) (xy.2 : Form 1) (hq k)
    have hprod := formMul_mem_submoduleProduct hj hk
    convert hprod using 1
    apply Subtype.ext
    simp [formMul]
    ring
  · simp
  · intro x y _ _ hx hy
    rw [formMul_add_right, formMul_add_right]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [formMul_smul_right, formMul_smul_right]
    exact Submodule.smul_mem _ c hx

/-- The relative saturation identity is automatically oriented in the easy
direction: coefficients vanishing on the length-three scheme give both a
factor product and a product in the square of its cubic ideal piece. -/
theorem factorKernelProduct_le_fullProduct_inf_kernelSquare
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : Fin 5 → Form 3)
    (huK : ∀ i : Fin 5, u i ∈ LinearMap.ker (flatRhoThree hflat)) :
    submoduleProduct (Submodule.span ℝ (Set.range u))
        (LinearMap.ker (flatRhoThree hflat)) ≤
      submoduleProduct (Submodule.span ℝ (Set.range u))
          (⊤ : Submodule ℝ (Form 3)) ⊓
        submoduleProduct (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) := by
  apply le_inf
  · exact submoduleProduct_mono le_rfl le_top
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hxLeft : (x.1 : Form 3) ∈ LinearMap.ker (flatRhoThree hflat) := by
      refine Submodule.span_induction (p := fun f _ ↦
        f ∈ LinearMap.ker (flatRhoThree hflat)) ?_ ?_ ?_ ?_ x.1.2
      · rintro _ ⟨i, rfl⟩
        exact huK i
      · exact Submodule.zero_mem _
      · exact fun _ _ _ _ ↦ Submodule.add_mem _
      · exact fun _ _ _ ↦ Submodule.smul_mem _ _
    exact formMul_mem_submoduleProduct hxLeft x.2.2

/-- An augmented relation on the flat length-three scheme has degree-six
factor product in the square of the cubic apolar ideal piece.  This is the
finite replacement for the sheaf-theoretic observation that a restricted
relation vanishes to second order along `Z`. -/
theorem exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (k : Fin 7 → FlatOperatorAlgebra hflat)
    (hk : k ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)) :
    ∃ c : Fin 5 → Form 3,
      flatRhoThreeVector hflat c = essentialFlat33AugmentedFactorPart k ∧
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) := by
  let lambda := residualFunctional B p u
  let q : Fin 3 → Form 2 := degreeTwoApolarQuadrics33 lambda h2
  choose C hC using fun i : Fin 7 ↦ flatRhoThree_surjective hflat (k i)
  let c : Fin 5 → Form 3 := fun i ↦ C (factorColumnEmbedding i)
  refine ⟨c, ?_, ?_⟩
  · funext i
    exact hC (factorColumnEmbedding i)
  let e : Fin 3 → Form 4 := fun j ↦
    ∑ i : Fin 7, formMul (C i)
      (essentialFlat33AugmentedColumns a s i j)
  have heK : ∀ j : Fin 3, e j ∈ leftApolarKernel lambda 4 2 := by
    intro j
    apply sum_formMul_mem_leftApolarKernel_four_of_flat_relation_fin
      hflat C (fun i ↦ essentialFlat33AugmentedColumns a s i j)
    have hkj := congrFun (LinearMap.mem_ker.mp hk) j
    simpa [essentialFlat33AugmentedFlatRelationMap_apply, hC] using hkj
  have heRange : ∀ j : Fin 3,
      e j ∈ LinearMap.range (indexedFormMulMap (b := 2) q) := by
    intro j
    rw [range_quadricQuadraticProductMap_eq_apolarKernel_four_33
      lambda h1 h2 s hs]
    exact heK j
  choose d hd using heRange
  have hsrel : ∀ r : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s r j) = 0 := by
    intro r
    exact relation_of_hasHilbertBurchMinors33 lambda h2 s hs r
  have hfactor : indexedFormMulMap (admissiblePointCubics u hu) c =
      ∑ j : Fin 3, formMul (q j) (e j) := by
    apply Subtype.ext
    have hs0 := congrArg Subtype.val (hsrel 0)
    have hs1 := congrArg Subtype.val (hsrel 1)
    simp only [indexedFormMulMap_apply, Submodule.coe_sum, formMul_val,
      ha] at hs0 hs1 ⊢
    simp [c, e, q, factorColumnEmbedding, essentialFlat33AugmentedColumns,
      Fin.sum_univ_succ, formMul] at hs0 hs1 ⊢
    linear_combination (C 5).1 * hs0 + (C 6).1 * hs1
  rw [hfactor]
  apply Submodule.sum_mem
  intro j _hj
  rw [← hd j, indexedFormMulMap_apply]
  have hdistrib : formMul (q j)
      (∑ k' : Fin 3, formMul (q k') (d j k')) =
      ∑ k' : Fin 3, formMul (q j) (formMul (q k') (d j k')) := by
    apply Subtype.ext
    simp [formMul, Fin.sum_univ_three]
    ring
  rw [hdistrib]
  apply Submodule.sum_mem
  intro k' _hk'
  simpa only [ker_flatRhoThree hflat] using
    (quadraticHB_product_mem_cubicApolarKernelSquare q
      (fun i ↦ degreeTwoApolarQuadrics33_mem lambda h2 i) j k' (d j k'))

/-- The relative degree-six saturation identity supplies the missing reverse
inclusion and hence the full cubic restriction-surjectivity theorem. -/
theorem essentialFlat33CubicRestrictionSurjectivity_of_strongRelativeDegreeSixSaturation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (hsaturation : HasStrongEssentialFlat33RelativeDegreeSixSaturation
      (B := B) (p := p) hu ell hflat) :
    HasEssentialFlat33CubicRestrictionSurjectivity hu ell hflat a s := by
  let L := Submodule.span ℝ (Set.range (admissiblePointCubics u hu))
  let K := LinearMap.ker (flatRhoThree hflat)
  intro k hk
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs k hk
  let T := indexedFormMulMap (b := 3) (admissiblePointCubics u hu)
  have hcFull : T c ∈
      submoduleProduct L (⊤ : Submodule ℝ (Form 3)) := by
    apply range_indexedFormMulMap_le_submoduleProduct
    exact ⟨c, rfl⟩
  have hcInf : T c ∈
      submoduleProduct L (⊤ : Submodule ℝ (Form 3)) ⊓
        submoduleProduct K K := ⟨hcFull, hcSquare⟩
  have hcKernelProduct : T c ∈ submoduleProduct L K := by
    rw [← hsaturation]
    exact hcInf
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct
    (admissiblePointCubics u hu) K] at hcKernelProduct
  obtain ⟨d, hdK, hdProduct⟩ := hcKernelProduct
  refine ⟨c - d, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    change T (c - d) = 0
    rw [map_sub, hdProduct, sub_self]
  · rw [map_sub, hcRho]
    have hdRho : flatRhoThreeVector hflat d = 0 := by
      funext i
      exact LinearMap.mem_ker.mp (hdK i (Set.mem_univ i))
    rw [hdRho, sub_zero]

end TernarySextic
