import TernarySextic.TernarySexticProof.EssentialFlat33LocalConormalRelations
import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticSyzygyDimension

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! # Product-space form of the essential quadratic range loss

The quadratic range-loss obstruction can be written without a quotient-valued
map.  At a maximal ideal `m`, let `J_m` be the quadrics whose flat class lies
in `m`.  Then the invisible part of the degree-five factor-product map is
exactly `span(u) * J_m`.  Consequently the remaining essential statement is
the concrete product codimension bound

`dim(span(u) * Form₂) ≤ dim(span(u) * J_m) + 4`.

This is the fixed-degree statement to which the augmented Hilbert--Burch and
local conormal constructions must ultimately contribute. -/

/-- Quadrics whose flat class belongs to a chosen maximal ideal. -/
def flatQuadraticMaximalIdealSubmodule
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (Form 2) :=
  (maximalIdealRealSubmodule m).comap (flatRhoTwo hflat)

theorem mem_flatQuadraticMaximalIdealSubmodule_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) (q : Form 2) :
    q ∈ flatQuadraticMaximalIdealSubmodule m ↔
      flatRhoTwo hflat q ∈ m.asIdeal :=
  Iff.rfl

/-- The kernel of coordinatewise real-quotient evaluation is the product of
the five scalar maximal-ideal preimages. -/
theorem ker_flatQuadraticMaximalRealQuotientVectorMap_eq_pi
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    LinearMap.ker (flatQuadraticMaximalRealQuotientVectorMap m) =
      Submodule.pi Set.univ
        (fun _ : Fin 5 ↦ flatQuadraticMaximalIdealSubmodule m) := by
  ext f
  rw [mem_ker_flatQuadraticMaximalRealQuotientVectorMap_iff]
  constructor
  · intro hf i _hi
    exact hf i
  · intro hf i
    exact hf i (Set.mem_univ i)

/-- Exact product-space identification of the invisible coefficient image. -/
theorem map_ker_flatQuadraticMaximalRealQuotientVectorMap_eq_product
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    (LinearMap.ker (flatQuadraticMaximalRealQuotientVectorMap m)).map
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (flatQuadraticMaximalIdealSubmodule m) := by
  rw [ker_flatQuadraticMaximalRealQuotientVectorMap_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct
    (admissiblePointCubics u hu)
    (flatQuadraticMaximalIdealSubmodule m)

/-- The full range of the quadratic coefficient product map is the product
of the factor span with all quadrics. -/
theorem range_indexedFormMulMap_two_eq_full_quadratic_product
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (⊤ : Submodule ℝ (Form 2)) := by
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  simp only [Submodule.pi_top, Submodule.map_top]

/-! ## Fixed-degree augmented Hilbert--Burch bridge -/

/-- A quadratic relation of the augmented `3 × 7` presentation projects to
an exact quadratic-coefficient syzygy of the five factor cubics.  Thus the
remaining issue is precisely lifting a nonzero local conormal relation to
such a fixed-degree augmented relation. -/
theorem mem_quadraticSyzygyKernel_of_augmentedHilbertBurchRelation
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (f : Fin 5 → Form 2) (g : Fin 2 → Form 2)
    (haug : ∀ j : Fin 3,
      (∑ i : Fin 5, formMul (f i) (a i j)) =
        ∑ k : Fin 2, formMul (g k) (s k j)) :
    f ∈ LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  rw [LinearMap.mem_ker, indexedFormMulMap_apply]
  apply Subtype.ext
  simp only [hu, formMul_val, Submodule.coe_sum]
  have haugVal : ∀ j : Fin 3,
      (∑ i : Fin 5, (f i).1 * (a i j).1) =
        ∑ k : Fin 2, (g k).1 * (s k j).1 := by
    intro j
    exact congrArg Subtype.val (haug j)
  have hsVal : ∀ k : Fin 2,
      (∑ j : Fin 3, (q j).1 * (s k j).1) = 0 := by
    intro k
    exact congrArg Subtype.val (hs k)
  calc
    (∑ i : Fin 5, (∑ j : Fin 3, (q j).1 * (a i j).1) *
        (f i).1) =
        ∑ j : Fin 3, (q j).1 *
          (∑ i : Fin 5, (f i).1 * (a i j).1) := by
      simp [Fin.sum_univ_succ]
      ring
    _ = ∑ j : Fin 3, (q j).1 *
        (∑ k : Fin 2, (g k).1 * (s k j).1) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [haugVal j]
    _ = ∑ k : Fin 2, (g k).1 *
        (∑ j : Fin 3, (q j).1 * (s k j).1) := by
      simp [Fin.sum_univ_succ]
      ring
    _ = 0 := by
      simp [hsVal]

/-- Fixed-degree correction statement suggested by the local conormal
calculation.  Every nonzero residue-field relation of the augmented
presentation is required to lift to quadratic coefficients satisfying the
three augmented row equations exactly. -/
def HasEssentialFlat33QuadraticConormalLifts
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    ∀ (c : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (b : Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      c ≠ 0 →
      (∀ j : Fin 3,
        (∑ i : Fin 5,
          c i * essentialFlat33MaximalResidueFactorColumns a m i j) =
          ∑ k : Fin 2,
            b k * essentialFlat33MaximalResidueHilbertBurchColumns s m k j) →
      ∃ (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
        (∀ i : Fin 5,
          flatMaximalResidueQuotientMk hflat m
              (flatRhoTwo hflat (f i)) = c i) ∧
        (∀ k : Fin 2,
          flatMaximalResidueQuotientMk hflat m
              (flatRhoTwo hflat (g k)) = b k) ∧
        ∀ j : Fin 3,
          (∑ i : Fin 5, formMul (f i) (a i j)) =
            ∑ k : Fin 2, formMul (g k) (s k j)

/-- Weaker fixed-degree local lifting input.  Unlike
`HasEssentialFlat33QuadraticConormalLifts`, this asks only for one suitable
nonzero residue-field relation at each maximal component.  It isolates the
existential part of the remaining degree-two augmented-row obstruction.
Blueprint Lemma 3.2 ultimately lifts cubic coefficient syzygies instead, so
this predicate remains a stronger lower-degree sufficient condition. -/
def HasEssentialFlat33OneQuadraticConormalLift
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    ∃ (c : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (b : Fin 2 → FlatOperatorAlgebra hflat ⧸ m.asIdeal),
      c ≠ 0 ∧
      (∀ j : Fin 3,
        (∑ i : Fin 5,
          c i * essentialFlat33MaximalResidueFactorColumns a m i j) =
          ∑ k : Fin 2,
            b k * essentialFlat33MaximalResidueHilbertBurchColumns s m k j) ∧
      ∃ (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
        (∀ i : Fin 5,
          flatMaximalResidueQuotientMk hflat m
              (flatRhoTwo hflat (f i)) = c i) ∧
        (∀ k : Fin 2,
          flatMaximalResidueQuotientMk hflat m
              (flatRhoTwo hflat (g k)) = b k) ∧
        ∀ j : Fin 3,
          (∑ i : Fin 5, formMul (f i) (a i j)) =
            ∑ k : Fin 2, formMul (g k) (s k j)

/-- Lifting every nonzero conormal relation certainly supplies the single
lift required by the blueprint. -/
theorem oneQuadraticConormalLift_of_quadraticConormalLifts
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hlift : HasEssentialFlat33QuadraticConormalLifts
      (hflat := hflat) a s) :
    HasEssentialFlat33OneQuadraticConormalLift (hflat := hflat) a s := by
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  obtain ⟨c, b, hcne, hrelation⟩ :=
    exists_nonzero_essentialFlat33_maximalResidueConormalRelation a s m
  obtain ⟨f, g, hf, hg, haug⟩ := hlift m c b hcne hrelation
  exact ⟨c, b, hcne, hrelation, f, g, hf, hg, haug⟩

/-- The three row errors of a proposed quadratic augmented relation. -/
def essentialFlat33AugmentedQuadraticRowError
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (f : Fin 5 → Form 2) (g : Fin 2 → Form 2) :
    Fin 3 → Form 3 :=
  fun j ↦
    (∑ i : Fin 5, formMul (f i) (a i j)) -
      ∑ k : Fin 2, formMul (g k) (s k j)

/-- Narrow fixed-degree correction statement left after choosing arbitrary
quadratic lifts of a local conormal relation.  A row error which vanishes at
the maximal residue must be reproducible using coefficient quadrics that
themselves vanish there. -/
def HasEssentialFlat33AugmentedQuadraticRowCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (f : Fin 5 → Form 2) (g : Fin 2 → Form 2),
    (∀ j : Fin 3,
      flatRhoThree hflat
          (essentialFlat33AugmentedQuadraticRowError a s f g j) ∈
        m.asIdeal) →
    ∃ (df : Fin 5 → Form 2) (dg : Fin 2 → Form 2),
      (∀ i : Fin 5, flatRhoTwo hflat (df i) ∈ m.asIdeal) ∧
      (∀ k : Fin 2, flatRhoTwo hflat (dg k) ∈ m.asIdeal) ∧
      essentialFlat33AugmentedQuadraticRowError a s df dg =
        essentialFlat33AugmentedQuadraticRowError a s f g

private theorem augmentedQuadraticRowError_sub
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (f df : Fin 5 → Form 2) (g dg : Fin 2 → Form 2) :
    essentialFlat33AugmentedQuadraticRowError a s
        (f - df) (g - dg) =
      essentialFlat33AugmentedQuadraticRowError a s f g -
        essentialFlat33AugmentedQuadraticRowError a s df dg := by
  funext j
  apply Subtype.ext
  simp [essentialFlat33AugmentedQuadraticRowError,
    Fin.sum_univ_succ, formMul]
  ring

/-- The row-correction statement implies fixed-degree lifting of every
nonzero local conormal relation. -/
theorem quadraticConormalLifts_of_augmentedQuadraticRowCorrection
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hcorrect : HasEssentialFlat33AugmentedQuadraticRowCorrection
      (hflat := hflat) a s) :
    HasEssentialFlat33QuadraticConormalLifts (hflat := hflat) a s := by
  intro m
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided :=
    Ideal.instIsTwoSided m.asIdeal
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let qm := @Ideal.Quotient.mk
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided
  intro c b _hcne hrelation
  choose rc hrc using fun i : Fin 5 ↦
    (@Ideal.Quotient.mk_surjective
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided) (c i)
  choose f hf using fun i : Fin 5 ↦ flatRhoTwo_surjective hflat (rc i)
  choose rb hrb using fun k : Fin 2 ↦
    (@Ideal.Quotient.mk_surjective
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal twoSided) (b k)
  choose g hg using fun k : Fin 2 ↦ flatRhoTwo_surjective hflat (rb k)
  have hfEval : ∀ i : Fin 5,
      qm (flatRhoTwo hflat (f i)) = c i := by
    intro i
    rw [hf i, hrc i]
  have hgEval : ∀ k : Fin 2,
      qm (flatRhoTwo hflat (g k)) = b k := by
    intro k
    rw [hg k, hrb k]
  have herror : ∀ j : Fin 3,
      flatRhoThree hflat
          (essentialFlat33AugmentedQuadraticRowError a s f g j) ∈
        m.asIdeal := by
    intro j
    letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
      instCommRingFlatOperatorAlgebra hflat
    letI twoSided : m.asIdeal.IsTwoSided :=
      Ideal.instIsTwoSided m.asIdeal
    apply (@Ideal.Quotient.eq_zero_iff_mem
      (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
      (flatRhoThree hflat
        (essentialFlat33AugmentedQuadraticRowError a s f g j))
      twoSided).mp
    change qm (flatRhoThree hflat
          (essentialFlat33AugmentedQuadraticRowError a s f g j)) = 0
    simp only [essentialFlat33AugmentedQuadraticRowError,
      map_sub, map_sum, flatRhoThree_formMul,
      map_mul]
    simp_rw [hfEval, hgEval]
    change (∑ i : Fin 5,
        c i * essentialFlat33MaximalResidueFactorColumns a m i j) -
      (∑ k : Fin 2,
        b k * essentialFlat33MaximalResidueHilbertBurchColumns s m k j) = 0
    exact sub_eq_zero.mpr (hrelation j)
  obtain ⟨df, dg, hdf, hdg, hrows⟩ := hcorrect m f g herror
  refine ⟨f - df, g - dg, ?_, ?_, ?_⟩
  · intro i
    change qm (flatRhoTwo hflat (f i - df i)) = c i
    rw [map_sub, map_sub]
    have hdfzero : qm (flatRhoTwo hflat (df i)) = 0 := by
      letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
        instCommRingFlatOperatorAlgebra hflat
      letI twoSided : m.asIdeal.IsTwoSided :=
        Ideal.instIsTwoSided m.asIdeal
      exact (@Ideal.Quotient.eq_zero_iff_mem
        (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
        (flatRhoTwo hflat (df i)) twoSided).mpr (hdf i)
    rw [hdfzero, sub_zero, hfEval i]
  · intro k
    change qm (flatRhoTwo hflat (g k - dg k)) = b k
    rw [map_sub, map_sub]
    have hdgzero : qm (flatRhoTwo hflat (dg k)) = 0 := by
      letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
        instCommRingFlatOperatorAlgebra hflat
      letI twoSided : m.asIdeal.IsTwoSided :=
        Ideal.instIsTwoSided m.asIdeal
      exact (@Ideal.Quotient.eq_zero_iff_mem
        (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
        (flatRhoTwo hflat (dg k)) twoSided).mpr (hdg k)
    rw [hdgzero, sub_zero, hgEval k]
  · intro j
    have hz := congrFun
      (augmentedQuadraticRowError_sub a s f df g dg) j
    rw [hrows, sub_self] at hz
    exact sub_eq_zero.mp hz

/-- One lifted nonzero local conormal relation produces the visible exact
quadratic-coefficient syzygy required at the chosen maximal component. -/
theorem exists_visible_quadraticSyzygy_of_oneConormalLift
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hlift : HasEssentialFlat33OneQuadraticConormalLift
      (hflat := hflat) a s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ f : Fin 5 → Form 2,
      f ∈ LinearMap.ker (indexedFormMulMap (b := 2) u) ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  obtain ⟨c, _b, hcne, _hcb, f, g, hf, _hg, haug⟩ := hlift m
  refine ⟨f,
    mem_quadraticSyzygyKernel_of_augmentedHilbertBurchRelation
      q a s hs u hu f g haug, ?_⟩
  intro hzero
  apply hcne
  funext i
  have hi := congrFun hzero i
  exact (hf i).symm.trans hi

/-- The stronger all-relations lifting predicate implies the same visible
quadratic syzygy through the one-relation interface. -/
theorem exists_visible_quadraticSyzygy_of_conormalLifts
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (q : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul (q j) (s k j) = 0)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5,
      u t = ∑ j : Fin 3, formMul (q j) (a t j))
    (hlift : HasEssentialFlat33QuadraticConormalLifts
      (hflat := hflat) a s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    ∃ f : Fin 5 → Form 2,
      f ∈ LinearMap.ker (indexedFormMulMap (b := 2) u) ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0 :=
  exists_visible_quadraticSyzygy_of_oneConormalLift q a s hs u hu
    (oneQuadraticConormalLift_of_quadraticConormalLifts a s hlift) m

/-- Quotient-free, fixed-degree form of the essential range-loss-four
condition. -/
def HasEssentialFlat33QuadraticProductCodimensionFour
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (⊤ : Submodule ℝ (Form 2))) ≤
      Module.finrank ℝ
          (submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (flatQuadraticMaximalIdealSubmodule m)) + 4

/-- The map-theoretic and product-theoretic range-loss conditions are
definitionally the same after the two exact image identifications. -/
theorem essentialFlat33_quadraticRangeLossFour_iff_productCodimensionFour
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    HasEssentialFlat33QuadraticRangeLossFour hflat u hu ↔
      HasEssentialFlat33QuadraticProductCodimensionFour hflat u hu := by
  constructor
  · intro h m
    have hm := h m
    rw [range_indexedFormMulMap_two_eq_full_quadratic_product,
      map_ker_flatQuadraticMaximalRealQuotientVectorMap_eq_product] at hm
    exact hm
  · intro h m
    rw [range_indexedFormMulMap_two_eq_full_quadratic_product,
      map_ker_flatQuadraticMaximalRealQuotientVectorMap_eq_product]
    exact h m

/-- Product-codimension endpoint for nonzero honest universal residues. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticProductCodimensionFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hproduct : HasEssentialFlat33QuadraticProductCodimensionFour
      hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat :=
  hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticRangeLossFour
    hu ell hflat h1 h2
      ((essentialFlat33_quadraticRangeLossFour_iff_productCodimensionFour
        hflat u hu).2 hproduct)

end TernarySextic
