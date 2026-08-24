import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoMinorLifting
import TernarySextic.TernarySexticProof.EssentialFlat33SocleComponentCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # The augmented-rank-two socle class

At augmented residue rank two, the polynomial two-row minor relation need
not be an exact augmented relation.  Its restriction to the flat algebra is,
however, a local relation: the remaining row error belongs to the selected
maximal ideal.  Its factor part is visible because a factor column can be
chosen away from the two pivot columns.

This removes the global quadratic row-correction hypothesis from the local
rank-two construction.  For a real socle line, closing the branch now asks
only that the socle multiple of this one explicit local class be represented
by an honest cubic factor syzygy. -/

/-- Flat restriction of all seven coefficients in the canonical two-row
minor relation. -/
def essentialFlat33AugmentedTwoRowMinorFlatVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) :
    Fin 7 → FlatOperatorAlgebra hflat :=
  fun i ↦ flatRhoTwo hflat
    (essentialFlat33AugmentedTwoRowMinorRelation a s x y z r q i)

/-- Its first five coordinates are the flat restriction of the factor part
of the polynomial minor relation. -/
theorem essentialFlat33AugmentedFactorPart_twoRowMinorFlatVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q : Fin 3) :
    essentialFlat33AugmentedFactorPart
        (essentialFlat33AugmentedTwoRowMinorFlatVector
          hflat a s x y z r q) =
      flatRhoTwoVector hflat
        (essentialFlat33AugmentedTwoRowMinorFactorPart
          a s x y z r q) := by
  funext i
  rfl

/-- The flat augmented row value of the minor vector is the flat restriction
of its polynomial row error. -/
theorem essentialFlat33AugmentedFlatRelationMap_twoRowMinorFlatVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (x y z : Fin 7) (r q j : Fin 3) :
    essentialFlat33AugmentedFlatRelationMap hflat a s
        (essentialFlat33AugmentedTwoRowMinorFlatVector
          hflat a s x y z r q) j =
      flatRhoThree hflat
        (essentialFlat33AugmentedQuadraticRowError a s
          (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y z r q)
          (essentialFlat33AugmentedTwoRowMinorHilbertBurchPart
            a s x y z r q) j) := by
  rw [essentialFlat33AugmentedQuadraticRowError_twoRowMinor_eq]
  simp only [essentialFlat33AugmentedFlatRelationMap_apply,
    essentialFlat33AugmentedTwoRowMinorFlatVector, map_sum,
    flatRhoThree_formMul]

/-- Rank two makes the canonical minor vector a local augmented relation at
the selected maximal component. -/
theorem essentialFlat33_twoRowMinorFlatVector_mem_localRelationSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x y z : Fin 7) (r q : Fin 3)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hpivot : finColumnTwoRowMinor
      (essentialFlat33MaximalResidueAugmentedColumns a s m)
      x y r q ≠ 0) :
    essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y z r q ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m := by
  apply (mem_essentialFlat33LocalAugmentedRelationSpace_iff
    hflat a s m _).mpr
  intro j
  rw [essentialFlat33AugmentedFlatRelationMap_twoRowMinorFlatVector]
  exact essentialFlat33AugmentedQuadraticRowError_twoRowMinor_mem_maximalIdeal
    a s m x y z r q hrank hpivot j

/-- Choosing the third column among the five factor columns away from the
pivot makes the local minor relation factor-visible. -/
theorem essentialFlat33_twoRowMinorFlatVector_factor_visible
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
    (htx : factorColumnEmbedding t ≠ x)
    (hty : factorColumnEmbedding t ≠ y)
    (hpivot : finColumnTwoRowMinor
      (essentialFlat33MaximalResidueAugmentedColumns a s m)
      x y r q ≠ 0) :
    maximalResidueVector m
        (essentialFlat33AugmentedFactorPart
          (essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
            (factorColumnEmbedding t) r q)) ≠ 0 := by
  intro hzero
  have ht := congrFun hzero t
  rw [essentialFlat33AugmentedFactorPart_twoRowMinorFlatVector] at ht
  change flatMaximalResidueQuotientMk hflat m
      (flatRhoTwo hflat
        (essentialFlat33AugmentedTwoRowMinorFactorPart a s x y
          (factorColumnEmbedding t) r q t)) = 0 at ht
  rw [essentialFlat33AugmentedTwoRowMinorFactorPart_apply_tail
    a s x y t r q htx hty] at ht
  apply hpivot
  simpa [essentialFlat33AugmentedTwoRowMinor, finColumnTwoRowMinor,
    essentialFlat33MaximalResidueAugmentedColumns,
    maximalResidueFlatRhoOne] using ht

/-- Pointwise rank-two output before the global regularity step: there is a
visible local relation given by one explicit two-row minor vector. -/
theorem exists_visible_twoRowMinor_localRelation_of_augmentedResidueRankTwo
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change Module.finrank _
      (LinearMap.range (finThreeRowRelationMap
        (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 2 at hrank
  obtain ⟨x, y, r, q, hpivot⟩ :=
    exists_finColumnTwoRow_pivot_of_relationMap_finrank_two
      (essentialFlat33MaximalResidueAugmentedColumns a s m) hrank
  obtain ⟨t, htx, hty⟩ := exists_factorColumnEmbedding_ne_two x y
  let v := essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
    (factorColumnEmbedding t) r q
  have hvLocal : v ∈ essentialFlat33LocalAugmentedRelationSpace
      hflat a s m :=
    essentialFlat33_twoRowMinorFlatVector_mem_localRelationSpace
      a s m x y (factorColumnEmbedding t) r q hrank hpivot
  refine ⟨⟨v, hvLocal⟩, ?_⟩
  intro hinvisible
  have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
    hflat a s m v).mp hinvisible
  exact essentialFlat33_twoRowMinorFlatVector_factor_visible
    a s m x y t r q htx hty hpivot hzero.2

/-- The precise one-vector regularity assertion in the rank-two minor
chart: one pivot-minor local relation remains an honest cubic factor class
after multiplication by the prescribed socle element. -/
def HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3),
    factorColumnEmbedding t ≠ x ∧
    factorColumnEmbedding t ≠ y ∧
    finColumnTwoRowMinor
        (essentialFlat33MaximalResidueAugmentedColumns a s m)
        x y r q ≠ 0 ∧
    essentialFlat33AugmentedFactorPart
        (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
          (factorColumnEmbedding t) r q) ∈
      flatCubicSyzygyClassSpace hflat u hu

/-- The one explicit socle-minor class closes the real-residue rank-two
branch. -/
theorem essentialFlat33_rankTwo_realSocle_good_of_socleMinorClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hlift : HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
      hu ell hflat a s m sigma) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨x, y, t, r, q, htx, hty, hpivot, hclass⟩ := hlift
  let v := essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
    (factorColumnEmbedding t) r q
  have hvLocal : v ∈ essentialFlat33LocalAugmentedRelationSpace
      hflat a s m :=
    essentialFlat33_twoRowMinorFlatVector_mem_localRelationSpace
      a s m x y (factorColumnEmbedding t) r q hrank hpivot
  let z : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨v, hvLocal⟩
  have hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
    intro hinvisible
    have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m v).mp hinvisible
    exact essentialFlat33_twoRowMinorFlatVector_factor_visible
      a s m x y t r q htx hty hpivot hzero.2
  exact essentialFlat33_realSocle_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigmaSocle hreal z hzVisible
      (by simpa [z, v] using hclass)

/-- In particular the same one-vector condition closes every square-zero
rank-two component; such a nonzero socle element cannot lie over a nonreal
residue. -/
theorem essentialFlat33_rankTwo_squareZero_good_of_socleMinorClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hlift : HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
      hu ell hflat a s m sigma) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  exact essentialFlat33_rankTwo_realSocle_good_of_socleMinorClass
    hu ell hflat h2 a s m sigma hsigmaSocle
      (not_nonrealResidue_of_nonzero_squareZero_socle
        h2 m sigma hsigma hsigmaSocle hsigmaSq)
      hrank hlift

/-- For a real socle line, honesty of the socle multiple of the explicit
rank-two minor class is sufficient for the full good-local-relation
conclusion. -/
theorem essentialFlat33_rankTwo_realSocle_good_of_minorClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hhonest : ∀ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m →
      essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        flatCubicSyzygyClassSpace hflat u hu) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨z, hzVisible⟩ :=
    exists_visible_twoRowMinor_localRelation_of_augmentedResidueRankTwo
      a s m hrank
  exact essentialFlat33_realSocle_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigmaSocle hreal z hzVisible
      (hhonest z hzVisible)

end TernarySextic
