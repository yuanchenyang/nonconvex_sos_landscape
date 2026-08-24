import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoSocleClass
import TernarySextic.TernarySexticProof.EssentialFlat33RelativeSaturation
import Mathlib.Algebra.TrivSqZeroExt.Ideal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # The exact rank-two socle-minor lifting boundary

The canonical two-row minor is only a local augmented relation.  Multiplying
it by an element of the maximal socle nevertheless kills its complete row
error, so its seven-coordinate product is an exact relation in the flat
algebra.  If the socle element is nonzero, the visible pivot coordinate also
survives this multiplication.

For a genuine primitive Hilbert--Burch presentation, relative saturation
then gives a cubic lift whose degree-six product lies in the square of the
cubic apolar kernel.  Honest fixed-degree realization is equivalent to the
strictly sharper landing in the product of the factor span with that kernel.
Thus the statements below isolate, for the one canonical pivot minor, the
precise gap which is not supplied by rank two, the socle equations, or
Hilbert--Burch exactness. -/

/-- Rank two and a nonzero maximal-socle multiplier produce a canonical
visible pivot minor whose socle multiple is an exact augmented flat relation
and still has nonzero factor part. -/
theorem exists_rankTwo_socleMinor_with_exact_nonzero_factor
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3),
      factorColumnEmbedding t ≠ x ∧
      factorColumnEmbedding t ≠ y ∧
      finColumnTwoRowMinor
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          x y r q ≠ 0 ∧
      sigma • essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
          (factorColumnEmbedding t) r q ∈
        LinearMap.ker
          (essentialFlat33AugmentedFlatRelationMap hflat a s) ∧
      essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) ≠ 0 := by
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
  have hvLocal : v ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    essentialFlat33_twoRowMinorFlatVector_mem_localRelationSpace
      a s m x y (factorColumnEmbedding t) r q hrank hpivot
  have hvRows : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s v j ∈
        m.asIdeal :=
    (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m v).mp hvLocal
  have hsigmaKernel : sigma • v ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle v hvRows
  have hvResidue : maximalResidueVector m
      (essentialFlat33AugmentedFactorPart v) ≠ 0 :=
    essentialFlat33_twoRowMinorFlatVector_factor_visible
      a s m x y t r q htx hty hpivot
  have hsigmaFactor : leftMulVector sigma
      (essentialFlat33AugmentedFactorPart v) ≠ 0 :=
    leftMulVector_ne_zero_of_maximalResidue_ne_zero
      m sigma hsigma hsigmaSocle
        (essentialFlat33AugmentedFactorPart v) hvResidue
  refine ⟨x, y, t, r, q, htx, hty, hpivot, hsigmaKernel, ?_⟩
  simpa [v, essentialFlat33AugmentedFactorPart, leftMulVector,
    Pi.smul_apply, smul_eq_mul] using hsigmaFactor

/-- Exact one-vector fixed-degree reformulation of the rank-two socle-minor
predicate.  It replaces membership in the honest class space by the precise
degree-six landing in `span(factors) * ker(rho₃)`. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_iff_degreeSixLanding
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
        hu ell hflat a s m sigma ↔
      ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
          (c : Fin 5 → Form 3),
        factorColumnEmbedding t ≠ x ∧
        factorColumnEmbedding t ≠ y ∧
        finColumnTwoRowMinor
            (essentialFlat33MaximalResidueAugmentedColumns a s m)
            x y r q ≠ 0 ∧
        flatRhoThreeVector hflat c =
          essentialFlat33AugmentedFactorPart
            (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
              hflat a s x y (factorColumnEmbedding t) r q) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat)) := by
  constructor
  · rintro ⟨x, y, t, r, q, htx, hty, hpivot, hclass⟩
    choose c hc using fun i : Fin 5 ↦
      flatRhoThree_surjective hflat
        (essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) i)
    have hcRho : flatRhoThreeVector hflat c =
        essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) := by
      funext i
      exact hc i
    refine ⟨x, y, t, r, q, c, htx, hty, hpivot, hcRho, ?_⟩
    apply (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat c).mp
    rwa [hcRho]
  · rintro ⟨x, y, t, r, q, c, htx, hty, hpivot, hcRho, hcProduct⟩
    refine ⟨x, y, t, r, q, htx, hty, hpivot, ?_⟩
    rw [← hcRho]
    exact (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat c).mpr hcProduct

/-- Under the genuine essential Hilbert--Burch hypotheses, the canonical
rank-two socle target has a cubic lift with product in `ker(rho₃)²`.
For that same lift, honesty is equivalent to the sharper factor-kernel
landing.  This is the exact remaining obstruction even for a nonzero
square-zero socle element. -/
theorem exists_rankTwo_socleMinorLift_with_exact_product_obstruction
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
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
        (c : Fin 5 → Form 3),
      factorColumnEmbedding t ≠ x ∧
      factorColumnEmbedding t ≠ y ∧
      finColumnTwoRowMinor
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          x y r q ≠ 0 ∧
      essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) ≠ 0 ∧
      flatRhoThreeVector hflat c =
        essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) ∧
      (essentialFlat33AugmentedFactorPart
          (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
            hflat a s x y (factorColumnEmbedding t) r q) ∈
            flatCubicSyzygyClassSpace hflat u hu ↔
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ
              (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat))) := by
  obtain ⟨x, y, t, r, q, htx, hty, hpivot, hsigmaKernel,
      hsigmaFactor⟩ :=
    exists_rankTwo_socleMinor_with_exact_nonzero_factor
      a s m hrank sigma hsigma hsigmaSocle
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs
        (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
          hflat a s x y (factorColumnEmbedding t) r q)
        hsigmaKernel
  refine ⟨x, y, t, r, q, c, htx, hty, hpivot, hsigmaFactor,
    hcRho, hcSquare, ?_⟩
  rw [← hcRho]
  exact flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
    hu ell hflat c

/-- Genuine Hilbert--Burch exactness sharpens the one-vector predicate to an
exact intersection test: the selected degree-six factor product already lies
in `ker(rho₃)²`, and the predicate holds precisely when one such selected
lift also lies in `span(factors) * ker(rho₃)`. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_iff_kernelSquare_landing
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
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
        hu ell hflat a s m sigma ↔
      ∃ (x y : Fin 7) (t : Fin 5) (r q : Fin 3)
          (c : Fin 5 → Form 3),
        factorColumnEmbedding t ≠ x ∧
        factorColumnEmbedding t ≠ y ∧
        finColumnTwoRowMinor
            (essentialFlat33MaximalResidueAugmentedColumns a s m)
            x y r q ≠ 0 ∧
        flatRhoThreeVector hflat c =
          essentialFlat33AugmentedFactorPart
            (sigma • essentialFlat33AugmentedTwoRowMinorFlatVector
              hflat a s x y (factorColumnEmbedding t) r q) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (LinearMap.ker (flatRhoThree hflat))
            (LinearMap.ker (flatRhoThree hflat)) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat)) := by
  constructor
  · rintro ⟨x, y, t, r, q, htx, hty, hpivot, hclass⟩
    let v := essentialFlat33AugmentedTwoRowMinorFlatVector hflat a s x y
      (factorColumnEmbedding t) r q
    have hvLocal : v ∈
        essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
      essentialFlat33_twoRowMinorFlatVector_mem_localRelationSpace
        a s m x y (factorColumnEmbedding t) r q hrank hpivot
    have hvRows : ∀ j : Fin 3,
        essentialFlat33AugmentedFlatRelationMap hflat a s v j ∈
          m.asIdeal :=
      (mem_essentialFlat33LocalAugmentedRelationSpace_iff
        hflat a s m v).mp hvLocal
    have hsigmaKernel : sigma • v ∈ LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
      smul_mem_ker_of_map_values_mem_ideal_annihilator
        (essentialFlat33AugmentedFlatRelationMap hflat a s)
        m.asIdeal sigma hsigmaSocle v hvRows
    obtain ⟨c, hcRho, hcSquare⟩ :=
      exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
        hu h1 h2 ell hflat a ha s hs (sigma • v) hsigmaKernel
    have hcLanding : indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat)) := by
      apply (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
        hu ell hflat c).mp
      rw [hcRho]
      simpa [v] using hclass
    exact ⟨x, y, t, r, q, c, htx, hty, hpivot,
      by simpa [v] using hcRho, hcSquare, hcLanding⟩
  · rintro ⟨x, y, t, r, q, c, htx, hty, hpivot,
      hcRho, _hcSquare, hcLanding⟩
    refine ⟨x, y, t, r, q, htx, hty, hpivot, ?_⟩
    rw [← hcRho]
    exact (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu ell hflat c).mpr hcLanding

/-! ## Failure of the naive square-zero cofactor-span argument -/

/-- A two-dimensional trivial square-zero extension, used to test what can
be deduced from seven-column real independence alone. -/
abbrev RankTwoSquareZeroJetAlgebra :=
  TrivSqZeroExt ℝ (Fin 2 → ℝ)

private def rankTwoSquareZeroJet (i : Fin 2) :
    RankTwoSquareZeroJetAlgebra :=
  TrivSqZeroExt.inr (Pi.single i 1)

/-- Seven independent columns with residue rank two.  Five nilpotent
directions lie in the two residue pivot rows, while only the first
square-zero direction occurs transverse to those rows. -/
private def rankTwoSquareZeroColumns :
    Fin 7 → Fin 3 → RankTwoSquareZeroJetAlgebra :=
  ![![1, 0, 0],
    ![rankTwoSquareZeroJet 0, 0, 0],
    ![0, 1, 0],
    ![0, rankTwoSquareZeroJet 1, 0],
    ![0, 0, rankTwoSquareZeroJet 0],
    ![1, rankTwoSquareZeroJet 0, 0],
    ![rankTwoSquareZeroJet 1, 1, rankTwoSquareZeroJet 0]]

private def rankTwoSquareZeroDet
    (x y z : Fin 3 → RankTwoSquareZeroJetAlgebra) :
    RankTwoSquareZeroJetAlgebra :=
  x 0 * (y 1 * z 2) - x 0 * (y 2 * z 1) -
    x 1 * (y 0 * z 2) + x 1 * (y 2 * z 0) +
    x 2 * (y 0 * z 1) - x 2 * (y 1 * z 0)

private def rankTwoSquareZeroCofactorRelation
    (w x y z : Fin 7) : Fin 7 → RankTwoSquareZeroJetAlgebra :=
  Pi.single w (-rankTwoSquareZeroDet
      (rankTwoSquareZeroColumns x)
      (rankTwoSquareZeroColumns y)
      (rankTwoSquareZeroColumns z)) +
    Pi.single x (rankTwoSquareZeroDet
      (rankTwoSquareZeroColumns w)
      (rankTwoSquareZeroColumns y)
      (rankTwoSquareZeroColumns z)) +
    Pi.single y (-rankTwoSquareZeroDet
      (rankTwoSquareZeroColumns w)
      (rankTwoSquareZeroColumns x)
      (rankTwoSquareZeroColumns z)) +
    Pi.single z (rankTwoSquareZeroDet
      (rankTwoSquareZeroColumns w)
      (rankTwoSquareZeroColumns x)
      (rankTwoSquareZeroColumns y))

private def rankTwoSquareZeroCofactorSpan :
    Submodule ℝ (Fin 7 → RankTwoSquareZeroJetAlgebra) :=
  Submodule.span ℝ (Set.range (fun p : Fin 7 × Fin 7 × Fin 7 × Fin 7 ↦
    rankTwoSquareZeroCofactorRelation p.1 p.2.1 p.2.2.1 p.2.2.2))

private theorem rankTwoSquareZeroColumns_linearIndependent :
    LinearIndependent ℝ rankTwoSquareZeroColumns := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      TrivSqZeroExt.fst (v 0)) hc
  have h1 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      TrivSqZeroExt.fst (v 1)) hc
  have h2 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      (TrivSqZeroExt.snd (v 0)) 0) hc
  have h3 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      (TrivSqZeroExt.snd (v 0)) 1) hc
  have h4 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      (TrivSqZeroExt.snd (v 1)) 0) hc
  have h5 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      (TrivSqZeroExt.snd (v 1)) 1) hc
  have h6 := congrArg
    (fun v : Fin 3 → RankTwoSquareZeroJetAlgebra ↦
      (TrivSqZeroExt.snd (v 2)) 0) hc
  simp [rankTwoSquareZeroColumns, rankTwoSquareZeroJet,
    Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
  fin_cases i
  · change c 0 = 0
    linarith
  · change c 1 = 0
    exact h2
  · change c 2 = 0
    linarith
  · change c 3 = 0
    exact h5
  · change c 4 = 0
    linarith
  · change c 5 = 0
    exact h4
  · change c 6 = 0
    exact h3

private theorem rankTwoSquareZero_det_eta_eq_zero
    (x y z : Fin 7) :
    TrivSqZeroExt.snd
        (rankTwoSquareZeroDet
          (rankTwoSquareZeroColumns x)
          (rankTwoSquareZeroColumns y)
          (rankTwoSquareZeroColumns z)) 1 = 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [rankTwoSquareZeroDet, rankTwoSquareZeroColumns,
      rankTwoSquareZeroJet]

private theorem rankTwoSquareZero_cofactor_eta_eq_zero
    (w x y z i : Fin 7) :
    TrivSqZeroExt.snd
        (rankTwoSquareZeroCofactorRelation w x y z i) 1 = 0 := by
  classical
  have hsingle (k : Fin 7) (r : RankTwoSquareZeroJetAlgebra)
      (hr : TrivSqZeroExt.snd r 1 = 0) :
      TrivSqZeroExt.snd ((Pi.single k r :
        Fin 7 → RankTwoSquareZeroJetAlgebra) i) 1 = 0 := by
    by_cases hki : k = i
    · subst k
      simpa using hr
    · rw [Pi.single_eq_of_ne (Ne.symm hki)]
      rfl
  simp only [rankTwoSquareZeroCofactorRelation, Pi.add_apply,
    TrivSqZeroExt.snd_add]
  rw [hsingle w _ (by
        simpa using congrArg Neg.neg
          (rankTwoSquareZero_det_eta_eq_zero x y z)),
    hsingle x _ (rankTwoSquareZero_det_eta_eq_zero w y z),
    hsingle y _ (by
        simpa using congrArg Neg.neg
          (rankTwoSquareZero_det_eta_eq_zero w x z)),
    hsingle z _ (rankTwoSquareZero_det_eta_eq_zero w x y)]
  simp

/-- Seven-column real independence and residue rank two do **not** force a
prescribed square-zero socle multiple of the pivot-minor relation to lie in
the real span of augmented cofactor relations.  In this explicit example
all maximal minors point in the first nilpotent direction, whereas the
prescribed multiplier points in the second one.

Consequently, a proof of the rank-two socle-minor predicate needs an
additional transverse-jet/saturation input; independence by itself cannot
close the square-zero branch. -/
theorem exists_squareZero_rankTwo_independent_columns_socleMinor_not_mem_cofactorSpan :
    LinearIndependent ℝ rankTwoSquareZeroColumns ∧
    finColumnTwoRowMinor
        (fun i j ↦ TrivSqZeroExt.fst (rankTwoSquareZeroColumns i j))
        0 2 0 1 ≠ 0 ∧
    rankTwoSquareZeroJet 1 ≠ 0 ∧
    rankTwoSquareZeroJet 1 * rankTwoSquareZeroJet 1 = 0 ∧
    (fun i ↦ rankTwoSquareZeroJet 1 *
        finColumnTwoRowMinorRelation rankTwoSquareZeroColumns
          0 2 1 0 1 i) ∉ rankTwoSquareZeroCofactorSpan := by
  refine ⟨rankTwoSquareZeroColumns_linearIndependent, ?_, ?_, ?_, ?_⟩
  · have h00 : TrivSqZeroExt.fst
        (rankTwoSquareZeroColumns 0 0) = (1 : ℝ) := by rfl
    have h21 : TrivSqZeroExt.fst
        (rankTwoSquareZeroColumns 2 1) = (1 : ℝ) := by rfl
    have h20 : TrivSqZeroExt.fst
        (rankTwoSquareZeroColumns 2 0) = (0 : ℝ) := by rfl
    have h01 : TrivSqZeroExt.fst
        (rankTwoSquareZeroColumns 0 1) = (0 : ℝ) := by rfl
    rw [finColumnTwoRowMinor, h00, h21, h20, h01]
    norm_num
  · intro hzero
    have h := congrArg
      (fun v : RankTwoSquareZeroJetAlgebra ↦
        (TrivSqZeroExt.snd v) 1) hzero
    simp [rankTwoSquareZeroJet] at h
  · simp [rankTwoSquareZeroJet]
  · intro hspan
    have heta : (TrivSqZeroExt.snd
        ((fun i ↦ rankTwoSquareZeroJet 1 *
          finColumnTwoRowMinorRelation rankTwoSquareZeroColumns
            0 2 1 0 1 i) 1)) 1 = 0 := by
      refine Submodule.span_induction
        (p := fun v : Fin 7 → RankTwoSquareZeroJetAlgebra ↦
          fun _ ↦ (TrivSqZeroExt.snd (v 1)) 1 = 0) ?_ ?_ ?_ ?_
          hspan
      · rintro _ ⟨⟨w, x, y, z⟩, rfl⟩
        exact rankTwoSquareZero_cofactor_eta_eq_zero w x y z 1
      · simp
      · intro v w _hv _hw hv hw
        simp [hv, hw]
      · intro c v _hv hv
        simp [hv]
    simp [finColumnTwoRowMinorRelation,
      finColumnTwoRowMinor, rankTwoSquareZeroColumns,
      rankTwoSquareZeroJet] at heta

end TernarySextic
