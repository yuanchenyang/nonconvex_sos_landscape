import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeHonestClass
import TernarySextic.TernarySexticProof.EssentialFlat33SocleComponentCases
import TernarySextic.TernarySexticProof.EssentialFlat33RelativeSaturation
import Mathlib.Algebra.DualNumber

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The precise socle base-change boundary in augmented residue rank three

The rank-three Cramer chart supplies a visible augmented cofactor relation
whose factor part is an honest cubic-syzygy class.  Socle multiplication
makes this local relation exact and preserves its nonzero factor part.  The
only step not supplied by Cramer linear algebra is preservation of the
fixed-degree honest class under that multiplication.

This file records the strongest unconditional consequence of the Cramer
chart, packages the remaining one-vector base-change statement, and proves
that it is exactly enough in the real-residue (in particular square-zero)
branch.  The final dual-number example documents why membership before
socle multiplication cannot, by itself, prove membership afterwards: the
honest class space is only a real subspace, not an algebra submodule.
-/

/-- At augmented residue rank three, the Cramer relation remains visible
after multiplication by any nonzero maximal-socle element, and its full
seven-coordinate socle multiple is an exact augmented relation.  Its
unmultiplied factor part is already an honest cubic-syzygy class.

Thus the sole missing fixed-degree assertion is membership of the displayed
socle-multiplied factor vector in `flatCubicSyzygyClassSpace`. -/
theorem exists_rankThree_localRelation_with_exact_nonzero_socleFactor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart z.1 ∈
        flatCubicSyzygyClassSpace hflat u hu ∧
      sigma • z.1 ∈ LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 := by
  obtain ⟨z, hzVisible, hzClass⟩ :=
    exists_visible_localRelation_honest_factorClass_of_rank_three
      hu ell hflat h2 a s ha hs m hrank
  have hzRows : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s z.1 j ∈
        m.asIdeal :=
    (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m z.1).mp z.2
  have hsigmaKernel : sigma • z.1 ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z.1 hzRows
  have hzResidue : maximalResidueVector m
      (essentialFlat33AugmentedFactorPart z.1) ≠ 0 := by
    intro hzero
    apply hzVisible
    exact (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m z.1).mpr ⟨z.2, hzero⟩
  have hsigmaFactor : leftMulVector sigma
      (essentialFlat33AugmentedFactorPart z.1) ≠ 0 :=
    leftMulVector_ne_zero_of_maximalResidue_ne_zero
      m sigma hsigma hsigmaSocle
        (essentialFlat33AugmentedFactorPart z.1) hzResidue
  refine ⟨z, hzVisible, hzClass, hsigmaKernel, ?_⟩
  simpa [essentialFlat33AugmentedFactorPart, leftMulVector,
    Pi.smul_apply, smul_eq_mul] using hsigmaFactor

/-- Under the genuine essential Hilbert--Burch hypotheses, the socle target
from the rank-three Cramer chart has a cubic coefficient lift whose factor
product lies in `K₃²`.  For this very lift, honest fixed-degree realization
is equivalent to the single sharper landing `product ∈ L K₃`.

This is the exact finite base-change gap left by the unconditional Cramer
and Hilbert--Burch calculations; no ambient intersection or arbitrary
relation is quantified over. -/
theorem exists_rankThree_socleFactorLift_with_exact_product_obstruction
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
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
        (c : Fin 5 → Form 3),
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart z.1 ∈
        flatCubicSyzygyClassSpace hflat u hu ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
      flatRhoThreeVector hflat c =
        essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) ∧
      (essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
          flatCubicSyzygyClassSpace hflat u hu ↔
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ
              (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat))) := by
  have hsRelation : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact relation_of_hasHilbertBurchMinors33
      (residualFunctional B p u) h2 s hs k
  obtain ⟨z, hzVisible, hzClass, hsigmaKernel, hsigmaFactor⟩ :=
    exists_rankThree_localRelation_with_exact_nonzero_socleFactor
      hu ell hflat h2 a s ha hsRelation m hrank
        sigma hsigma hsigmaSocle
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs (sigma • z.1) hsigmaKernel
  refine ⟨z, c, hzVisible, hzClass, hsigmaFactor, hcRho, hcSquare, ?_⟩
  rw [← hcRho]
  exact flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
    hu ell hflat c

/-- The genuinely missing pointwise assertion in the rank-three Cramer
chart: one of the visible honest Cramer relations stays in the honest cubic
class space after multiplication by the prescribed socle element.

This is strictly narrower than full cubic restriction surjectivity and does
not quantify over arbitrary local relations. -/
def HasEssentialFlat33AugmentedRankThreeSocleCofactorClassAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ z : essentialFlat33LocalAugmentedRelationSpace hflat a s m,
    z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart z.1 ∈
        flatCubicSyzygyClassSpace hflat u hu ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
        flatCubicSyzygyClassSpace hflat u hu

/-- The rank-three socle-Cramer assertion closes the real-residue local
obstruction.  In this branch one honest socle-localized class is universal,
because every algebra multiplier acts on the socle line by a real scalar. -/
theorem essentialFlat33_rankThree_realResidue_good_of_socleCofactorClass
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
    (hlift : HasEssentialFlat33AugmentedRankThreeSocleCofactorClassAt
      hu ell hflat a s m sigma) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨z, hzVisible, _hzClass, hsigmaClass⟩ := hlift
  exact essentialFlat33_realSocle_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigmaSocle hreal
      z hzVisible hsigmaClass

/-- In particular, the same one-vector assertion closes the square-zero
socle branch. -/
theorem essentialFlat33_rankThree_squareZero_good_of_socleCofactorClass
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
    (hlift : HasEssentialFlat33AugmentedRankThreeSocleCofactorClassAt
      hu ell hflat a s m sigma) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨z, hzVisible, _hzClass, hsigmaClass⟩ := hlift
  exact essentialFlat33_squareZero_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigma hsigmaSocle hsigmaSq
      z hzVisible hsigmaClass

/-! ## Why Cramer visibility alone does not perform socle base change -/

open DualNumber

/-- The real line spanned by `1` in the dual numbers contains an honest
nonzero vector but not its product by the nonzero square-zero socle element
`eps`.  This is the elementary linear-algebra obstruction behind the
remaining fixed-degree base-change statement: a real subspace need not be
stable under multiplication by the ambient Artin algebra. -/
theorem dualNumber_eps_not_mem_real_span_one :
    (DualNumber.eps : DualNumber ℝ) ∉
      Submodule.span ℝ ({1} : Set (DualNumber ℝ)) := by
  intro heps
  rw [Submodule.mem_span_singleton] at heps
  obtain ⟨c, hc⟩ := heps
  have hsnd := congrArg TrivSqZeroExt.snd hc
  simp at hsnd

/-- Consequently there is a real subspace containing `1` which is not
closed under multiplication by a nonzero square-zero element. -/
theorem exists_real_subspace_not_closed_under_nonzero_squareZero_mul :
    ∃ (S : Submodule ℝ (DualNumber ℝ))
      (sigma z : DualNumber ℝ),
      sigma ≠ 0 ∧ sigma ^ 2 = 0 ∧ z ∈ S ∧ sigma * z ∉ S := by
  refine ⟨Submodule.span ℝ ({1} : Set (DualNumber ℝ)),
    DualNumber.eps, 1, ?_, ?_, ?_, ?_⟩
  · intro heps
    have hsnd := congrArg TrivSqZeroExt.snd heps
    simp at hsnd
  · exact DualNumber.eps_pow_two
  · exact Submodule.subset_span (Set.mem_singleton 1)
  · simpa using dualNumber_eps_not_mem_real_span_one

end TernarySextic
