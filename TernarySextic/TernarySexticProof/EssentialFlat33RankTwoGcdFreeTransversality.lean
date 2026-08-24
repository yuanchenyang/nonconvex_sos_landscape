import TernarySextic.TernarySexticProof.EssentialFlat33RankTwoTransversePersistence
import TernarySextic.TernarySexticProof.ProjectiveLinearCoordinateChange

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # The gcd-free transverse rank-two boundary

The concrete transverse-rank-one Hilbert--Burch chart is incompatible with
gcd-free factor cubics.  To turn this calculation into the desired global
contrapositive, one must normalize an arbitrary failure of local transverse
cofactor persistence to that chart, allowing projective coordinate change
and real recombination of the five cubics.

The projective coordinate-change API is already sufficient to prove that
every such normalized family still has a common linear factor.  What is not
present in the repository is the local row/column normal-form theorem which
produces those coordinates from failure of persistence.  This file
formalizes the invariant normal form, proves its common-factor consequence,
and packages that one missing theorem exactly. -/

/-! ## Coordinate-invariant degenerate transverse normal form -/

/-- Tagged cubic forms in the degenerate transverse Hilbert--Burch chart. -/
def rankTwoDegenerateTransverseFactorCubicForms
    (X Y Z : Form 1) : Fin 5 → Form 3 :=
  fun i ↦ ∑ j : Fin 3, formMul
    (hilbertBurchMinors
      (rankTwoDegenerateTransverseHilbertBurchRows X Y Z) j)
    (rankTwoDegenerateTransverseFactorColumns X Y Z i j)

/-- Explicit quadratic cofactors after removing the common factor `Y`. -/
def rankTwoDegenerateTransverseCommonCofactors
    (X Y Z : Form 1) : Fin 5 → Form 2 :=
  ![formMul Y X, formMul Y Y, -formMul X X,
    -formMul X Z, formMul X X - formMul Y Z]

/-- The chart cubics are literally `Y` times the displayed quadrics. -/
theorem rankTwoDegenerateTransverseFactorCubicForms_eq_formMul
    (X Y Z : Form 1) (i : Fin 5) :
    rankTwoDegenerateTransverseFactorCubicForms X Y Z i =
      formMul Y (rankTwoDegenerateTransverseCommonCofactors X Y Z i) := by
  fin_cases i <;>
    apply Subtype.ext <;>
    simp [rankTwoDegenerateTransverseFactorCubicForms,
      rankTwoDegenerateTransverseCommonCofactors,
      rankTwoDegenerateTransverseHilbertBurchRows,
      rankTwoDegenerateTransverseFactorColumns, hilbertBurchMinors,
      Fin.sum_univ_succ, formMul] <;> ring

/-- A coordinate-invariant version of the degenerate transverse chart.
The five target cubics may be arbitrary real combinations of the chart
cubics after an honest projective change of the three linear coordinates. -/
def IsEssentialFlat33RankTwoDegenerateTransverseNormalForm
    (u : RankFiveVec) : Prop :=
  ∃ (X Y Z : Form 1)
      (source target : Module.Basis (Fin 3) ℝ (Form 1))
      (c : Fin 5 → Fin 5 → ℝ),
    Y.1 ≠ 0 ∧
    ∀ i : Fin 5,
      u i = ∑ k : Fin 5, c i k •
        (projectiveLinearBasisChangeForm source target 3
          (rankTwoDegenerateTransverseFactorCubicForms X Y Z k)).1

/-- Projective coordinate change and real recombination cannot remove the
common factor from the degenerate transverse normal form. -/
theorem factorCubicsHaveCommonLinearFactor_of_rankTwoDegenerateTransverseNormalForm
    {u : RankFiveVec}
    (hnormal : IsEssentialFlat33RankTwoDegenerateTransverseNormalForm u) :
    FactorCubicsHaveCommonLinearFactor u := by
  obtain ⟨X, Y, Z, source, target, c, hY, hu⟩ := hnormal
  let E1 := projectiveLinearBasisChangeFormEquiv source target 1
  let E2 := projectiveLinearBasisChangeFormEquiv source target 2
  let E3 := projectiveLinearBasisChangeFormEquiv source target 3
  let ell : Form 1 := E1 Y
  let h : Fin 5 → Form 2 := fun i ↦
    ∑ k : Fin 5, c i k •
      E2 (rankTwoDegenerateTransverseCommonCofactors X Y Z k)
  have hYForm : Y ≠ 0 := by
    intro hzero
    apply hY
    simp [hzero]
  have hell : ell.1 ≠ 0 := by
    have hellForm : ell ≠ 0 :=
      (E1.map_ne_zero_iff).mpr hYForm
    intro hzero
    apply hellForm
    apply Subtype.ext
    simpa [ell] using hzero
  refine ⟨ell, h, hell, ?_⟩
  intro i
  rw [hu i]
  have hterm (k : Fin 5) :
      E3 (rankTwoDegenerateTransverseFactorCubicForms X Y Z k) =
        formMul ell
          (E2 (rankTwoDegenerateTransverseCommonCofactors X Y Z k)) := by
    rw [rankTwoDegenerateTransverseFactorCubicForms_eq_formMul]
    exact projectiveLinearBasisChangeForm_formMul source target _ _
  have hforms :
      (∑ k : Fin 5, c i k •
        E3 (rankTwoDegenerateTransverseFactorCubicForms X Y Z k)) =
      formMul ell (h i) := by
    calc
      (∑ k : Fin 5, c i k •
          E3 (rankTwoDegenerateTransverseFactorCubicForms X Y Z k)) =
          ∑ k : Fin 5, c i k •
            formMul ell
              (E2 (rankTwoDegenerateTransverseCommonCofactors X Y Z k)) := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [hterm k]
      _ = formMul ell (h i) := by
        apply Subtype.ext
        simp [h, formMul, Fin.sum_univ_succ,
          MvPolynomial.smul_eq_C_mul]
        ring
  exact congrArg Subtype.val hforms

/-! ## The exact missing local coordinate theorem -/

/-- Pointwise coordinate-normalization assertion needed for the global
contrapositive.  Under a genuine Hilbert--Burch presentation at a real
square-zero length-three component of augmented residue rank two, failure
of transverse cofactor persistence must put the factor cubics into the
coordinate-invariant degenerate transverse normal form above.

This proposition is intentionally only the missing row/column normalization;
all consequences of the normal form are proved unconditionally below. -/
def HasEssentialFlat33RankTwoFailureDegenerateTransverseNormalForm : Prop :=
  ∀ {B : DotForm} {p : Poly} {u : RankFiveVec},
    ∀ (hu : IsAdmissiblePoint u)
      (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
    (∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j)) →
    HasHilbertBurchMinors33 (residualFunctional B p u) h2 s →
    ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (sigma : FlatOperatorAlgebra hflat),
    (¬ IsNonrealFlatOperatorMaximalResidue m) →
    m.asIdeal * m.asIdeal = ⊥ →
    sigma ≠ 0 →
    sigma ∈ m.asIdeal.annihilator →
    (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) →
    ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma →
    IsEssentialFlat33RankTwoDegenerateTransverseNormalForm u

/-- The missing coordinate theorem would prove the desired contrapositive:
failure of transverse persistence forces a common linear factor. -/
theorem factorCubicsHaveCommonLinearFactor_of_not_transverseCofactorPersistence
    (hnormalize :
      HasEssentialFlat33RankTwoFailureDegenerateTransverseNormalForm)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hmSq : m.asIdeal * m.asIdeal = ⊥)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2)
    (hfail : ¬ HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma) :
    FactorCubicsHaveCommonLinearFactor u := by
  apply factorCubicsHaveCommonLinearFactor_of_rankTwoDegenerateTransverseNormalForm
  exact hnormalize hu ell hflat h1 h2 a s ha hs m sigma hreal hmSq
    hsigma hsigmaSocle hrank hfail

/-- Consequently, conditional only on the isolated coordinate-normalization
theorem, gcd-freeness forces transverse persistence at every real
square-zero augmented-rank-two component. -/
theorem transverseCofactorPersistence_of_gcdFree_and_failureNormalForm
    (hnormalize :
      HasEssentialFlat33RankTwoFailureDegenerateTransverseNormalForm)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hmSq : m.asIdeal * m.asIdeal = ⊥)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    HasEssentialFlat33RankTwoTransverseCofactorPersistenceAt
      hflat a s m sigma := by
  by_contra hfail
  exact hgcdFree
    (factorCubicsHaveCommonLinearFactor_of_not_transverseCofactorPersistence
      hnormalize hu ell hflat h1 h2 a s ha hs m hreal hmSq sigma
        hsigma hsigmaSocle hrank hfail)

/-- Conditional endpoint: the missing normal-form theorem plus gcd-freeness
gives the original one-vector rank-two socle-minor predicate. -/
theorem hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_of_gcdFree_failureNormalForm
    (hnormalize :
      HasEssentialFlat33RankTwoFailureDegenerateTransverseNormalForm)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hmSq : m.asIdeal * m.asIdeal = ⊥)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) :
    HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
      hu ell hflat a s m sigma := by
  apply
    hasEssentialFlat33AugmentedRankTwoSocleMinorClassAt_of_transverseCofactorPersistence
      hu ell hflat h2 a s ha hs m hrank sigma
  exact transverseCofactorPersistence_of_gcdFree_and_failureNormalForm
    hnormalize hu hgcdFree ell hflat h1 h2 a s ha hs m hreal hmSq sigma
      hsigma hsigmaSocle hrank

end TernarySextic
