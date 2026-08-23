import TernarySextic.TernarySexticProof.EssentialFlat33ExistentialLocalObstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Square-zero and split cases for a maximal-ideal socle element

The local lifting problem naturally has two algebraically exhaustive cases.
If the chosen socle element belongs to the maximal ideal, it is square-zero.
If it does not, its residue is invertible and it constructs an idempotent
projector onto that maximal component.  This separates the nonreduced local
case from the reduced/direct-factor case without assuming global reducedness.
-/

/-- A maximal-ideal socle element lying in that maximal ideal is square-zero. -/
theorem sq_eq_zero_of_mem_maximalIdeal_annihilator
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (sigma : R)
    (hsigmaM : sigma ∈ m.asIdeal)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    sigma ^ 2 = 0 := by
  rw [pow_two]
  exact Submodule.mem_annihilator.mp hsigmaSocle sigma hsigmaM

/-- A socle element with nonzero maximal residue yields a component
idempotent `e`: it annihilates the maximal ideal, is congruent to one modulo
that ideal, and fixes the original socle element. -/
theorem exists_componentIdempotent_of_mem_annihilator_not_mem_maximalIdeal
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (sigma : R)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaNotM : sigma ∉ m.asIdeal) :
    ∃ e : R,
      IsIdempotentElem e ∧
      e ∈ m.asIdeal.annihilator ∧
      e - 1 ∈ m.asIdeal ∧
      sigma * e = sigma := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have hsigmaResidue : Ideal.Quotient.mk m.asIdeal sigma ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk m.asIdeal sigma)⁻¹)
  let e := r * sigma
  have heDiff : e - 1 ∈ m.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub, map_mul, hr, inv_mul_cancel₀ hsigmaResidue,
      map_one, sub_self]
  have heSocle : e ∈ m.asIdeal.annihilator := by
    apply Submodule.mem_annihilator.mpr
    intro x hx
    change (r * sigma) * x = 0
    have hsx : sigma * x = 0 := by
      exact Submodule.mem_annihilator.mp hsigmaSocle x hx
    rw [mul_assoc, hsx, mul_zero]
  have heMulDiff : e * (e - 1) = 0 :=
    Submodule.mem_annihilator.mp heSocle (e - 1) heDiff
  have heIdem : IsIdempotentElem e := by
    change e * e = e
    calc
      e * e = e * (e - 1) + e := by ring
      _ = e := by rw [heMulDiff, zero_add]
  have hsigmaFix : sigma * e = sigma := by
    have hzero : sigma * (e - 1) = 0 :=
      Submodule.mem_annihilator.mp hsigmaSocle (e - 1) heDiff
    calc
      sigma * e = sigma * (e - 1) + sigma := by ring
      _ = sigma := by rw [hzero, zero_add]
  exact ⟨e, heIdem, heSocle, heDiff, hsigmaFix⟩

/-- The preceding idempotent gives the expected principal description of
the complementary maximal ideal. -/
theorem maximalIdeal_eq_span_one_sub_componentIdempotent
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (e : R)
    (heSocle : e ∈ m.asIdeal.annihilator)
    (heDiff : e - 1 ∈ m.asIdeal) :
    m.asIdeal = Ideal.span ({1 - e} : Set R) := by
  apply le_antisymm
  · intro x hx
    have hex : e * x = 0 :=
      Submodule.mem_annihilator.mp heSocle x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨x, ?_⟩
    rw [sub_mul, one_mul, hex, sub_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    simpa only [neg_sub] using (m.asIdeal.neg_mem heDiff)

/-- Pointwise square-zero lifting input. -/
def HasEssentialFlat33VisibleGoodSquareZeroSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator → sigma ^ 2 = 0 →
      ¬ essentialFlat33GoodSocleLocalRelationSpace
          hu ell hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m

/-- Pointwise direct-factor lifting input. -/
def HasEssentialFlat33VisibleGoodSplitSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat),
    sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
      (∃ e : FlatOperatorAlgebra hflat,
        IsIdempotentElem e ∧
        e ∈ m.asIdeal.annihilator ∧
        e - 1 ∈ m.asIdeal ∧ sigma * e = sigma) →
      ¬ essentialFlat33GoodSocleLocalRelationSpace
          hu ell hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m

/-- The square-zero and direct-factor cases exhaust all nonzero socle
elements at every maximal ideal. -/
theorem essentialFlat33_visibleGoodSocleLocalRelation_of_squareZero_and_split
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsquare : HasEssentialFlat33VisibleGoodSquareZeroSocleLocalRelation
      hu ell hflat h2 a s)
    (hsplit : HasEssentialFlat33VisibleGoodSplitSocleLocalRelation
      hu ell hflat h2 a s) :
    HasEssentialFlat33VisibleGoodSocleLocalRelation
      hu ell hflat h2 a s := by
  intro m sigma hsigma hsigmaSocle
  by_cases hsigmaM : sigma ∈ m.asIdeal
  · exact hsquare m sigma hsigma hsigmaSocle
      (sq_eq_zero_of_mem_maximalIdeal_annihilator
        m sigma hsigmaM hsigmaSocle)
  · exact hsplit m sigma hsigma hsigmaSocle
      (exists_componentIdempotent_of_mem_annihilator_not_mem_maximalIdeal
        m sigma hsigmaSocle hsigmaM)

/-- Rank-level pair of the two exhaustive socle-component lifting
obligations, restricted to genuine essential Hilbert--Burch presentations. -/
def HasGcdFreeRankThreeEssentialSquareZeroAndSplitGoodLocalRelations : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      HasHilbertBurchMinors33 (residualFunctional B p u) h2 s →
      HasEssentialFlat33VisibleGoodSquareZeroSocleLocalRelation
          hu ell hflat h2 a s ∧
        HasEssentialFlat33VisibleGoodSplitSocleLocalRelation
          hu ell hflat h2 a s

theorem hasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation_of_squareZero_and_split
    (hcases :
      HasGcdFreeRankThreeEssentialSquareZeroAndSplitGoodLocalRelations) :
    HasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  obtain ⟨hsquare, hsplit⟩ :=
    hcases B p u hu hfocp hli hgcdFree hrank h1
      ell hflat h2 h3 a s ha hs
  exact essentialFlat33_visibleGoodSocleLocalRelation_of_squareZero_and_split
    hu ell hflat h2 a s hsquare hsplit

/-- The two exhaustive essential local cases, together with the split-free
binary selected lift, close residual rank three. -/
theorem gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialSquareZeroSplitGoodLocalRelations
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialSquareZeroAndSplitGoodLocalRelations) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialVisibleGoodLocalRelation
    hbinary
    (hasGcdFreeRankThreeEssentialVisibleGoodSocleLocalRelation_of_squareZero_and_split
      hessential)

end TernarySextic
