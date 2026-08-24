import TernarySextic.TernarySexticProof.EssentialFlat33ExistentialLocalObstruction
import TernarySextic.TernarySexticProof.BinaryFlat33NonrealRangeFiber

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

/-! ## The socle line over a real residue -/

/-- At a one-dimensional real residue, multiplication on an annihilator
element depends only on one real scalar.  This is the local algebra reason
that the three flat-basis lifting tests collapse to one test at a real
component. -/
theorem exists_real_smul_eq_mul_socle_of_residue_finrank_one
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (m : MaximalSpectrum R) (sigma : R)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : Module.finrank ℝ (R ⧸ m.asIdeal) = 1)
    (r : R) :
    ∃ c : ℝ, r * sigma = c • sigma := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  obtain ⟨c, hc⟩ :=
    algebraMap_surjective_of_finrank_eq_one hreal
      (Ideal.Quotient.mk m.asIdeal r)
  have hdiff : r - algebraMap ℝ R c ∈ m.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [map_sub]
    change (Ideal.Quotient.mk m.asIdeal r) -
      algebraMap ℝ (R ⧸ m.asIdeal) c = 0
    rw [← hc, sub_self]
  have hzero : (r - algebraMap ℝ R c) * sigma = 0 := by
    rw [mul_comm]
    exact Submodule.mem_annihilator.mp hsigmaSocle _ hdiff
  refine ⟨c, ?_⟩
  calc
    r * sigma = (r - algebraMap ℝ R c) * sigma +
        algebraMap ℝ R c * sigma := by ring
    _ = algebraMap ℝ R c * sigma := by rw [hzero, zero_add]
    _ = c • sigma := by rw [Algebra.smul_def]

/-- Consequently one honest cubic class supported on a real socle line is
already universal: all of its flat-algebra multiples are real scalar
multiples of the same honest class. -/
theorem mem_universalFlatCubicSyzygySubmodule_of_socle_real_oneClass
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (z : Fin 5 → FlatOperatorAlgebra hflat)
    (hz : (fun i ↦ sigma * z i) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    (fun i ↦ sigma * z i) ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hrealDim : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
    simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
  intro r
  obtain ⟨c, hc⟩ :=
    @exists_real_smul_eq_mul_socle_of_residue_finrank_one
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (instModuleFiniteFlatOperatorAlgebra hflat)
      m sigma hsigmaSocle hrealDim r
  have hcz := (flatCubicSyzygyClassSpace hflat u hu).smul_mem c hz
  have heq : (fun i ↦ r * (sigma * z i)) =
      c • (fun i ↦ sigma * z i) := by
    funext i
    calc
      r * (sigma * z i) = (r * sigma) * z i := (mul_assoc _ _ _).symm
      _ = (c • sigma) * z i := by rw [hc]
      _ = c • (sigma * z i) := Algebra.smul_mul_assoc c sigma (z i)
  rw [heq]
  exact hcz

/-- Pointwise real-residue lifting criterion.  It asks for only one honest
socle-localized cubic class, rather than three independently chosen
flat-basis lifts. -/
theorem essentialFlat33_realSocle_good_of_one_honest_class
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
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzClass : essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  apply SetLike.not_le_iff_exists.mpr
  refine ⟨z, ?_, hzVisible⟩
  apply
    (mem_ker_essentialFlat33FinBasisFactorProductObstructionMap_iff
      hu ell hflat h2
      (essentialFlat33AugmentedFactorPart (sigma • z.1))).mpr
  exact mem_universalFlatCubicSyzygySubmodule_of_socle_real_oneClass
    hu ell hflat m sigma hsigmaSocle hreal
      (essentialFlat33AugmentedFactorPart z.1) (by
        simpa [essentialFlat33AugmentedFactorPart, Pi.smul_apply,
          smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hzClass)

/-- A nonzero square-zero socle element of a three-dimensional flat algebra
cannot lie over a nonreal residue.  At a nonreal residue the maximal ideal
is a one-dimensional idempotent factor, whose intersection with its
annihilator is zero. -/
theorem not_nonrealResidue_of_nonzero_squareZero_socle
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (h3 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0) :
    ¬ IsNonrealFlatOperatorMaximalResidue m := by
  intro hnonreal
  have hsigmaM : sigma ∈ m.asIdeal := by
    have hmul : sigma * sigma ∈ m.asIdeal := by
      change sigma ^ 2 ∈ m.asIdeal
      rw [hsigmaSq]
      exact m.asIdeal.zero_mem
    exact (m.isMaximal.isPrime.mem_or_mem hmul).elim id id
  obtain ⟨e, he, hm⟩ :=
    exists_idempotentGenerator_flatOperatorMaximalIdeal_of_hilbert_three_of_nonreal
      h3 m hnonreal
  have heM : e ∈ m.asIdeal := by
    rw [hm]
    exact Submodule.mem_span_singleton_self e
  have hzero : sigma * e = 0 :=
    Submodule.mem_annihilator.mp hsigmaSocle e heM
  have hsigmaFix : sigma * e = sigma := by
    rw [hm] at hsigmaM
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsigmaM
    calc
      sigma * e = (r • e) * e :=
        congrArg (fun x ↦ x * e) hr.symm
      _ = r • (e * e) := by rw [smul_mul_assoc]
      _ = r • e := by rw [he]
      _ = sigma := hr
  exact hsigma (hsigmaFix.symm.trans hzero)

/-- In the square-zero branch, a single honest lift of the socle-localized
factor vector supplies all three flat-basis lifts.  No degree-six global
product bound is used here. -/
theorem essentialFlat33_squareZero_good_of_one_honest_class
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
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzClass : essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  exact essentialFlat33_realSocle_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigmaSocle
      (not_nonrealResidue_of_nonzero_squareZero_socle
        h2 m sigma hsigma hsigmaSocle hsigmaSq)
      z hzVisible hzClass

/-- The same one-lift collapse applies to the real part of the split
branch.  The component idempotent certifies the branch, while real residue
dimension turns all flat multipliers into real scalars on its socle line. -/
theorem essentialFlat33_splitReal_good_of_one_honest_class
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (_hsplit : ∃ e : FlatOperatorAlgebra hflat,
      IsIdempotentElem e ∧ e ∈ m.asIdeal.annihilator ∧
        e - 1 ∈ m.asIdeal ∧ sigma * e = sigma)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
    (hzVisible : z ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m)
    (hzClass : essentialFlat33AugmentedFactorPart (sigma • z.1) ∈
      flatCubicSyzygyClassSpace hflat u hu) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m :=
  essentialFlat33_realSocle_good_of_one_honest_class
    hu ell hflat h2 a s m sigma hsigmaSocle hreal z hzVisible hzClass

/-!
The remaining Lemma 3.2 input is now genuinely a *one-class realization*
problem at square-zero and split-real components: find a visible local
augmented relation `z` for which the restriction class of the factor part
of `sigma • z` belongs to `flatCubicSyzygyClassSpace`.

The augmented four-column cofactors provide many unconditional members of
that honest class space.  What is not formal, and does not follow merely
from residue-field Cramer generation, is that a `sigma`-localized visible
kernel vector lies in their **real** span.  Cramer generation over the
residue field still leaves multiplication by the socle scalar `sigma`,
which is exactly the regularity/base-change issue.  Thus no global product
or full-intersection assertion is being smuggled into the branch split.
-/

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
