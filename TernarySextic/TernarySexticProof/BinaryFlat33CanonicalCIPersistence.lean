import TernarySextic.TernarySexticProof.BinaryFlat33ExistentialLocalObstruction
import TernarySextic.TernarySexticProof.BinaryFlatCubicKernelDecomposition

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Canonical complete-intersection persistence in binary flat `(3,3)`

The rank-three decomposition theorem does not produce an arbitrary
presentation `L \subset (e,g)`: it produces generators of the actual degree
one and residual binary degree-three apolar kernels.  This file records that
minimal interface.  It is the appropriate rank-level premise for the
explicit CI division, and avoids the stronger quantification over every
possible `(e,g)` presentation.
-/

/-- A canonical degree-one generator is exactly the kernel of the first flat
restriction map. -/
theorem ker_flatRhoOne_eq_span_of_binaryFlat33CanonicalGenerator
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (e : Form 1)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e) :
    LinearMap.ker (flatRhoOne hflat) = ℝ ∙ e := by
  rw [ker_flatRhoOne_eq_leftApolarKernel, hK1]

/-- The two canonical generators give the whole cubic flat kernel.  This is
the exact `(I_Z)_3 = e S_2 + R g` identity needed by Koszul division. -/
theorem ker_flatRhoThree_eq_binaryFlat33CompleteIntersectionCubicSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (e : Form 1) (g : Form 3)
    (hK1 : leftApolarKernel lambda 1 5 = ℝ ∙ e)
    (hK3 : binaryCubicApolarKernel lambda = ℝ ∙ g) :
    LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g := by
  rw [ker_flatRhoThree,
    degreeThreeApolarKernel_eq_linearProduct_sup_binaryKernel]
  unfold linearApolarProductSpace
  unfold binaryFlat33CompleteIntersectionCubicSpace
  rw [hK1, hK3]

/-- Minimal canonical-witness version of binary adapted universal
persistence.  The two kernel equalities are precisely those returned by
`exists_binaryFlat33_factorCofactors`. -/
def HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      leftApolarKernel (residualFunctional B p u) 1 5 = ℝ ∙ e →
      binaryCubicApolarKernel (residualFunctional B p u) = ℝ ∙ g →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33SocleAdaptedUniversalClass hu ell hflat a c

/-- The canonical predicate is sufficient at the only use site: the
canonical witnesses supplied by the apolar decomposition theorem. -/
theorem binaryFlat33_oneLocalCubicFinBasisLifts_of_canonicalUniversalPersistence
    (hpersist :
      HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence)
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (hrank : Module.finrank ℝ
      (LinearMap.range (catalecticantMap B p u)) = 3)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :
    HasBinaryFlat33OneLocalCubicFinBasisLifts hu ell hflat h2 := by
  obtain ⟨e, g, a, c, he, hg, hK1, hK3, hdecomp⟩ :=
    exists_binaryFlat33_factorCofactors hu hsocp.1 h1 h3
  have huniversal : HasBinaryFlat33SocleAdaptedUniversalClass
      hu ell hflat a c :=
    hpersist B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat h2 h3
      e g a c he hg hK1 hK3 hdecomp
  have hlift : HasBinaryFlat33SocleAdaptedGlobalCubicFinBasisLifts
      hu ell hflat h2 a c :=
    (binaryFlat33_socleAdaptedGlobalLifts_iff_universalClass
      hu ell hflat h2 a c).2 huniversal
  exact binaryFlat33_oneLocalCubicFinBasisLifts_of_socp_and_adaptedGlobalLifts
    hB hu hsocp ell hflat h2 a c hlift

/-- Canonical-witness version of the exact visible-good local criterion. -/
def HasGcdFreeRankThreeBinaryCanonicalVisibleGoodSocleLocalRelation : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 2 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
      (e : Form 1) (g : Form 3)
      (a : Fin 5 → Form 2) (c : Fin 5 → ℝ),
      e ≠ 0 → g ≠ 0 →
      leftApolarKernel (residualFunctional B p u) 1 5 = ℝ ∙ e →
      binaryCubicApolarKernel (residualFunctional B p u) = ℝ ∙ g →
      (∀ t : Fin 5,
        admissiblePointCubics u hu t = formMul e (a t) + c t • g) →
      HasBinaryFlat33VisibleGoodSocleLocalRelation hu ell hflat h2 a c

theorem canonicalUniversalPersistence_of_canonicalVisibleGood
    (hgood :
      HasGcdFreeRankThreeBinaryCanonicalVisibleGoodSocleLocalRelation) :
    HasGcdFreeRankThreeBinaryCanonicalSocleAdaptedUniversalPersistence := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    e g a c he hg hK1 hK3 hdecomp
  exact binaryFlat33_socleAdaptedUniversalClass_of_visibleGoodLocalRelation
    hu ell hflat h2 a c
      (hgood B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
        e g a c he hg hK1 hK3 hdecomp)

end TernarySextic
