import TernarySextic.TernarySexticProof.EssentialFlat33CubicRestrictionSurjectivity

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # A product-space form of the essential cubic regularity input

One strong sufficient form of the degree-six restriction-surjectivity
conclusion of blueprint Lemma 3.2 can be stated without sheaves.  Let `L` be the span of the five factor
cubics and let `K₃` be the apolar cubic kernel.  Coordinatewise flat
restriction has kernel `K₃`, so every flat coefficient vector can be
corrected to an exact factor syzygy precisely when

`L S₃ = L K₃`.

This file proves the bridge from that finite product equality to the
essential restriction-surjectivity endpoint.  This equality is stronger
than the augmented relation-space image equality characterized in
`EssentialFlat33CubicRestrictionSurjectivity`; it is retained as a useful
clean sufficient criterion, not asserted to follow from the bare structural
hypotheses. -/

/-- Fixed-data degree-six persistence: restricting coefficient cubics from
all of `S₃` to the apolar kernel does not shrink the factor-product space. -/
def HasEssentialFlat33CubicKernelPersistence
    (B : DotForm) (p : Poly) {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) : Prop :=
  submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (leftApolarKernel (residualFunctional B p u) 3 3) =
    submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (⊤ : Submodule ℝ (Form 3))

/-- The product equality is exactly strong enough to cancel every
degree-six factor product using coefficient cubics invisible to flat
restriction. -/
theorem flatCubicDegreeSixCorrection_of_cubicKernelPersistence
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (hpersist : HasEssentialFlat33CubicKernelPersistence B p hu) :
    HasFlatCubicDegreeSixCorrection hflat u hu := by
  unfold HasFlatCubicDegreeSixCorrection
  rw [map_rankOneCoefficientKernel_eq_product hflat u hu,
    ker_flatRhoThree hflat, hpersist]
  rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
  simp only [Submodule.pi_top, Submodule.map_top]
  exact le_rfl

/-- Hence the finite product equality implies the augmented fixed-degree
restriction-surjectivity statement used by the local-socle construction. -/
theorem essentialFlat33CubicRestrictionSurjectivity_of_cubicKernelPersistence
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hpersist : HasEssentialFlat33CubicKernelPersistence B p hu) :
    HasEssentialFlat33CubicRestrictionSurjectivity hu ell hflat a s := by
  have hcorrect : HasFlatCubicDegreeSixCorrection hflat u hu :=
    flatCubicDegreeSixCorrection_of_cubicKernelPersistence
      hu ell hflat hpersist
  have htop : flatCubicSyzygyClassSpace hflat u hu = ⊤ :=
    (flatCubicSyzygyClassSpace_eq_top_iff_degreeSixCorrection
      hu ell hflat).2 hcorrect
  intro k _hk
  rw [htop]
  trivial

/-- Rank-level form of the stronger cubic-kernel persistence criterion. -/
def HasGcdFreeRankThreeEssentialCubicKernelPersistence : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (_hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (_h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3),
      HasEssentialFlat33CubicKernelPersistence B p hu

/-- The product-space persistence theorem supplies the exact rank-level
restriction-surjectivity hypothesis of the essential branch. -/
theorem hasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity_of_cubicKernelPersistence
    (hpersist : HasGcdFreeRankThreeEssentialCubicKernelPersistence) :
    HasGcdFreeRankThreeEssentialCubicRestrictionSurjectivity := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s _ha _hs
  exact
    essentialFlat33CubicRestrictionSurjectivity_of_cubicKernelPersistence
      hu ell hflat a s
      (hpersist B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3)

end TernarySextic
