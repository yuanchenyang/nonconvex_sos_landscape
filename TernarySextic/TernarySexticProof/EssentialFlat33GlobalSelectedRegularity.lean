import TernarySextic.TernarySexticProof.SelectedDegreeSixPersistenceProof

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The exact finite-dimensional selected regularity target

Blueprint Lemma 3.2 lifts a socle-supported relation on the length-three
scheme to an honest cubic-coefficient syzygy.  The fixed-degree shadow of
that assertion is not an ambient saturation identity.  It says precisely
that the three selected flat coefficient vectors belong to the image of
honest cubic syzygies under `flatRhoThreeVector`.

This file packages their span and proves that its inclusion in
`flatCubicSyzygyClassSpace` is equivalent to the selected degree-six
persistence statement.  It therefore isolates the global input still
missing from the local Hilbert--Burch and quotient-Koszul calculations,
without asserting the false identity `(L * S₃) ∩ K₃² = L * K₃`.
-/

/-- The real span of the three flat coefficient vectors selected at one
maximal socle.  These are exactly the restrictions prescribed in blueprint
Lemma 3.2 after choosing the fixed visible augmented relation. -/
def essentialFlat33SelectedFlatTargetSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
  Submodule.span ℝ (Set.range fun j : Fin 3 ↦ fun i : Fin 5 ↦
    flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
      essentialFlat33AugmentedFactorPart (sigma • z) i)

/-- The global regularity target really is a space of at most three tests;
no assertion about the whole ambient intersection is hidden here. -/
theorem essentialFlat33SelectedFlatTargetSpace_finrank_le_three
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) :
    Module.finrank ℝ
      (essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma) ≤ 3 := by
  unfold essentialFlat33SelectedFlatTargetSpace
  dsimp only
  simpa using
    (finrank_range_le_card (R := ℝ)
      (b := fun j : Fin 3 ↦ fun i : Fin 5 ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          essentialFlat33AugmentedFactorPart
            (sigma • essentialFlat33SelectedLocalAugmentedRelation
              hflat a s m) i))

/-- Pointwise selected degree-six persistence is exactly the assertion that
the three prescribed flat targets have honest cubic-syzygy lifts.  The
forward direction uses the unconditional Hilbert--Burch construction of a
lift whose product lies in `K₃²`; the reverse direction uses only the
honest lift and is independent of any ambient saturation statement. -/
theorem essentialFlat33_selectedDegreeSixPersistenceAt_iff_targetSpace_le_classSpace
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
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    HasEssentialFlat33SelectedDegreeSixPersistenceAt
        hu ell hflat h2 a s m sigma ↔
      essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
        flatCubicSyzygyClassSpace hflat u hu := by
  constructor
  · intro hpersist
    unfold essentialFlat33SelectedFlatTargetSpace
    dsimp only
    rw [Submodule.span_le]
    intro d hd
    obtain ⟨j, rfl⟩ := hd
    let c := essentialFlat33FixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    have hcSpec := essentialFlat33FixedSelectedKernelSquareCoefficientLift_spec
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    have hcLanding := hpersist j c hcSpec.1 hcSpec.2
    exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
      hu ell hflat _ c hcSpec.1).mpr hcLanding
  · intro htarget j c
    dsimp only
    intro hcRho _hcSquare
    have hdTarget : (fun i : Fin 5 ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          essentialFlat33AugmentedFactorPart
            (sigma • essentialFlat33SelectedLocalAugmentedRelation
              hflat a s m) i) ∈
        essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma := by
      unfold essentialFlat33SelectedFlatTargetSpace
      dsimp only
      exact Submodule.subset_span (Set.mem_range_self j)
    have hclass := htarget hdTarget
    exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
      hu ell hflat _ c hcRho).mp hclass

/-- Equivalently, intersecting the finite-dimensional selected target space
with the honest restriction image loses none of that target space. -/
theorem essentialFlat33_selectedDegreeSixPersistenceAt_iff_inf_eq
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
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    HasEssentialFlat33SelectedDegreeSixPersistenceAt
        hu ell hflat h2 a s m sigma ↔
      essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ⊓
          flatCubicSyzygyClassSpace hflat u hu =
        essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma := by
  rw [essentialFlat33_selectedDegreeSixPersistenceAt_iff_targetSpace_le_classSpace
    hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle]
  let U := essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma
  let V := flatCubicSyzygyClassSpace hflat u hu
  change U ≤ V ↔ U ⊓ V = U
  exact inf_eq_left.symm

/-- The target-space formulation and the quotient-obstruction formulation
are the same finite-dimensional statement.  Thus proving global restriction
for these three targets kills exactly, and only, the obstruction space
already isolated in `EssentialFlat33SelectedObstructionQuotient`. -/
theorem essentialFlat33_targetSpace_le_classSpace_iff_obstructionFinrankZero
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
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
        flatCubicSyzygyClassSpace hflat u hu ↔
      Module.finrank ℝ
        (essentialFlat33SelectedFactorProductObstructionSpace
          hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle) = 0 := by
  exact
    (essentialFlat33_selectedDegreeSixPersistenceAt_iff_targetSpace_le_classSpace
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle).symm.trans
    (essentialFlat33_selectedDegreeSixPersistenceAt_iff_obstructionFinrankZero
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle)

/-- Rank-level form of the actual global selected-regularity assertion.
It asks only that the three socle-selected targets lie in the restriction
image of honest cubic syzygies. -/
def HasGcdFreeRankThreeEssentialGlobalSelectedRegularity : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (_h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
      (ell : Form 1)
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
      HasHilbertBurchMinors33
          (residualFunctional B p u) h2 s →
      ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
        (sigma : FlatOperatorAlgebra hflat),
        sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
          essentialFlat33SelectedFlatTargetSpace hflat h2 a s m sigma ≤
            flatCubicSyzygyClassSpace hflat u hu

/-- The exact global selected-regularity statement implies the previously
isolated selected `K₃² → L K₃` rank-level endpoint. -/
theorem hasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel_of_globalSelectedRegularity
    (hregular : HasGcdFreeRankThreeEssentialGlobalSelectedRegularity) :
    HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
    m sigma hsigma hsigmaSocle
  apply
    (essentialFlat33_selectedDegreeSixPersistenceAt_iff_targetSpace_le_classSpace
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle).mpr
  exact hregular B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    a s ha hs m sigma hsigma hsigmaSocle

end TernarySextic
