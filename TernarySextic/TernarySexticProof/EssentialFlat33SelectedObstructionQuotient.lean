import TernarySextic.TernarySexticProof.EssentialFlat33SocleSelectedKernelSquare

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The three selected degree-six obstruction classes

For each fixed `(m, sigma, j)` selected by the blueprint, Hilbert--Burch
exactness produces a cubic coefficient lift whose product lies in `K₃²`.
Its class in `S₆ / (L K₃)` is independent of every choice of coefficient
lift: two lifts differ by a vector in `ker rho₃`, whose factor product lies
in `L K₃`.  Thus the remaining regularity theorem is exactly the vanishing
of three explicit vectors in this finite-dimensional quotient.
-/

open scoped BigOperators

/-- The degree-six target quotient by products of a factor cubic and a
cubic vanishing on the flat length-three scheme. -/
abbrev EssentialFlat33SelectedFactorKernelQuotient
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell) :=
  Form 6 ⧸ submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))

/-- Existence of the fixed Hilbert--Burch coefficient lift for one selected
socle section. -/
theorem exists_essentialFlat33_fixedSelectedKernelSquareCoefficientLift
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
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (j : Fin 3) :
    ∃ c : Fin 5 → Form 3,
      let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
      flatRhoThreeVector hflat c = (fun i ↦
        flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
          essentialFlat33AugmentedFactorPart (sigma • z) i) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) := by
  let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
  have hzLocal := essentialFlat33SelectedLocalAugmentedRelation_visible
    hflat a s m
  have hsigmaZ : sigma • z ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    smul_mem_ker_of_map_values_mem_ideal_annihilator
      (essentialFlat33AugmentedFlatRelationMap hflat a s)
      m.asIdeal sigma hsigmaSocle z hzLocal.1
  let r := flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j
  have hrSigmaZ : r • (sigma • z) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
        r hsigmaZ
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 ell hflat a ha s hs (r • (sigma • z)) hrSigmaZ
  refine ⟨c, ?_, hcSquare⟩
  rw [hcRho]
  funext i
  rfl

/-- A fixed choice of the Hilbert--Burch lift for the selected section. -/
def essentialFlat33FixedSelectedKernelSquareCoefficientLift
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
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (j : Fin 3) : Fin 5 → Form 3 :=
  Classical.choose
    (exists_essentialFlat33_fixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j)

theorem essentialFlat33FixedSelectedKernelSquareCoefficientLift_spec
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
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (j : Fin 3) :
    let c := essentialFlat33FixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    let z := essentialFlat33SelectedLocalAugmentedRelation hflat a s m
    flatRhoThreeVector hflat c = (fun i ↦
      flatOperatorAlgebraFinBasisOfHilbertValue hflat h2 j *
        essentialFlat33AugmentedFactorPart (sigma • z) i) ∧
    indexedFormMulMap (admissiblePointCubics u hu) c ∈
      submoduleProduct
        (LinearMap.ker (flatRhoThree hflat))
        (LinearMap.ker (flatRhoThree hflat)) :=
  Classical.choose_spec
    (exists_essentialFlat33_fixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j)

/-- Products of any two coefficient lifts of the same flat vector have the
same class modulo `L K₃`. -/
theorem essentialFlat33_factorProduct_quotient_eq_of_same_flatRho
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (c d : Fin 5 → Form 3)
    (hcd : flatRhoThreeVector hflat c = flatRhoThreeVector hflat d) :
    (Submodule.mkQ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))
      (indexedFormMulMap (admissiblePointCubics u hu) c)) =
    Submodule.mkQ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)))
      (indexedFormMulMap (admissiblePointCubics u hu) d) := by
  apply (Submodule.Quotient.eq _).2
  rw [← map_sub]
  rw [← map_rankOneCoefficientKernel_eq_product hflat u hu]
  refine ⟨c - d, ?_, rfl⟩
  change flatRhoThreeVector hflat (c - d) = 0
  rw [map_sub, hcd, sub_self]

/-- The intrinsic obstruction class of one selected section. -/
def essentialFlat33SelectedFactorProductObstruction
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
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (j : Fin 3) : EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  Submodule.mkQ _
    (indexedFormMulMap (admissiblePointCubics u hu)
      (essentialFlat33FixedSelectedKernelSquareCoefficientLift
        hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j))

/-- The span of the three selected obstruction classes. -/
def essentialFlat33SelectedFactorProductObstructionSpace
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
    Submodule ℝ (EssentialFlat33SelectedFactorKernelQuotient hu ell hflat) :=
  Submodule.span ℝ (Set.range fun j : Fin 3 ↦
    essentialFlat33SelectedFactorProductObstruction
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j)

/-- There are only three selected obstruction vectors, so the remaining
quotient obstruction has dimension at most three. -/
theorem essentialFlat33SelectedFactorProductObstructionSpace_finrank_le_three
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
    Module.finrank ℝ
      (essentialFlat33SelectedFactorProductObstructionSpace
        hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle) ≤ 3 := by
  unfold essentialFlat33SelectedFactorProductObstructionSpace
  simpa using
    (finrank_range_le_card (R := ℝ)
      (b := fun j : Fin 3 ↦
        essentialFlat33SelectedFactorProductObstruction
          hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j))

/-- The selected `K₃² → L K₃` upgrade is equivalent to vanishing of the
explicit three-dimensional obstruction space in the quotient. -/
theorem essentialFlat33_selectedKernelSquareUpgrade_iff_obstructionFinrankZero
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
      (residualFunctional B p u) h2 s) :
    HasEssentialFlat33SelectedKernelSquareToFactorKernel
        hu ell hflat h2 a s ↔
      ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
        (sigma : FlatOperatorAlgebra hflat),
        sigma ≠ 0 → ∀ hsigmaSocle : sigma ∈ m.asIdeal.annihilator,
          Module.finrank ℝ
            (essentialFlat33SelectedFactorProductObstructionSpace
              hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle) = 0 := by
  constructor
  · intro hupgrade m sigma hsigma hsigmaSocle
    apply Submodule.finrank_eq_zero.mpr
    apply le_bot_iff.mp
    unfold essentialFlat33SelectedFactorProductObstructionSpace
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let c := essentialFlat33FixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    have hcSpec := essentialFlat33FixedSelectedKernelSquareCoefficientLift_spec
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    exact hupgrade m sigma hsigma hsigmaSocle j c hcSpec.1 hcSpec.2
  · intro hzero m sigma hsigma hsigmaSocle j c
    dsimp only
    intro hcRho hcSquare
    let d := essentialFlat33FixedSelectedKernelSquareCoefficientLift
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    have hdSpec := essentialFlat33FixedSelectedKernelSquareCoefficientLift_spec
      hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j
    have hspaceBot : essentialFlat33SelectedFactorProductObstructionSpace
        hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle = ⊥ :=
      Submodule.finrank_eq_zero.mp (hzero m sigma hsigma hsigmaSocle)
    have hdZero : essentialFlat33SelectedFactorProductObstruction
        hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j = 0 := by
      have hmem : essentialFlat33SelectedFactorProductObstruction
          hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle j ∈
          essentialFlat33SelectedFactorProductObstructionSpace
            hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle :=
        Submodule.subset_span (Set.mem_range_self j)
      rw [hspaceBot] at hmem
      exact hmem
    have hsame : flatRhoThreeVector hflat c =
        flatRhoThreeVector hflat d := hcRho.trans hdSpec.1.symm
    have hquot := essentialFlat33_factorProduct_quotient_eq_of_same_flatRho
      hu ell hflat c d hsame
    let J := submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))
    have hdZero' : J.mkQ
        (indexedFormMulMap (admissiblePointCubics u hu) d) = 0 := by
      simpa [J, d, essentialFlat33SelectedFactorProductObstruction] using
        hdZero
    have hcZero : J.mkQ
        (indexedFormMulMap (admissiblePointCubics u hu) c) = 0 := by
      exact hquot.trans hdZero'
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (by simpa [J, Submodule.mkQ_apply] using hcZero)

/-- Rank-level finite-dimensional form of the sole remaining essential
regularity theorem. -/
def HasGcdFreeRankThreeEssentialSelectedObstructionFinrankZero : Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    ∀ (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
      (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (_h3 : apolarHilbertValue (residualFunctional B p u) 3 3 = 3)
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
      (sigma : FlatOperatorAlgebra hflat),
      sigma ≠ 0 → ∀ hsigmaSocle : sigma ∈ m.asIdeal.annihilator,
        Module.finrank ℝ
          (essentialFlat33SelectedFactorProductObstructionSpace
            hu h1 h2 ell hflat a ha s hs m sigma hsigmaSocle) = 0

theorem hasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel_of_obstructionFinrankZero
    (hzero : HasGcdFreeRankThreeEssentialSelectedObstructionFinrankZero) :
    HasGcdFreeRankThreeEssentialSelectedKernelSquareToFactorKernel := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3 a s ha hs
  apply (essentialFlat33_selectedKernelSquareUpgrade_iff_obstructionFinrankZero
    hu h1 h2 ell hflat a ha s hs).mpr
  intro m sigma hsigma hsigmaSocle
  exact hzero B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 h3
    a s ha hs m sigma hsigma hsigmaSocle

end TernarySextic
