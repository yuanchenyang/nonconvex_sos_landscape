import TernarySextic.TernarySexticProof.EssentialFlat33RankOneMixedComponents
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeSocleLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Pointwise degree-six socle landing

Hilbert--Burch exactness gives more than an arbitrary lift of a local
socle relation: it gives a cubic coefficient lift whose degree-six factor
product lies in `K₃²`.  This file combines that construction with the exact
real and nonreal landing criteria.  The resulting statements identify the
last persistence assertion as membership of one (respectively two linked)
explicit products in `L K₃`; they do not replace it by the false ambient
inclusion `K₃² ≤ L K₃`.
-/

/-- Unconditional pointwise Hilbert--Burch output.  A visible local
conormal relation can be chosen so that its nonzero socle-localized factor
vector has a cubic lift with degree-six product in `K₃²`. -/
theorem exists_visible_socleFactorLift_product_mem_cubicKernelSquare
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator) :
    ∃ (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
        (c : Fin 5 → Form 3),
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
      flatRhoThreeVector hflat c =
        essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) := by
  obtain ⟨z, hzVisible⟩ :=
    exists_visible_essentialFlat33LocalAugmentedRelation hflat a s m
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
  obtain ⟨c, hcRho, hcSquare⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 L hflat a ha s hs (sigma • z.1) hsigmaKernel
  refine ⟨z, c, hzVisible, ?_, hcRho, hcSquare⟩
  simpa [essentialFlat33AugmentedFactorPart, leftMulVector,
    Pi.smul_apply, smul_eq_mul] using hsigmaFactor

/-- The one selected degree-six product lies in `L K₃` exactly when its
flat coefficient vector is an honest cubic-syzygy class. -/
theorem selected_socleFactor_honest_iff_degreeSix_factorKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (c : Fin 5 → Form 3)
    (hc : flatRhoThreeVector hflat c = d) :
    d ∈ flatCubicSyzygyClassSpace hflat u hu ↔
      indexedFormMulMap (admissiblePointCubics u hu) c ∈
        submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoThree hflat)) := by
  rw [← hc]
  exact flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
    hu L hflat c

/-- Membership in `L K₃` produces the correction tuple explicitly: `k`
has zero flat restriction and the same factor product as `c`, so `c-k` is
the required honest cubic syzygy without changing the prescribed flat
coefficient vector. -/
theorem exists_explicit_cubicCoefficientCorrection_of_degreeSix_landing
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (c : Fin 5 → Form 3)
    (hcLanding : indexedFormMulMap (admissiblePointCubics u hu) c ∈
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))) :
    ∃ k : Fin 5 → Form 3,
      flatRhoThreeVector hflat k = 0 ∧
      indexedFormMulMap (admissiblePointCubics u hu) k =
        indexedFormMulMap (admissiblePointCubics u hu) c ∧
      c - k ∈ LinearMap.ker
        (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
      flatRhoThreeVector hflat (c - k) =
        flatRhoThreeVector hflat c := by
  have hclass : flatRhoThreeVector hflat c ∈
      flatCubicSyzygyClassSpace hflat u hu :=
    (flatRhoThreeVector_mem_cubicSyzygyClassSpace_iff_product_mem_factorKernel
      hu L hflat c).mpr hcLanding
  obtain ⟨f, hfKernel, hfRho⟩ := hclass
  refine ⟨c - f, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, hfRho, sub_self]
  · rw [map_sub, LinearMap.mem_ker.mp hfKernel, sub_zero]
  · apply LinearMap.mem_ker.mpr
    have hk : c - (c - f) = f := by abel
    rw [hk]
    exact LinearMap.mem_ker.mp hfKernel
  · have hk : c - (c - f) = f := by abel
    rw [hk, hfRho]

/-- Exact real-component persistence criterion.  Hilbert--Burch supplies
the displayed `K₃²` membership unconditionally; hence the sole remaining
condition is the final membership of that same product in `L K₃`. -/
theorem essentialFlat33_realSocle_good_iff_pointwise_degreeSix_landing
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ↔
      ∃ (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
          (c : Fin 5 → Form 3),
        z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
        essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
        flatRhoThreeVector hflat c =
          essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (LinearMap.ker (flatRhoThree hflat))
            (LinearMap.ker (flatRhoThree hflat)) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat)) := by
  constructor
  · intro hgood
    obtain ⟨z, hzVisible, hzClass⟩ :=
      (essentialFlat33_realSocle_good_iff_one_honest_landing
        hu L hflat h2 a s m sigma hsigmaSocle hreal).mp hgood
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
    obtain ⟨c, hcRho, hcSquare⟩ :=
      exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
        hu h1 h2 L hflat a ha s hs (sigma • z.1) hsigmaKernel
    have hzResidue : maximalResidueVector m
        (essentialFlat33AugmentedFactorPart z.1) ≠ 0 := by
      intro hzero
      apply hzVisible
      exact (mem_invisibleLocalAugmentedRelationSpace_iff
        hflat a s m z.1).mpr ⟨z.2, hzero⟩
    have hsigmaFactor : essentialFlat33AugmentedFactorPart
        (sigma • z.1) ≠ 0 := by
      have hmul := leftMulVector_ne_zero_of_maximalResidue_ne_zero
        m sigma hsigma hsigmaSocle
          (essentialFlat33AugmentedFactorPart z.1) hzResidue
      simpa [essentialFlat33AugmentedFactorPart, leftMulVector,
        Pi.smul_apply, smul_eq_mul] using hmul
    refine ⟨z, c, hzVisible, hsigmaFactor, hcRho, hcSquare, ?_⟩
    exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
      hu L hflat _ c hcRho).mp hzClass
  · rintro ⟨z, c, hzVisible, _hzNe, hcRho, _hcSquare, hcLanding⟩
    apply (essentialFlat33_realSocle_good_iff_one_honest_landing
      hu L hflat h2 a s m sigma hsigmaSocle hreal).mpr
    refine ⟨z, hzVisible, ?_⟩
    exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
      hu L hflat _ c hcRho).mpr hcLanding

/-- Unconditional real-component dichotomy.  Either the desired visible
good relation already exists, or the Hilbert--Burch construction exhibits a
specific nonzero selected product in `K₃² \ L K₃`.  Thus any further proof
must rule out precisely this displayed witness, rather than an ambient
saturation failure. -/
theorem essentialFlat33_realSocle_good_or_explicit_persistenceObstruction
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ∨
      ∃ (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
          (c : Fin 5 → Form 3),
        z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
        essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
        flatRhoThreeVector hflat c =
          essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∈
          submoduleProduct
            (LinearMap.ker (flatRhoThree hflat))
            (LinearMap.ker (flatRhoThree hflat)) ∧
        indexedFormMulMap (admissiblePointCubics u hu) c ∉
          submoduleProduct
            (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
            (LinearMap.ker (flatRhoThree hflat)) := by
  by_cases hgood : ¬ essentialFlat33GoodSocleLocalRelationSpace
      hu L hflat h2 a s m sigma ≤
    essentialFlat33InvisibleLocalRelationPart hflat a s m
  · exact Or.inl hgood
  · right
    obtain ⟨z, c, hzVisible, hzNe, hcRho, hcSquare⟩ :=
      exists_visible_socleFactorLift_product_mem_cubicKernelSquare
        hu h1 h2 L hflat a ha s hs m sigma hsigma hsigmaSocle
    refine ⟨z, c, hzVisible, hzNe, hcRho, hcSquare, ?_⟩
    intro hcLanding
    apply hgood
    apply (essentialFlat33_realSocle_good_iff_one_honest_landing
      hu L hflat h2 a s m sigma hsigmaSocle hreal).mpr
    refine ⟨z, hzVisible, ?_⟩
    exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
      hu L hflat _ c hcRho).mpr hcLanding

/-! ## The linked pair over a nonreal residue -/

/-- Explicit degree-six landing data for the two real classes required at
a nonreal residue.  Both products are produced in `K₃²`; honest persistence
asks that both lie in `L K₃`. -/
def HasEssentialFlat33NonrealPointwiseDegreeSixLandingAt
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma eta : FlatOperatorAlgebra hflat) : Prop :=
  ∃ (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
      (c₀ c₁ : Fin 5 → Form 3),
    z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
    essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
    flatRhoThreeVector hflat c₀ =
      essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
    flatRhoThreeVector hflat c₁ = (fun i ↦ eta *
      essentialFlat33AugmentedFactorPart (sigma • z.1) i) ∧
    indexedFormMulMap (admissiblePointCubics u hu) c₀ ∈
      submoduleProduct
        (LinearMap.ker (flatRhoThree hflat))
        (LinearMap.ker (flatRhoThree hflat)) ∧
    indexedFormMulMap (admissiblePointCubics u hu) c₁ ∈
      submoduleProduct
        (LinearMap.ker (flatRhoThree hflat))
        (LinearMap.ker (flatRhoThree hflat)) ∧
    indexedFormMulMap (admissiblePointCubics u hu) c₀ ∈
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat)) ∧
    indexedFormMulMap (admissiblePointCubics u hu) c₁ ∈
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoThree hflat))

/-- The two linked `K₃²` lifts needed at a nonreal residue exist
unconditionally from Hilbert--Burch exactness. -/
theorem exists_nonreal_linked_socleFactorLifts_product_mem_cubicKernelSquare
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    ∃ (eta : FlatOperatorAlgebra hflat)
        (z : essentialFlat33LocalAugmentedRelationSpace hflat a s m)
        (c₀ c₁ : Fin 5 → Form 3),
      @HasTwoCoordinateRealResidue
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat) m eta ∧
      z ∉ essentialFlat33InvisibleLocalRelationPart hflat a s m ∧
      essentialFlat33AugmentedFactorPart (sigma • z.1) ≠ 0 ∧
      flatRhoThreeVector hflat c₀ =
        essentialFlat33AugmentedFactorPart (sigma • z.1) ∧
      flatRhoThreeVector hflat c₁ = (fun i ↦ eta *
        essentialFlat33AugmentedFactorPart (sigma • z.1) i) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c₀ ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) ∧
      indexedFormMulMap (admissiblePointCubics u hu) c₁ ∈
        submoduleProduct
          (LinearMap.ker (flatRhoThree hflat))
          (LinearMap.ker (flatRhoThree hflat)) := by
  obtain ⟨eta, hetaCoords⟩ :=
    exists_twoCoordinateRealResidue_of_nonreal m hnonreal
  obtain ⟨z, hzVisible⟩ :=
    exists_visible_essentialFlat33LocalAugmentedRelation hflat a s m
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
  have hetaKernel : eta • (sigma • z.1) ∈ LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
    (LinearMap.ker
      (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
        eta hsigmaKernel
  obtain ⟨c₀, hc₀Rho, hc₀Square⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 L hflat a ha s hs (sigma • z.1) hsigmaKernel
  obtain ⟨c₁, hc₁Rho', hc₁Square⟩ :=
    exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
      hu h1 h2 L hflat a ha s hs (eta • (sigma • z.1)) hetaKernel
  have hc₁Rho : flatRhoThreeVector hflat c₁ = fun i ↦ eta *
      essentialFlat33AugmentedFactorPart (sigma • z.1) i := by
    rw [hc₁Rho']
    funext i
    rfl
  have hzResidue : maximalResidueVector m
      (essentialFlat33AugmentedFactorPart z.1) ≠ 0 := by
    intro hzero
    apply hzVisible
    exact (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m z.1).mpr ⟨z.2, hzero⟩
  have hsigmaFactor : essentialFlat33AugmentedFactorPart
      (sigma • z.1) ≠ 0 := by
    have hmul := leftMulVector_ne_zero_of_maximalResidue_ne_zero
      m sigma hsigma hsigmaSocle
        (essentialFlat33AugmentedFactorPart z.1) hzResidue
    simpa [essentialFlat33AugmentedFactorPart, leftMulVector,
      Pi.smul_apply, smul_eq_mul] using hmul
  exact ⟨eta, z, c₀, c₁, hetaCoords, hzVisible, hsigmaFactor,
    hc₀Rho, hc₁Rho, hc₀Square, hc₁Square⟩

/-- Exact nonreal persistence criterion.  The residue-coordinate element
`eta` exists automatically.  The only non-formalized regularity content is
the final `L K₃` membership of the two explicitly linked `K₃²` products. -/
theorem essentialFlat33_nonrealSocle_good_iff_pointwise_degreeSix_landings
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    (¬ essentialFlat33GoodSocleLocalRelationSpace
          hu L hflat h2 a s m sigma ≤
        essentialFlat33InvisibleLocalRelationPart hflat a s m) ↔
      ∃ eta : FlatOperatorAlgebra hflat,
        @HasTwoCoordinateRealResidue
          (FlatOperatorAlgebra hflat)
          (instCommRingFlatOperatorAlgebra hflat)
          (instAlgebraFlatOperatorAlgebra hflat) m eta ∧
        HasEssentialFlat33NonrealPointwiseDegreeSixLandingAt
          hu L hflat a s m sigma eta := by
  constructor
  · intro hgood
    obtain ⟨eta, hetaCoords, z, hzVisible, hzClass, hzEtaClass⟩ :=
      (essentialFlat33_nonrealSocle_good_iff_exists_two_honest_landings
        hu L hflat h2 a s m sigma hsigmaSocle hnonreal).mp hgood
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
    have hetaKernel : eta • (sigma • z.1) ∈ LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s) :=
      (LinearMap.ker
        (essentialFlat33AugmentedFlatRelationMap hflat a s)).smul_mem
          eta hsigmaKernel
    obtain ⟨c₀, hc₀Rho, hc₀Square⟩ :=
      exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
        hu h1 h2 L hflat a ha s hs (sigma • z.1) hsigmaKernel
    obtain ⟨c₁, hc₁Rho', hc₁Square⟩ :=
      exists_factorLift_product_mem_cubicKernelSquare_of_augmentedRelation
        hu h1 h2 L hflat a ha s hs (eta • (sigma • z.1)) hetaKernel
    have hc₁Rho : flatRhoThreeVector hflat c₁ = fun i ↦ eta *
        essentialFlat33AugmentedFactorPart (sigma • z.1) i := by
      rw [hc₁Rho']
      funext i
      rfl
    have hzResidue : maximalResidueVector m
        (essentialFlat33AugmentedFactorPart z.1) ≠ 0 := by
      intro hzero
      apply hzVisible
      exact (mem_invisibleLocalAugmentedRelationSpace_iff
        hflat a s m z.1).mpr ⟨z.2, hzero⟩
    have hsigmaFactor : essentialFlat33AugmentedFactorPart
        (sigma • z.1) ≠ 0 := by
      have hmul := leftMulVector_ne_zero_of_maximalResidue_ne_zero
        m sigma hsigma hsigmaSocle
          (essentialFlat33AugmentedFactorPart z.1) hzResidue
      simpa [essentialFlat33AugmentedFactorPart, leftMulVector,
        Pi.smul_apply, smul_eq_mul] using hmul
    have hc₀Landing :=
      (selected_socleFactor_honest_iff_degreeSix_factorKernel
        hu L hflat _ c₀ hc₀Rho).mp hzClass
    have hc₁Landing :=
      (selected_socleFactor_honest_iff_degreeSix_factorKernel
        hu L hflat _ c₁ hc₁Rho).mp hzEtaClass
    exact ⟨eta, hetaCoords, z, c₀, c₁, hzVisible, hsigmaFactor,
      hc₀Rho, hc₁Rho, hc₀Square, hc₁Square, hc₀Landing, hc₁Landing⟩
  · rintro ⟨eta, hetaCoords, z, c₀, c₁, hzVisible, _hzNe,
      hc₀Rho, hc₁Rho, _hc₀Square, _hc₁Square, hc₀Landing, hc₁Landing⟩
    apply (essentialFlat33_nonrealSocle_good_iff_exists_two_honest_landings
      hu L hflat h2 a s m sigma hsigmaSocle hnonreal).mpr
    refine ⟨eta, hetaCoords, z, hzVisible, ?_, ?_⟩
    · exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
        hu L hflat _ c₀ hc₀Rho).mpr hc₀Landing
    · exact (selected_socleFactor_honest_iff_degreeSix_factorKernel
        hu L hflat _ c₁ hc₁Rho).mpr hc₁Landing

end TernarySextic
