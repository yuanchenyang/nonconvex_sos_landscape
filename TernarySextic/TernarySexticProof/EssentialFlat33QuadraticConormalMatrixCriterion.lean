import TernarySextic.TernarySexticProof.EssentialFlat33OneQuadraticConormalObstruction
import TernarySextic.TernarySexticProof.BinaryFlat33SocleSelectedCofactorProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # Pointwise matrix criterion for one quadratic conormal lift

The relevant object at a maximal residue is not the full augmented-row
cokernel.  It is the restriction to the exact polynomial kernel of the map
which remembers the five factor coefficients modulo that maximal ideal.
One visible exact quadratic relation exists precisely when this small map
has positive rank.
-/

/-- From the exact augmented quadratic kernel to its five factor
coefficients at one residue. -/
def essentialFlat33QuadraticKernelFactorResidueMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    LinearMap.ker (essentialFlat33AugmentedQuadraticRowMap a s) →ₗ[ℝ]
      (Fin 5 → FlatOperatorAlgebra hflat ⧸
        maximalIdealRealSubmodule m) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact {
    toFun := fun x ↦ flatQuadraticMaximalRealQuotientVectorMap m x.1.1
    map_add' := by
      intro x y
      exact map_add (flatQuadraticMaximalRealQuotientVectorMap m) x.1.1 y.1.1
    map_smul' := by
      intro r x
      exact map_smul (flatQuadraticMaximalRealQuotientVectorMap m) r x.1.1 }

@[simp] theorem essentialFlat33QuadraticKernelFactorResidueMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (x : LinearMap.ker (essentialFlat33AugmentedQuadraticRowMap a s))
    (i : Fin 5) :
    essentialFlat33QuadraticKernelFactorResidueMap a s m x i =
      Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat (x.1.1 i)) := rfl

/-- Exact pointwise criterion: visibility is positive rank of the factor
residue map on the exact augmented quadratic kernel. -/
theorem visibleAugmentedQuadraticKernel_iff_factorResidueMap_finrank_pos
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33VisibleAugmentedQuadraticKernel
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        0 < Module.finrank ℝ
          (LinearMap.range
            (essentialFlat33QuadraticKernelFactorResidueMap a s m)) := by
  constructor
  · intro hvis m
    obtain ⟨f, g, hrow, hfvis⟩ := hvis m
    let x : LinearMap.ker
        (essentialFlat33AugmentedQuadraticRowMap a s) :=
      ⟨(f, g), by
        rw [LinearMap.mem_ker]
        exact hrow⟩
    have hxne : essentialFlat33QuadraticKernelFactorResidueMap a s m x ≠ 0 := by
      intro hxzero
      apply hfvis
      funext i
      apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr
      have hi := congrFun hxzero i
      change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat (f i)) = 0 at hi
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
      exact hi
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨essentialFlat33QuadraticKernelFactorResidueMap a s m x,
      ⟨x, rfl⟩⟩, by
        intro hzero
        apply hxne
        exact congrArg Subtype.val hzero⟩
  · intro hpos m
    obtain ⟨y, hyne⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (hpos m)
    obtain ⟨x, hx⟩ := y.2
    refine ⟨x.1.1, x.1.2, ?_, ?_⟩
    · exact LinearMap.mem_ker.mp x.2
    · intro hzero
      apply hyne
      apply Subtype.ext
      rw [← hx]
      funext i
      change Submodule.mkQ (maximalIdealRealSubmodule m)
        (flatRhoTwo hflat (x.1.1 i)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hi := congrFun hzero i
      exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hi

/-- Combining the two existing equivalences identifies the one-conormal
lift with the positive-rank pointwise matrix criterion. -/
theorem oneQuadraticConormalLift_iff_factorResidueMap_finrank_pos
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    HasEssentialFlat33OneQuadraticConormalLift
        (hflat := hflat) a s ↔
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        0 < Module.finrank ℝ
          (LinearMap.range
            (essentialFlat33QuadraticKernelFactorResidueMap a s m)) := by
  rw [oneQuadraticConormalLift_iff_visibleAugmentedQuadraticKernel]
  exact visibleAugmentedQuadraticKernel_iff_factorResidueMap_finrank_pos a s

/-- At one maximal component, the exact kernel-containment obstruction is
literally rank zero of the restricted five-factor residue matrix. -/
theorem oneQuadraticConormalObstructionAt_iff_factorResidueMap_finrank_zero
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    EssentialFlat33OneQuadraticConormalObstructionAt a s m ↔
      Module.finrank ℝ
        (LinearMap.range
          (essentialFlat33QuadraticKernelFactorResidueMap a s m)) = 0 := by
  constructor
  · intro hbad
    apply Submodule.finrank_eq_zero.mpr
    apply le_bot_iff.mp
    rintro y ⟨x, rfl⟩
    apply (show essentialFlat33QuadraticKernelFactorResidueMap a s m x = 0
      from ?_)
    funext i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoTwo hflat (x.1.1 i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hresidue := hbad x.1.1 x.1.2 (LinearMap.mem_ker.mp x.2)
    have hi := congrFun hresidue i
    exact (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp hi
  · intro hzero f g hrow
    have hrangeBot : LinearMap.range
        (essentialFlat33QuadraticKernelFactorResidueMap a s m) = ⊥ :=
      Submodule.finrank_eq_zero.mp hzero
    let x : LinearMap.ker
        (essentialFlat33AugmentedQuadraticRowMap a s) :=
      ⟨(f, g), by
        rw [LinearMap.mem_ker]
        exact hrow⟩
    have hxzero : essentialFlat33QuadraticKernelFactorResidueMap a s m x = 0 := by
      have hxmem : essentialFlat33QuadraticKernelFactorResidueMap a s m x ∈
          LinearMap.range
            (essentialFlat33QuadraticKernelFactorResidueMap a s m) :=
        ⟨x, rfl⟩
      rw [hrangeBot] at hxmem
      exact hxmem
    funext i
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mpr
    have hi := congrFun hxzero i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoTwo hflat (f i)) = 0 at hi
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
    exact hi

/-- Rank-level form of the strictly pointwise finite matrix criterion,
restricted to genuine essential Hilbert--Burch presentations. -/
def HasGcdFreeRankThreeEssentialQuadraticConormalFactorResidueRankPositive :
    Prop :=
  ∀ (B : DotForm) (p : Poly) (u : RankFiveVec),
    ∀ (hu : IsAdmissiblePoint u),
    IsFOCP B p u →
    LinearIndependent ℝ u →
    ¬ FactorCubicsHaveCommonLinearFactor u →
    Module.finrank ℝ
        (LinearMap.range (catalecticantMap B p u)) = 3 →
    apolarHilbertValue (residualFunctional B p u) 1 5 = 3 →
    ∀ (ell : Form 1)
      (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
      (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
      (a : Fin 5 → Fin 3 → Form 1)
      (s : Fin 2 → Fin 3 → Form 1),
      (∀ t : Fin 5,
        admissiblePointCubics u hu t =
          ∑ j : Fin 3, formMul
            (degreeTwoApolarQuadrics33
              (residualFunctional B p u) h2 j) (a t j)) →
      (∀ k : Fin 2,
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (s k j) = 0) →
      ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
        0 < Module.finrank ℝ
          (LinearMap.range
            (essentialFlat33QuadraticKernelFactorResidueMap a s m))

theorem hasGcdFreeRankThreeEssentialOneQuadraticConormalLift_of_factorResidueRankPositive
    (hpositive :
      HasGcdFreeRankThreeEssentialQuadraticConormalFactorResidueRankPositive) :
    HasGcdFreeRankThreeEssentialOneQuadraticConormalLift := by
  intro B p u hu hfocp hli hgcdFree hrank h1 ell hflat h2 a s ha hs
  apply (oneQuadraticConormalLift_iff_factorResidueMap_finrank_pos
    a s).mpr
  exact hpositive B p u hu hfocp hli hgcdFree hrank h1
    ell hflat h2 a s ha hs

/-- Split-free binary selected regularity plus the pointwise essential
quadratic matrix criterion close residual rank three. -/
theorem gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialQuadraticFactorResidueRankPositive
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialQuadraticConormalFactorResidueRankPositive) :
    HasGcdFreeRankFlatInterpolationTheorem 3 := by
  intro B p u hsymm _hpos _hp hu hsocp hli hgcdFree hrank
  obtain ⟨h2, h3⟩ :=
    residual_flat_hilbert_pair_33_of_rank_three_unconditional hrank
  obtain ⟨ell, hflat⟩ :=
    exists_residual_flatLefschetzForm_of_rank_three_unconditional hrank
  have hessentialLift : HasGcdFreeRankThreeEssentialOneQuadraticConormalLift :=
    hasGcdFreeRankThreeEssentialOneQuadraticConormalLift_of_factorResidueRankPositive
      hessential
  have hnonzero :
      HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
    rcases
        residual_apolarHilbertValue_one_five_eq_two_or_three_of_rank_gt_one
          (B := B) (p := p) (u := u) (by omega) with h1 | h1
    · apply
        (binaryFlat33_oneLocalCubicFinBasisLifts_iff_nonzeroResidues
          hu ell hflat h2).mp
      exact
        binaryFlat33_oneLocalCubicFinBasisLifts_of_gcdFreeSocleSelectedProductUpgrade
          hbinary hsymm hu hsocp hli hgcdFree hrank h1 h2 h3 ell hflat
    · exact
        hasGcdFreeRankThreeEssentialNonzeroUniversalResidues_of_oneConormalLift
          hessentialLift B p u hu hsocp.1 hli hgcdFree hrank h1 ell hflat
  have hnonisotropic :
      HasNonisotropicUniversalFlatCubicSyzygyResidues hu ell hflat :=
    hasNonisotropicUniversalFlatCubicSyzygyResidues_of_nonzero
      hsymm hu hsocp ell hflat hnonzero
  exact ⟨ell, hflat, ⟨
    flatSyzygyInterpolationData_of_universalResidues
      hu ell hflat hnonisotropic⟩⟩

theorem gcdFreeRankResolution_three_of_binarySocleSelectedProductUpgrade_and_essentialQuadraticFactorResidueRankPositive
    (hbinary :
      HasGcdFreeRankThreeBinarySocleSelectedCofactorProductUpgrade)
    (hessential :
      HasGcdFreeRankThreeEssentialQuadraticConormalFactorResidueRankPositive) :
    HasGcdFreeRankResolutionTheorem 3 :=
  gcdFreeRankResolution_of_flatInterpolation
    (gcdFreeRankFlatInterpolation_three_of_binarySocleSelectedProductUpgrade_and_essentialQuadraticFactorResidueRankPositive
      hbinary hessential)

end TernarySextic
