import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIPersistence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The canonical quartic defect map

At a nonzero scalar pivot, multiplication by `e^2` descends from the
quartic quotient by the four pivot minors to the degree-six quotient by
`L (I_Z)_3`.  This is the first literal factor in the desired CI obstruction
factorization. -/

/-- Multiplication by `e^2`, followed by the degree-six quotient map. -/
def binaryFlat33CanonicalPivotQuarticRawMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) :
    Form 4 →ₗ[ℝ]
      EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  J.mkQ.comp (formMulLeft (b := 4) (formMul e e))

/-- The pivot-minor quartic block is killed by the raw map, using only the
canonical cubic-kernel equality and the explicit fixed-block calculation. -/
theorem binaryFlat33PivotMinorQuarticBlock_le_ker_canonicalRawMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2)) ≤
      LinearMap.ker
        (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e) := by
  intro f hf
  rw [LinearMap.mem_ker]
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  have hmem : formMul (formMul e e) f ∈ J := by
    change formMul (formMul e e) f ∈ submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))
    rw [hK]
    exact binaryFlat33_eSq_pivotMinorQuartics_mem_factorCubicKernelProduct
      (admissiblePointCubics u hu) e g a c hdecomp f hf
  change J.mkQ ((formMulLeft (b := 4) (formMul e e)) f) = 0
  apply (Submodule.Quotient.mk_eq_zero J).mpr
  simpa only [formMulLeft_apply] using hmem

/-- The literal map from the quartic pivot-minor defect quotient to the
degree-six factor-kernel quotient. -/
def binaryFlat33CanonicalPivotQuarticDefectMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
      (⊤ : Submodule ℝ (Form 2))) →ₗ[ℝ]
      EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  (submoduleProduct (binaryFlat33PivotMinorSpace a c)
      (⊤ : Submodule ℝ (Form 2))).liftQ
    (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e)
    (binaryFlat33PivotMinorQuarticBlock_le_ker_canonicalRawMap
      hu ell hflat e g a c hdecomp hK)

@[simp] theorem binaryFlat33CanonicalPivotQuarticDefectMap_mkQ
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g)
    (f : Form 4) :
    binaryFlat33CanonicalPivotQuarticDefectMap
        hu ell hflat e g a c hdecomp hK
      ((submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2))).mkQ f) =
      binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e f := by
  rfl

/-- Its range has dimension at most two for an independent presentation
with nonzero last scalar pivot. -/
theorem finrank_range_binaryFlat33CanonicalPivotQuarticDefectMap_le_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    Module.finrank ℝ
        (LinearMap.range
          (binaryFlat33CanonicalPivotQuarticDefectMap
            hu ell hflat e g a c hdecomp hK)) ≤ 2 := by
  have hrange := LinearMap.finrank_range_le
    (binaryFlat33CanonicalPivotQuarticDefectMap
      hu ell hflat e g a c hdecomp hK)
  exact hrange.trans
    (finrank_quotient_binaryFlat33PivotMinorQuartics_le_two
      (admissiblePointCubics u hu) e g a c
      (by
        simpa [admissiblePointCubics, cubicSubmodule] using
          linearIndependent_uCubic hu hli)
      hc hdecomp)

/-! ## Exact remaining factorization interfaces -/

/-- At a real residue the simultaneous socle obstruction should factor
through one copy of the pivot quartic defect. -/
def BinaryFlat33SocleObstructionFactorsThroughOnePivotQuarticDefect
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ lift : binaryFlat33LocalCofactorRelationSpace hflat a c m →ₗ[ℝ]
      (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2))),
    ∃ descend :
        (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
          (⊤ : Submodule ℝ (Form 2))) →ₗ[ℝ]
        (Fin 3 → EssentialFlat33SelectedFactorKernelQuotient
          hu ell hflat),
      binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma = descend.comp lift

/-- At a nonreal residue two real multiplier directions are allowed. -/
def BinaryFlat33SocleObstructionFactorsThroughTwoPivotQuarticDefects
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) : Prop :=
  ∃ lift : binaryFlat33LocalCofactorRelationSpace hflat a c m →ₗ[ℝ]
      (Fin 2 →
        (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
          (⊤ : Submodule ℝ (Form 2)))),
    ∃ descend :
        (Fin 2 →
          (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
            (⊤ : Submodule ℝ (Form 2)))) →ₗ[ℝ]
        (Fin 3 → EssentialFlat33SelectedFactorKernelQuotient
          hu ell hflat),
      binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma = descend.comp lift

/-- One-copy factorization and the quartic defect bound give obstruction
rank at most two. -/
theorem finrank_range_binaryFlat33SocleLocalObstructionMap_le_two_of_factorization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hfactor : BinaryFlat33SocleObstructionFactorsThroughOnePivotQuarticDefect
      hu ell hflat h2 a c m sigma) :
    Module.finrank ℝ
        (LinearMap.range (binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma)) ≤ 2 := by
  obtain ⟨lift, descend, hEq⟩ := hfactor
  rw [hEq]
  have hmono := Submodule.finrank_mono
    (LinearMap.range_comp_le_range lift descend)
  have hdescend := LinearMap.finrank_range_le descend
  have hquot :=
    finrank_quotient_binaryFlat33PivotMinorQuartics_le_two
      (admissiblePointCubics u hu) e g a c
      (by
        simpa [admissiblePointCubics, cubicSubmodule] using
          linearIndependent_uCubic hu hli)
      hc hdecomp
  exact hmono.trans (hdescend.trans hquot)

/-- Two-copy factorization gives the nonreal obstruction rank bound four. -/
theorem finrank_range_binaryFlat33SocleLocalObstructionMap_le_four_of_factorization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hfactor : BinaryFlat33SocleObstructionFactorsThroughTwoPivotQuarticDefects
      hu ell hflat h2 a c m sigma) :
    Module.finrank ℝ
        (LinearMap.range (binaryFlat33SocleLocalObstructionMap
          hu ell hflat h2 a c m sigma)) ≤ 4 := by
  obtain ⟨lift, descend, hEq⟩ := hfactor
  rw [hEq]
  have hmono := Submodule.finrank_mono
    (LinearMap.range_comp_le_range lift descend)
  have hdescend := LinearMap.finrank_range_le descend
  have hquot :=
    finrank_quotient_binaryFlat33PivotMinorQuartics_le_two
      (admissiblePointCubics u hu) e g a c
      (by
        simpa [admissiblePointCubics, cubicSubmodule] using
          linearIndependent_uCubic hu hli)
      hc hdecomp
  change Module.finrank ℝ
      (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
        (⊤ : Submodule ℝ (Form 2))) ≤ 2 at hquot
  have hpi : Module.finrank ℝ
      (Fin 2 →
        (Form 4 ⧸ submoduleProduct (binaryFlat33PivotMinorSpace a c)
          (⊤ : Submodule ℝ (Form 2)))) ≤ 4 := by
    rw [Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_two]
    omega
  exact hmono.trans (hdescend.trans hpi)

end TernarySextic
