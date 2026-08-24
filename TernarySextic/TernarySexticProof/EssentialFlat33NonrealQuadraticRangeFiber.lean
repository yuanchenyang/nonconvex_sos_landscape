import TernarySextic.TernarySexticProof.EssentialFlat33QuadraticProductRangeLoss
import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroLocalCoordinates
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductShadowReduction
import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticProductLinearFactorBudget

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # The nonreal essential `(3,3)` quadratic range fiber

At a nonreal maximal residue the residue field has real dimension two.
Consequently the invisible linear forms form a line.  Multiplying the
ten-dimensional gcd-free linear shadow of the five cubics by a generator
of that line gives ten invisible degree-five directions.  The full
degree-five product has dimension at most eighteen, whereas coefficientwise
quadratic evaluation has rank ten.  The strict range-fiber inequality
`18 < 10 + 10` therefore produces an exact quadratic syzygy with nonzero
residue.
-/

/-- In essential flat `(3,3)`, a nonreal maximal ideal is a real line. -/
theorem finrank_maximalIdealRealSubmodule_eq_one_of_flat33_nonreal
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ (maximalIdealRealSubmodule m) = 1 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    inferInstance
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 2 :=
    finiteRealField_finrank_eq_two_of_ne_one hnonreal
  have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  let algR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  let modR : Module ℝ (FlatOperatorAlgebra hflat) := algR.toModule
  have hmod : modR = instModuleFlatOperatorAlgebra hflat := rfl
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) := algR
  letI : Module ℝ (FlatOperatorAlgebra hflat) := modR
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) := by
    simpa only [hmod] using instModuleFiniteFlatOperatorAlgebra hflat
  let finiteAlg : @Module.Finite ℝ (FlatOperatorAlgebra hflat)
      _ _ algR.toModule := instModuleFiniteFlatOperatorAlgebra hflat
  have htotal' : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    simpa only [hmod] using htotal
  have hdim := @finrank_restrictScalars_ideal_eq_one_of_three_two
    (FlatOperatorAlgebra hflat)
    (instCommRingFlatOperatorAlgebra hflat) algR finiteAlg
    m.asIdeal htotal' hresidue
  simpa only [hmod, maximalIdealRealSubmodule] using hdim

/-- Pulling a nonreal maximal ideal back through essential `rho₁` gives a
one-dimensional space of invisible linear forms. -/
theorem finrank_essentialFlat33MaximalLinearSubspace_eq_one_of_nonreal
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
      (essentialFlat33MaximalLinearSubspace hflat m) = 1 := by
  let E := flatRhoOneEquivOfHilbertThreeThree hflat h1 h2
  let W := essentialFlat33MaximalLinearSubspace hflat m
  let EW : W ≃ₗ[ℝ] maximalIdealRealSubmodule m := {
    toFun x := ⟨E x.1, x.2⟩
    invFun y := ⟨E.symm y.1, by
      change E (E.symm y.1) ∈ maximalIdealRealSubmodule m
      simpa only [E.apply_symm_apply] using y.2⟩
    left_inv x := by
      apply Subtype.ext
      exact E.symm_apply_apply x.1
    right_inv y := by
      apply Subtype.ext
      exact E.apply_symm_apply y.1
    map_add' x y := by
      apply Subtype.ext
      exact E.map_add x.1 y.1
    map_smul' r x := by
      apply Subtype.ext
      exact E.map_smul r x.1 }
  exact (LinearEquiv.finrank_eq EW).trans
    (finrank_maximalIdealRealSubmodule_eq_one_of_flat33_nonreal
      hflat h2 m hnonreal)

/-- Products of a linear form invisible at `m` with arbitrary linears are
quadrics invisible at `m`. -/
theorem linearFactorQuadrics_le_flatQuadraticMaximalIdealSubmodule
    {lambda : ApolarFunctional} {L : Form 1}
    {hflat : IsFlatLefschetzForm lambda L}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    {e : Form 1}
    (he : e ∈ essentialFlat33MaximalLinearSubspace hflat m) :
    linearFactorQuadrics e ≤ flatQuadraticMaximalIdealSubmodule m := by
  rintro _ ⟨x, rfl⟩
  change flatRhoTwo hflat (formMul e x) ∈ m.asIdeal
  rw [flatRhoTwo_formMul]
  exact m.asIdeal.mul_mem_right _ he

/-- Reassociating products embeds the linear shadow multiplied by `e` in
the product whose quadratic coefficients vanish at `m`. -/
theorem nonrealLinearShadowBlock_le_quadraticMaximalProduct
    {lambda : ApolarFunctional} {Lef : Form 1}
    {hflat : IsFlatLefschetzForm lambda Lef}
    (L : Submodule ℝ (Form 3))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : Form 1)
    (he : e ∈ essentialFlat33MaximalLinearSubspace hflat m) :
    submoduleProduct (ℝ ∙ e)
        (submoduleProduct L (⊤ : Submodule ℝ (Form 1))) ≤
      submoduleProduct L (flatQuadraticMaximalIdealSubmodule m) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨es, rfl⟩
  refine Submodule.span_induction
    (p := fun (g : Form 4) _hg ↦
      formMul (es.1 : Form 1) g ∈
        submoduleProduct L (flatQuadraticMaximalIdealSubmodule m))
    ?_ ?_ ?_ ?_ es.2.2
  · rintro _ ⟨fx, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp es.1.2
    have hcoef : formMul e (fx.2 : Form 1) ∈
        flatQuadraticMaximalIdealSubmodule m :=
      linearFactorQuadrics_le_flatQuadraticMaximalIdealSubmodule m he
        ⟨fx.2, rfl⟩
    have hmem := formMul_mem_submoduleProduct fx.1.2 hcoef
    have hassoc :
        formMul (es.1 : Form 1)
            (formMul (fx.1 : Form 3) (fx.2 : Form 1)) =
          r • formMul (fx.1 : Form 3)
            (formMul e (fx.2 : Form 1)) := by
      apply Subtype.ext
      have hrval := congrArg Subtype.val hr
      simp only [Submodule.coe_smul] at hrval ⊢
      simp only [formMul]
      rw [← hrval]
      simp only [MvPolynomial.smul_eq_C_mul]
      ring
    rw [hassoc]
    exact (submoduleProduct L
      (flatQuadraticMaximalIdealSubmodule m)).smul_mem r hmem
  · simp
  · intro f g _hf _hg hfmem hgmem
    rw [formMul_add_right]
    exact Submodule.add_mem _ hfmem hgmem
  · intro r f _hf hfmem
    rw [formMul_smul_right]
    exact Submodule.smul_mem _ r hfmem

/-- The nonreal invisible product retains the full gcd-free linear-shadow
dimension. -/
theorem ten_le_finrank_nonreal_quadraticMaximalProduct
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    {lambda : ApolarFunctional} {Lef : Form 1}
    (hflat : IsFlatLefschetzForm lambda Lef)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    10 ≤ Module.finrank ℝ
      (submoduleProduct (rankFiveFactorCubicSpan u hu)
        (flatQuadraticMaximalIdealSubmodule m)) := by
  let W := essentialFlat33MaximalLinearSubspace hflat m
  have hW : Module.finrank ℝ W = 1 :=
    finrank_essentialFlat33MaximalLinearSubspace_eq_one_of_nonreal
      hflat h1 h2 m hnonreal
  obtain ⟨e, he, hWspan⟩ :=
    exists_nonzero_span_singleton_of_finrank_eq_one W hW
  let S := submoduleProduct (ℝ ∙ e)
    (submoduleProduct (rankFiveFactorCubicSpan u hu)
      (⊤ : Submodule ℝ (Form 1)))
  have hSle : S ≤
      submoduleProduct (rankFiveFactorCubicSpan u hu)
        (flatQuadraticMaximalIdealSubmodule m) := by
    apply nonrealLinearShadowBlock_le_quadraticMaximalProduct
    change e ∈ W
    rw [hWspan]
    exact Submodule.mem_span_singleton_self e
  calc
    10 ≤ Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (⊤ : Submodule ℝ (Form 1))) :=
      ten_le_finrank_rankFiveFactorCubicLinearShadow hu hli hgcdFree
    _ = Module.finrank ℝ S := by
      symm
      exact finrank_submoduleProduct_oneDimensionalFactor
        (ℝ ∙ e)
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (⊤ : Submodule ℝ (Form 1)))
        (finrank_span_singleton he)
    _ ≤ Module.finrank ℝ
        (submoduleProduct (rankFiveFactorCubicSpan u hu)
          (flatQuadraticMaximalIdealSubmodule m)) :=
      Submodule.finrank_mono hSle

/-- At a nonreal essential residue, the coefficientwise real quotient has
rank ten. -/
theorem finrank_range_flatQuadraticMaximalRealQuotientVectorMap_eq_ten_of_nonreal
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    Module.finrank ℝ
      (LinearMap.range (flatQuadraticMaximalRealQuotientVectorMap m)) = 10 := by
  letI moduleFlat : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI finiteFlat : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let qReal := Submodule.mkQ (maximalIdealRealSubmodule m)
  letI : Module.Finite ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) :=
    Module.Finite.of_surjective
      (hM := finiteFlat) qReal
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    inferInstance
  have hresidue : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 2 :=
    finiteRealField_finrank_eq_two_of_ne_one hnonreal
  have hquotTwo : Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) = 2 := by
    simpa only [maximalIdealRealSubmodule] using hresidue
  have hrange : LinearMap.range
      (flatQuadraticMaximalRealQuotientVectorMap m) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (flatQuadraticMaximalRealQuotientVectorMap_surjective m)
  rw [hrange, finrank_top, Module.finrank_pi_fintype, hquotTwo]
  norm_num

/-- The degree-five factor product lies in the 18-dimensional apolar
kernel in essential flat `(3,3)`. -/
theorem finrank_range_essentialFlat33_quadraticProduct_le_eighteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3) :
    Module.finrank ℝ
      (LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤ 18 := by
  let lambda := residualFunctional B p u
  let T := indexedFormMulMap (b := 2) (admissiblePointCubics u hu)
  have hK5 : Module.finrank ℝ (leftApolarKernel lambda 5 1) = 18 := by
    have h5 : apolarHilbertValue lambda 5 1 = 3 := by
      rw [apolarHilbertValue_comm lambda 5 1]
      exact h1
    have hdim := (apolarPairingAt lambda 5 1).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 5 1 +
        Module.finrank ℝ (leftApolarKernel lambda 5 1) =
      Module.finrank ℝ (Form 5) at hdim
    rw [h5, finrank_form_five] at hdim
    omega
  have huK : ∀ i : Fin 5,
      admissiblePointCubics u hu i ∈ leftApolarKernel lambda 3 3 := by
    intro i
    rw [mem_leftApolarKernel_iff_mem_catalecticantKernel]
    exact spanU_le_catalecticantKernel hu hfocp
      (Submodule.subset_span ⟨i, rfl⟩)
  have hTrangeLe : LinearMap.range T ≤ leftApolarKernel lambda 5 1 := by
    rintro _ ⟨s, rfl⟩
    rw [indexedFormMulMap_apply]
    apply Submodule.sum_mem
    intro i _hi
    exact formMul_mem_leftApolarKernel
      (admissiblePointCubics u hu i) (s i) (huK i)
  rw [← hK5]
  exact Submodule.finrank_mono hTrangeLe

/-- A nonreal essential maximal residue admits an exact quadratic
coefficient syzygy with nonzero residue. -/
theorem essentialFlat33_exists_visible_quadraticSyzygy_of_nonreal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    ∃ f : Fin 5 → Form 2,
      f ∈ LinearMap.ker
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) ∧
        maximalResidueVector m (flatRhoTwoVector hflat f) ≠ 0 := by
  let E := flatQuadraticMaximalRealQuotientVectorMap m
  let T := indexedFormMulMap (b := 2) (admissiblePointCubics u hu)
  have hT : Module.finrank ℝ (LinearMap.range T) ≤ 18 := by
    simpa [T] using
      finrank_range_essentialFlat33_quadraticProduct_le_eighteen
        hu hfocp h1
  have hTE : 10 ≤ Module.finrank ℝ ((LinearMap.ker E).map T) := by
    change 10 ≤ Module.finrank ℝ
      ((LinearMap.ker (flatQuadraticMaximalRealQuotientVectorMap m)).map
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    rw [map_ker_flatQuadraticMaximalRealQuotientVectorMap_eq_product]
    exact ten_le_finrank_nonreal_quadraticMaximalProduct
      hu hli hgcdFree hflat h1 h2 m hnonreal
  have hE : Module.finrank ℝ (LinearMap.range E) = 10 := by
    simpa [E] using
      finrank_range_flatQuadraticMaximalRealQuotientVectorMap_eq_ten_of_nonreal
        hflat m hnonreal
  have hstrict : Module.finrank ℝ (LinearMap.range T) <
      Module.finrank ℝ ((LinearMap.ker E).map T) +
        Module.finrank ℝ (LinearMap.range E) := by
    omega
  obtain ⟨f, hfT, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_range_loss_lt T E hstrict
  refine ⟨f, LinearMap.mem_ker.mpr hfT, ?_⟩
  intro hzero
  apply hfE
  funext i
  change Submodule.mkQ (maximalIdealRealSubmodule m)
    (flatRhoTwo hflat (f i)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hi := congrFun hzero i
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI twoSided : m.asIdeal.IsTwoSided :=
    Ideal.instIsTwoSided m.asIdeal
  exact (@Ideal.Quotient.eq_zero_iff_mem
    (FlatOperatorAlgebra hflat) commRingR.toRing m.asIdeal
    (flatRhoTwo hflat (f i)) twoSided).mp hi

/-- The visible quadratic syzygy at a nonreal component is an honest
universal cubic-syzygy class, hence gives a nonzero universal residue. -/
theorem essentialFlat33_exists_nonzeroUniversalResidue_of_nonreal
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hnonreal : IsNonrealFlatOperatorMaximalResidue m) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧ d ≠ 0 := by
  obtain ⟨f, hfKernel, hfResidue⟩ :=
    essentialFlat33_exists_visible_quadraticSyzygy_of_nonreal
      hu hfocp hli hgcdFree ell hflat h1 h2 m hnonreal
  let c := flatRhoTwoVector hflat f
  have hcClass : c ∈ flatQuadraticSyzygyClassSpace hflat u hu := by
    exact ⟨f, hfKernel, rfl⟩
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, hfResidue⟩
  apply Submodule.subset_span
  exact ⟨⟨c, hcUniversal⟩, rfl⟩

end TernarySextic
