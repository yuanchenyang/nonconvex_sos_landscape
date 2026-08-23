import TernarySextic.TernarySexticProof.BinaryFlat22SplitVisibleProduct
import TernarySextic.TernarySexticProof.BinaryFlatCubicKernelDecomposition
import TernarySextic.TernarySexticProof.BinaryFlat22RhoOneSurjective
import TernarySextic.TernarySexticProof.BinaryFlatTwoDimensionalAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! # Normalizing the reduced-real flat `(2,2)` complete intersection

At a nonsquare-zero real maximal component, the two-dimensional flat algebra
has a nontrivial idempotent `d`.  Lifting `1-d,d` through `flatRhoOne` inside
the essential binary plane gives independent linear forms `x,y` with
`rhoTwo (x*y)=0` and `rhoTwo (y^2) in m`.  The binary quadratic kernel is
one-dimensional, so its CI generator is a nonzero scalar multiple of `x*y`.
-/

/-- A degree-one apolar relation acts by zero in the flat operator algebra. -/
theorem leftApolarKernel_one_le_ker_flatRhoOne
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    leftApolarKernel lambda 1 5 ≤ LinearMap.ker (flatRhoOne hflat) := by
  intro e he
  rw [LinearMap.mem_ker]
  have heell : formMul e ell ∈ leftApolarKernel lambda 2 4 :=
    formMul_mem_leftApolarKernel e ell he
  have hz : flatRhoTwo hflat (formMul e ell) = 0 :=
    (flatRhoTwo_eq_zero_iff hflat (formMul e ell)).2 heell
  rw [flatRhoTwo_formMul, flatRhoOne_ell] at hz
  simpa only [mul_one] using hz

/-- Every flat-algebra element has a representative in the chosen essential
binary plane. -/
theorem exists_essentialLinear_preimage_flat22
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (r : FlatOperatorAlgebra hflat) :
    ∃ x : essentialLinearSpace lambda,
      flatRhoOne hflat (x : Form 1) = r := by
  obtain ⟨z, hz⟩ :=
    flatRhoOne_surjective_of_hilbert_one_two hflat h1 h2 r
  have htop : z ∈ leftApolarKernel lambda 1 5 ⊔
      essentialLinearSpace lambda := by
    rw [apolarKernel_sup_essentialLinearSpace]
    exact Submodule.mem_top
  obtain ⟨k, hk, w, hw, hsum⟩ := Submodule.mem_sup.mp htop
  refine ⟨⟨w, hw⟩, ?_⟩
  have hkzero : flatRhoOne hflat k = 0 :=
    LinearMap.mem_ker.mp (leftApolarKernel_one_le_ker_flatRhoOne hflat hk)
  have hmap := congrArg (flatRhoOne hflat) hsum
  rw [map_add, hkzero] at hmap
  calc
    flatRhoOne hflat (w : Form 1) =
        0 + flatRhoOne hflat (w : Form 1) := (zero_add _).symm
    _ = flatRhoOne hflat z := hmap
    _ = r := hz

/-- Flatness identifies the two middle Hilbert values. -/
theorem apolarHilbertValue_three_eq_two_of_flat22
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    apolarHilbertValue lambda 3 3 = 2 := by
  have hdim := (LinearEquiv.ofBijective
    (flatLefschetzMap lambda ell) hflat).finrank_eq
  rw [finrank_apolarPieceTwo_eq_hilbert,
    finrank_apolarPieceThree_eq_hilbert, h2] at hdim
  exact hdim.symm

/-- A reduced real maximal component supplies complementary essential linear
coordinates whose product is in the quadratic kernel and whose square in
the maximal direction vanishes in the residue. -/
theorem exists_flat22_reducedReal_essential_splitCoordinates
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hmSq : m.asIdeal * m.asIdeal ≠ ⊥) :
    ∃ x y : essentialLinearSpace lambda,
      LinearIndependent ℝ
        (![(x : Form 1), (y : Form 1)] : Fin 2 → Form 1) ∧
      formMul (x : Form 1) (y : Form 1) ∈
        LinearMap.ker (flatRhoTwo hflat) ∧
      flatRhoTwo hflat (formMul (y : Form 1) (y : Form 1)) ∈
        m.asIdeal := by
  have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  have hidempotent : ∃ d : FlatOperatorAlgebra hflat,
      IsIdempotentElem d ∧
        m.asIdeal = FlatOperatorAlgebra hflat ∙ d := by
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    have hresidue : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
      simpa [IsNonrealFlatOperatorMaximalResidue] using hreal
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
    have htotal' : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
      simpa only [hmod] using htotal
    obtain hsquare | hd :=
      @maximalIdeal_sq_eq_bot_or_exists_idempotentGenerator_of_two_real
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat) algR finiteAlg m
        htotal' hresidue
    · exact (hmSq hsquare).elim
    · exact hd
  obtain ⟨d, hd, hm⟩ := hidempotent
  have hdMem : d ∈ m.asIdeal := by
    rw [hm]
    exact Submodule.mem_span_singleton_self d
  have hdne : d ≠ 0 := by
    intro hdzero
    apply hmSq
    have hmBot : m.asIdeal = ⊥ := by
      rw [hm, hdzero]
      exact Submodule.span_zero
    rw [hmBot]
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro r hr s _hs
      have hrzero : r = 0 := hr
      subst r
      simp
    · exact bot_le
  have hdone : d ≠ 1 := by
    intro hdone
    have hone : (1 : FlatOperatorAlgebra hflat) ∈ m.asIdeal := by
      simpa [hdone] using hdMem
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one m.asIdeal).2 hone)
  have hcompne : (1 - d : FlatOperatorAlgebra hflat) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hdone)
  obtain ⟨x, hx⟩ := exists_essentialLinear_preimage_flat22
    hflat h1 h2 (1 - d)
  obtain ⟨y, hy⟩ := exists_essentialLinear_preimage_flat22
    hflat h1 h2 d
  have horth : (1 - d) * d = 0 := hd.one_sub_mul_self
  have hcompIdem : (1 - d) * (1 - d) = 1 - d := hd.one_sub.eq
  have hxyFormLI : LinearIndependent ℝ
      (![(x : Form 1), (y : Form 1)] : Fin 2 → Form 1) := by
    rw [linearIndependent_fin2]
    change (y : Form 1) ≠ 0 ∧
      ∀ c : ℝ, c • (y : Form 1) ≠ (x : Form 1)
    refine ⟨?_, ?_⟩
    · intro hyzero
      have := congrArg (flatRhoOne hflat) hyzero
      rw [hy, map_zero] at this
      exact hdne this
    · intro c hcyx
      have hmap := congrArg (flatRhoOne hflat) hcyx
      rw [map_smul, hx, hy] at hmap
      apply hcompne
      calc
        1 - d = (1 - d) * (1 - d) := hcompIdem.symm
        _ = (1 - d) * (c • d) := by rw [hmap]
        _ = c • ((1 - d) * d) :=
          Algebra.mul_smul_comm c (1 - d) d
        _ = 0 := by rw [horth, smul_zero]
  refine ⟨x, y, hxyFormLI, ?_, ?_⟩
  · rw [LinearMap.mem_ker, flatRhoTwo_formMul, hx, hy]
    exact horth
  · rw [flatRhoTwo_formMul, hy]
    have hdEq : d * d = d := hd
    rw [hdEq]
    exact hdMem

/-- An independent pair in the essential plane, followed by a nonzero
degree-one apolar generator, is an independent ternary linear basis. -/
theorem essentialPair_kernelGenerator_linearIndependent
    (lambda : ApolarFunctional)
    (x y : essentialLinearSpace lambda)
    (hxy : LinearIndependent ℝ
      (![(x : Form 1), (y : Form 1)] : Fin 2 → Form 1))
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (e : Form 1)
    (hK : leftApolarKernel lambda 1 5 = ℝ ∙ e) :
    LinearIndependent ℝ
      (![(x : Form 1), (y : Form 1), e] : Fin 3 → Form 1) := by
  let v : Fin 3 → Form 1 := ![(x : Form 1), (y : Form 1), e]
  let S : Submodule ℝ (Form 1) := Submodule.span ℝ
    (Set.range (![(x : Form 1), (y : Form 1)] : Fin 2 → Form 1))
  have hSle : S ≤ essentialLinearSpace lambda := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact x.2
    · exact y.2
  have hSdim : Module.finrank ℝ S = 2 := by
    rw [finrank_span_eq_card hxy]
    simp
  have hWdim : Module.finrank ℝ (essentialLinearSpace lambda) = 2 := by
    rw [finrank_essentialLinearSpace, h1]
  have hSeq : S = essentialLinearSpace lambda :=
    Submodule.eq_of_le_of_finrank_eq hSle (by rw [hSdim, hWdim])
  have hxMem : (x : Form 1) ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hyMem : (y : Form 1) ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.subset_span ⟨1, rfl⟩
  have heMem : e ∈ Submodule.span ℝ (Set.range v) :=
    Submodule.subset_span ⟨2, rfl⟩
  have hWle : essentialLinearSpace lambda ≤
      Submodule.span ℝ (Set.range v) := by
    rw [← hSeq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hxMem
    · exact hyMem
  have hKle : leftApolarKernel lambda 1 5 ≤
      Submodule.span ℝ (Set.range v) := by
    rw [hK]
    exact (Submodule.span_singleton_le_iff_mem e _).2 heMem
  have htopLe : (⊤ : Submodule ℝ (Form 1)) ≤
      Submodule.span ℝ (Set.range v) := by
    rw [← apolarKernel_sup_essentialLinearSpace lambda]
    exact sup_le hKle hWle
  apply linearIndependent_of_top_le_span_of_card_eq_finrank htopLe
  simp [finrank_form_one]

/-- The actual flat `(2,2)` CI data produce all normalized split charts.
No local lifting or product-stability assumption remains: the only case
division is the elementary square-zero/idempotent alternative for a
one-dimensional real maximal ideal. -/
theorem hasBinaryFlat22NormalizedSplitCICharts_of_flat22
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2) :
    HasBinaryFlat22NormalizedSplitCICharts hflat u hu := by
  let lambda := residualFunctional B p u
  have h3 : apolarHilbertValue lambda 3 3 = 2 :=
    apolarHilbertValue_three_eq_two_of_flat22 hflat h2
  obtain ⟨e, q, a, b, he, hq, hK1, hQ2, huEq⟩ :=
    exists_binaryFlat22_factorCofactors hu hfocp h1 h2 h3
  have heKer : e ∈ leftApolarKernel lambda 1 5 := by
    rw [hK1]
    exact Submodule.mem_span_singleton_self e
  have heRho : flatRhoOne hflat e = 0 :=
    LinearMap.mem_ker.mp (leftApolarKernel_one_le_ker_flatRhoOne hflat heKer)
  have hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  refine ⟨hR, ?_⟩
  intro m hreal hmSq
  obtain ⟨x, y, hxyLI, hxyKer, hySqMem⟩ :=
    exists_flat22_reducedReal_essential_splitCoordinates
      hflat h1 h2 m hreal hmSq
  let xf : Form 1 := x
  let yf : Form 1 := y
  have hbase : LinearIndependent ℝ
      (![xf, yf, e] : Fin 3 → Form 1) :=
    essentialPair_kernelGenerator_linearIndependent
      lambda x y hxyLI h1 e hK1
  have hxyEssential : formMul xf yf ∈ essentialQuadrics lambda :=
    formMul_mem_binaryQuadrics x.2 y.2
  have hxyApolar : formMul xf yf ∈ leftApolarKernel lambda 2 4 :=
    (flatRhoTwo_eq_zero_iff hflat (formMul xf yf)).1
      (LinearMap.mem_ker.mp hxyKer)
  have hxyBinary : formMul xf yf ∈ binaryQuadraticApolarKernel lambda :=
    ⟨hxyEssential, hxyApolar⟩
  rw [hQ2] at hxyBinary
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxyBinary
  have hxfne : xf ≠ 0 := by
    exact LinearIndependent.ne_zero 0 hbase
  have hyfne : yf ≠ 0 := by
    exact LinearIndependent.ne_zero 1 hbase
  have hxyne : formMul xf yf ≠ 0 := by
    intro hz
    have hzval := congrArg Subtype.val hz
    exact mul_ne_zero
      (fun hxzero ↦ hxfne (Subtype.ext hxzero))
      (fun hyzero ↦ hyfne (Subtype.ext hyzero))
      (by simpa [formMul] using hzval)
  have hcne : c ≠ 0 := by
    intro hczero
    apply hxyne
    have := hc
    simpa [hczero] using this.symm
  let b' : Fin 5 → Form 1 := fun i ↦ c⁻¹ • (b i : Form 1)
  refine ⟨e, xf, yf, a, b', hbase, heRho, ?_, ?_, ?_⟩
  · exact hxyKer
  · intro i
    change (⟨u i, hu i⟩ : Form 3) =
      formMul e (a i) + formMul (formMul xf yf) (b' i)
    rw [huEq i]
    congr 1
    apply Subtype.ext
    have hcValue := congrArg Subtype.val hc
    simp only [b', formMul, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul] at hcValue ⊢
    rw [← hcValue]
    have hC : (MvPolynomial.C c : Poly) * MvPolynomial.C c⁻¹ = 1 := by
      rw [← map_mul]
      simp [hcne]
    symm
    calc
      MvPolynomial.C c * q.1 *
          (MvPolynomial.C c⁻¹ * (b i : Form 1).1) =
          (MvPolynomial.C c * MvPolynomial.C c⁻¹) *
            (q.1 * (b i : Form 1).1) := by ac_rfl
      _ = 1 * (q.1 * (b i : Form 1).1) := by rw [hC]
      _ = q.1 * (b i : Form 1).1 := one_mul _
  · exact hySqMem

end TernarySextic
