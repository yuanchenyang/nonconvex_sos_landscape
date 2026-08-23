import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticRangeLoss
import TernarySextic.TernarySexticProof.BinaryFlatTwoDimensionalAlgebra
import TernarySextic.TernarySexticProof.BinaryFlat33ReducedRangeFiber

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # Principal cofactor-kernel realization in binary flat `(2,2)`

As in the binary `(3,3)` branch, the reduced range-fiber argument does not
need honest polynomial realization of the whole two-row cofactor kernel.
Before reduction it uses vectors in nilradical-socle principal ideals, and
after reduction it uses vectors in the complementary direct factor generated
by `1 - e`.  This file isolates those two families for the quadratic-linear
cofactor matrix of a binary `(2,2)` complete intersection. -/

/-- The two-row quadratic-linear cofactor map over the flat algebra. -/
def flat22CofactorRelationMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) :
    (Fin 5 → FlatOperatorAlgebra hflat) →ₗ[FlatOperatorAlgebra hflat]
      (Fin 2 → FlatOperatorAlgebra hflat) where
  toFun d j := ∑ i : Fin 5, d i * flat22CofactorMatrix a b i j
  map_add' d e := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r d := by
    funext j
    change (∑ i : Fin 5,
      (r * d i) * flat22CofactorMatrix a b i j) =
        r * ∑ i : Fin 5, d i * flat22CofactorMatrix a b i j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

@[simp] theorem flat22CofactorRelationMap_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (d : Fin 5 → FlatOperatorAlgebra hflat) (j : Fin 2) :
    flat22CofactorRelationMap a b d j =
      ∑ i : Fin 5, d i * flat22CofactorMatrix a b i j := rfl

/-- Reduction of the global `(2,2)` cofactor map is the displayed two-row
map over a maximal residue field. -/
theorem twoRowRelationMap_maximalResidueVector_flat22
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (d : Fin 5 → FlatOperatorAlgebra hflat) (j : Fin 2) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    twoRowRelationMap (maximalResidueFlat22CofactorMatrix a b m)
          (maximalResidueVector m d) j =
        flatMaximalResidueQuotientMk hflat m
          (flat22CofactorRelationMap a b d j) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  change (∑ i : Fin 5,
      flatMaximalResidueQuotientMk hflat m (d i) *
        flatMaximalResidueQuotientMk hflat m
          (flat22CofactorMatrix a b i j)) =
    flatMaximalResidueQuotientMk hflat m
      (∑ i : Fin 5, d i * flat22CofactorMatrix a b i j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rfl

/-- Honest realization only for the two principal-vector families used by
nilradical elimination and split residue lifting. -/
def Flat22RequiredPrincipalKernelIsHonestlyRealized
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  (∀ (sigma : FlatOperatorAlgebra hflat),
      sigma ∈ nilradical (FlatOperatorAlgebra hflat) →
      sigma ∈ (nilradical (FlatOperatorAlgebra hflat)).annihilator →
      ∀ d : Fin 5 → FlatOperatorAlgebra hflat,
        leftMulVector sigma d ∈
            LinearMap.ker (flat22CofactorRelationMap a b) →
          leftMulVector sigma d ∈
            flatCubicSyzygyClassSpace hflat u hu) ∧
    (∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (e : FlatOperatorAlgebra hflat),
      IsIdempotentElem e →
      m.asIdeal = FlatOperatorAlgebra hflat ∙ e →
      ∀ d : Fin 5 → FlatOperatorAlgebra hflat,
        leftMulVector (1 - e) d ∈
            LinearMap.ker (flat22CofactorRelationMap a b) →
          leftMulVector (1 - e) d ∈
            flatCubicSyzygyClassSpace hflat u hu)

/-- The sole family still needed after the quadratic codimension argument
has already disposed of nonreal and square-zero components. -/
def Flat22ReducedComplementKernelIsHonestlyRealized
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : FlatOperatorAlgebra hflat),
    IsIdempotentElem e →
    m.asIdeal = FlatOperatorAlgebra hflat ∙ e →
    ∀ d : Fin 5 → FlatOperatorAlgebra hflat,
      leftMulVector (1 - e) d ∈
          LinearMap.ker (flat22CofactorRelationMap a b) →
        leftMulVector (1 - e) d ∈
          flatCubicSyzygyClassSpace hflat u hu

/-- The bundled principal condition implies its reduced complementary
part. -/
theorem flat22ReducedComplementKernelIsHonestlyRealized_of_required
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hprincipal : Flat22RequiredPrincipalKernelIsHonestlyRealized
      hu ell hflat a b) :
    Flat22ReducedComplementKernelIsHonestlyRealized hu ell hflat a b :=
  hprincipal.2

/-- Generic explicit direct-factor correction for a two-row relation map. -/
private theorem complementIdempotent_twoRowKernel_same_residue
    {R : Type*} [CommRing R]
    (T : (Fin 5 → R) →ₗ[R] (Fin 2 → R))
    (m : MaximalSpectrum R) (e : R)
    (he : IsIdempotentElem e) (hm : m.asIdeal = R ∙ e)
    (x : Fin 5 → R) (hx : ∀ j : Fin 2, T x j ∈ m.asIdeal) :
    T (leftMulVector (1 - e) x) = 0 ∧
      maximalResidueVector m (leftMulVector (1 - e) x) =
        maximalResidueVector m x := by
  have hem : e ∈ m.asIdeal := by
    rw [hm]
    exact Submodule.mem_span_singleton_self e
  constructor
  · change T ((1 - e) • x) = 0
    rw [map_smul]
    funext j
    change (1 - e) * T x j = 0
    have hxSpan : T x j ∈ R ∙ e := by
      rw [← hm]
      exact hx j
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hxSpan
    rw [← hr]
    change (1 - e) * (r * e) = 0
    calc
      (1 - e) * (r * e) = r * ((1 - e) * e) := by ac_rfl
      _ = r * 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      _ = 0 := mul_zero r
  · funext i
    change Submodule.Quotient.mk ((1 - e) * x i) =
      Submodule.Quotient.mk (x i)
    apply (Submodule.Quotient.eq m.asIdeal).2
    have hdiff : (1 - e) * x i - x i = -(e * x i) := by ring
    rw [hdiff]
    exact m.asIdeal.neg_mem (m.asIdeal.mul_mem_right (x i) hem)

/-- Complementary-idempotent multiplication gives an exact cofactor-kernel
vector with the same maximal residue. -/
theorem complementIdempotent_flat22Kernel_same_residue
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : FlatOperatorAlgebra hflat)
    (he : IsIdempotentElem e)
    (hm : m.asIdeal = FlatOperatorAlgebra hflat ∙ e)
    (x : Fin 5 → FlatOperatorAlgebra hflat)
    (hx : ∀ j : Fin 2, flat22CofactorRelationMap a b x j ∈ m.asIdeal) :
    leftMulVector (1 - e) x ∈
        LinearMap.ker (flat22CofactorRelationMap a b) ∧
      maximalResidueVector m (leftMulVector (1 - e) x) =
        maximalResidueVector m x := by
  have h := @complementIdempotent_twoRowKernel_same_residue
    (FlatOperatorAlgebra hflat) (instCommRingFlatOperatorAlgebra hflat)
    (flat22CofactorRelationMap a b) m e he hm x hx
  exact ⟨LinearMap.mem_ker.mpr h.1, h.2⟩

/-- Required complementary-principal realization is automatically stable
under every algebra multiplier, hence yields a universal exact class. -/
theorem complementIdempotent_mem_universal_of_flat22PrincipalRealization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hprincipal : Flat22RequiredPrincipalKernelIsHonestlyRealized
      hu ell hflat a b)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : FlatOperatorAlgebra hflat)
    (he : IsIdempotentElem e)
    (hm : m.asIdeal = FlatOperatorAlgebra hflat ∙ e)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : leftMulVector (1 - e) d ∈
      LinearMap.ker (flat22CofactorRelationMap a b)) :
    leftMulVector (1 - e) d ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  let rd : Fin 5 → FlatOperatorAlgebra hflat := fun i ↦ r * d i
  have heq : leftMulVector (1 - e) rd =
      fun i ↦ r * leftMulVector (1 - e) d i := by
    funext i
    simp [rd, leftMulVector]
    ring
  have hrd : leftMulVector (1 - e) rd ∈
      LinearMap.ker (flat22CofactorRelationMap a b) := by
    rw [heq]
    exact (LinearMap.ker (flat22CofactorRelationMap a b)).smul_mem r hd
  have hclass := hprincipal.2 m e he hm rd hrd
  simpa [heq] using hclass

/-- Complementary-principal realization alone is enough for universal
stability of a vector in that direct factor. -/
theorem complementIdempotent_mem_universal_of_flat22ComplementRealization
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hcomplement : Flat22ReducedComplementKernelIsHonestlyRealized
      hu ell hflat a b)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : FlatOperatorAlgebra hflat)
    (he : IsIdempotentElem e)
    (hm : m.asIdeal = FlatOperatorAlgebra hflat ∙ e)
    (d : Fin 5 → FlatOperatorAlgebra hflat)
    (hd : leftMulVector (1 - e) d ∈
      LinearMap.ker (flat22CofactorRelationMap a b)) :
    leftMulVector (1 - e) d ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  let rd : Fin 5 → FlatOperatorAlgebra hflat := fun i ↦ r * d i
  have heq : leftMulVector (1 - e) rd =
      fun i ↦ r * leftMulVector (1 - e) d i := by
    funext i
    simp [rd, leftMulVector]
    ring
  have hrd : leftMulVector (1 - e) rd ∈
      LinearMap.ker (flat22CofactorRelationMap a b) := by
    rw [heq]
    exact (LinearMap.ker (flat22CofactorRelationMap a b)).smul_mem r hd
  have hclass := hcomplement m e he hm rd hrd
  simpa [heq] using hclass

/-- At an idempotent-split component, complementary-principal realization
produces a nonzero universal exact class in the residue. -/
theorem exists_nonzeroUniversalFlatCubicSyzygyResidue_at_of_flat22Complement
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hcomplement : Flat22ReducedComplementKernelIsHonestlyRealized
      hu ell hflat a b)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (e : FlatOperatorAlgebra hflat)
    (he : IsIdempotentElem e)
    (hm : m.asIdeal = FlatOperatorAlgebra hflat ∙ e) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal,
      d ∈ residueSpanOfSubmodule
        (universalFlatCubicSyzygySubmodule hflat u hu) m ∧
        d ≠ 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let D := LinearMap.ker
    (twoRowRelationMap (maximalResidueFlat22CofactorMatrix a b m))
  have hDpos : 0 < Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) D := by
    have hDthree := finrank_ker_twoRowRelationMap_ge_three
      (maximalResidueFlat22CofactorMatrix a b m)
    exact lt_of_lt_of_le (by decide : 0 < 3) hDthree
  obtain ⟨d, hdne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDpos
  obtain ⟨x, hxResidue⟩ := exists_maximalResidueVector_eq m d.1
  have hxImage : ∀ j : Fin 2,
      flat22CofactorRelationMap a b x j ∈ m.asIdeal := by
    intro j
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)
      (x := flat22CofactorRelationMap a b x j)).mp
    change flatMaximalResidueQuotientMk hflat m
      (flat22CofactorRelationMap a b x j) = 0
    have hreduce :=
      twoRowRelationMap_maximalResidueVector_flat22 a b m x j
    rw [hxResidue] at hreduce
    rw [← hreduce]
    exact congrFun (LinearMap.mem_ker.mp d.2) j
  let k := leftMulVector (1 - e) x
  have hkData := complementIdempotent_flat22Kernel_same_residue
    a b m e he hm x hxImage
  have hkUniversal : k ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    complementIdempotent_mem_universal_of_flat22ComplementRealization
      hu ell hflat a b hcomplement m e he hm x hkData.1
  refine ⟨d.1, ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨⟨k, hkUniversal⟩, ?_⟩
    exact hkData.2.trans hxResidue
  · intro hdZero
    apply hdne
    exact Subtype.ext hdZero

/-- Sharp rank-two branch decomposition through the blueprint cofactor
kernel.  The quadratic codimension bound handles nonreal and square-zero
components; honest realization is required only on the complementary
idempotent factor of a split reduced real component. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_globalCodimFive_of_flat22Complement
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hglobal : Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 5)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hcomplement : Flat22ReducedComplementKernelIsHonestlyRealized
      hu ell hflat a b) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  by_cases hnonreal : IsNonrealFlatOperatorMaximalResidue m
  · exact
      exists_nonzeroUniversalFlatCubicSyzygyResidue_at_nonreal_of_globalCodimFive
        hu ell hflat h1 h2 hglobal m hnonreal
  · by_cases hmSq : m.asIdeal * m.asIdeal = ⊥
    · exact
        exists_nonzeroUniversalFlatCubicSyzygyResidue_at_squareZero_of_globalCodimFive
          hB hu hsocp ell hflat h1 h2 hglobal m hmSq
    · letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        flatOperatorMaximalResidueAlgebra m
      have hreal : Module.finrank ℝ
          (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
        simpa [IsNonrealFlatOperatorMaximalResidue] using hnonreal
      have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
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
      have htotal' : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
        simpa only [hmod] using htotal
      obtain hsquare | ⟨e, he, hm⟩ :=
        @maximalIdeal_sq_eq_bot_or_exists_idempotentGenerator_of_two_real
          (FlatOperatorAlgebra hflat)
          (instCommRingFlatOperatorAlgebra hflat) algR finiteAlg m
          htotal' hreal
      · exact (hmSq hsquare).elim
      · exact
          exists_nonzeroUniversalFlatCubicSyzygyResidue_at_of_flat22Complement
            hu ell hflat a b hcomplement m e he hm

/-- The targeted principal-kernel realization is enough for a nonzero
universal cubic-syzygy residue at every maximal component. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_flat22_principalKernel
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hB : B.IsSymm) (hu : IsAdmissiblePoint u)
    (hsocp : IsSOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hprincipal : Flat22RequiredPrincipalKernelIsHonestlyRealized
      hu ell hflat a b) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  have hsocle : ∀ sigma : FlatOperatorAlgebra hflat,
      sigma ≠ 0 →
      sigma ∈ nilradical (FlatOperatorAlgebra hflat) →
      sigma ∈ (nilradical (FlatOperatorAlgebra hflat)).annihilator →
      ∃ d : Fin 5 → FlatOperatorAlgebra hflat,
        leftMulVector sigma d ≠ 0 ∧
          leftMulVector sigma d ∈
            flatCubicSyzygyClassSpace hflat u hu := by
    intro sigma hsigma hsigmaNil hsigmaSocle
    obtain ⟨d, hdne, hdrel⟩ :=
      @exists_nonzero_principalIdeal_twoRowRelation
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat)
        (instModuleFiniteFlatOperatorAlgebra hflat)
        (flat22CofactorMatrix (hflat := hflat) a b) sigma hsigma
    have hdker : leftMulVector sigma d ∈
        LinearMap.ker (flat22CofactorRelationMap a b) := by
      apply LinearMap.mem_ker.mpr
      funext j
      exact congrFun hdrel j
    exact ⟨d, hdne,
      hprincipal.1 sigma hsigmaNil hsigmaSocle d hdker⟩
  have hsplit : HasIdempotentGeneratedMaximalIdeals
      (FlatOperatorAlgebra hflat) :=
    hasIdempotentGeneratedMaximalIdeals_flatOperator_of_nilradicalSocleExactLifts
      hB hu hsocp ell hflat hsocle
  intro m
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  let D := LinearMap.ker
    (twoRowRelationMap (maximalResidueFlat22CofactorMatrix a b m))
  have hDpos : 0 < Module.finrank
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal) D := by
    have hDthree := finrank_ker_twoRowRelationMap_ge_three
      (maximalResidueFlat22CofactorMatrix a b m)
    exact lt_of_lt_of_le (by decide : 0 < 3) hDthree
  obtain ⟨d, hdne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hDpos
  obtain ⟨x, hxResidue⟩ := exists_maximalResidueVector_eq m d.1
  obtain ⟨e, he, hm⟩ := hsplit m
  have hxImage : ∀ j : Fin 2,
      flat22CofactorRelationMap a b x j ∈ m.asIdeal := by
    intro j
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)
      (x := flat22CofactorRelationMap a b x j)).mp
    change flatMaximalResidueQuotientMk hflat m
      (flat22CofactorRelationMap a b x j) = 0
    have hreduce :=
      twoRowRelationMap_maximalResidueVector_flat22 a b m x j
    rw [hxResidue] at hreduce
    rw [← hreduce]
    exact congrFun (LinearMap.mem_ker.mp d.2) j
  let k := leftMulVector (1 - e) x
  have hkData := complementIdempotent_flat22Kernel_same_residue
    a b m e he hm x hxImage
  have hkUniversal : k ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    complementIdempotent_mem_universal_of_flat22PrincipalRealization
      hu ell hflat a b hprincipal m e he hm x hkData.1
  refine ⟨d.1, ?_, ?_⟩
  · apply Submodule.subset_span
    refine ⟨⟨k, hkUniversal⟩, ?_⟩
    exact hkData.2.trans hxResidue
  · intro hdZero
    apply hdne
    exact Subtype.ext hdZero

end TernarySextic
