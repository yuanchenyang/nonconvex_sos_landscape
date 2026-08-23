import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyDimension
import TernarySextic.TernarySexticProof.EssentialFlat33RhoOneEquiv

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # Quadratic-syzygy endpoints for essential flat `(3,3)`

Because `rho₁` is onto in essential Hilbert pair `(3,3)`, an exact syzygy
with quadratic coefficients is already universally realizable: multiplying
its coefficients by any flat-algebra element can be represented by cubics.
This file records both a global dimension endpoint and the exact local
range-fiber obstruction for this lower-degree route. -/

/-- Every exact quadratic-coefficient class is universal in essential flat
`(3,3)`. -/
theorem essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue lambda 1 5 = 3)
    (h2 : apolarHilbertValue lambda 2 4 = 3) :
    flatQuadraticSyzygyClassSpace hflat u hu ≤
      (universalFlatCubicSyzygySubmodule hflat u hu).restrictScalars ℝ := by
  rintro c ⟨s, hs, rfl⟩
  exact flatRhoTwoVector_mem_universal_of_quadraticSyzygy_of_surjective
    hu hflat s hs
      (flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2)

/-- The kernel of coordinatewise maximal-residue reduction has real
dimension at most ten in five coordinates over a three-dimensional real
algebra. -/
theorem finrank_ker_maximalResidueVector_le_ten_of_finrank_three
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (hR : Module.finrank ℝ R = 3) (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    Module.finrank ℝ
      (LinearMap.ker
        ((Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.compLeft
          (Fin 5))) ≤ 10 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  let q := (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
  let Q := q.compLeft (Fin 5)
  letI : Module.Finite ℝ (R ⧸ m.asIdeal) :=
    Module.Finite.of_surjective q (Ideal.Quotient.mkₐ_surjective ℝ m.asIdeal)
  letI : Module.Free ℝ R := Module.Free.of_divisionRing ℝ R
  letI : Module.Free ℝ (R ⧸ m.asIdeal) :=
    Module.Free.of_divisionRing ℝ (R ⧸ m.asIdeal)
  have hQsurj : Function.Surjective Q := by
    intro d
    choose c hc using fun i : Fin 5 ↦ Ideal.Quotient.mk_surjective (d i)
    refine ⟨c, ?_⟩
    funext i
    exact hc i
  have hQrange : LinearMap.range Q = ⊤ :=
    LinearMap.range_eq_top.mpr hQsurj
  have hsource : Module.finrank ℝ (Fin 5 → R) = 15 := by
    rw [Module.finrank_pi_fintype, hR]
    norm_num
  have hresiduePos : 0 < Module.finrank ℝ (R ⧸ m.asIdeal) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨1, one_ne_zero⟩
  have htarget : 5 ≤ Module.finrank ℝ (Fin 5 → R ⧸ m.asIdeal) := by
    rw [Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_five]
    omega
  have hrankNullity := Q.finrank_range_add_finrank_ker
  rw [hQrange, finrank_top, hsource] at hrankNullity
  change Module.finrank ℝ (LinearMap.ker Q) ≤ 10
  omega

/-- An eleven-dimensional real space of algebra-valued coefficient vectors
cannot vanish at any maximal residue of a three-dimensional real algebra. -/
theorem exists_mem_maximalResidueVector_ne_zero_of_eleven_three
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (hR : Module.finrank ℝ R = 3)
    (C : Submodule ℝ (Fin 5 → R))
    (hC : 11 ≤ Module.finrank ℝ C)
    (m : MaximalSpectrum R) :
    ∃ c : Fin 5 → R, c ∈ C ∧ maximalResidueVector m c ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  let q := (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
  let Q := q.compLeft (Fin 5)
  have hkerDim : Module.finrank ℝ (LinearMap.ker Q) ≤ 10 :=
    finrank_ker_maximalResidueVector_le_ten_of_finrank_three hR m
  have hnotle : ¬ C ≤ LinearMap.ker Q := by
    intro hle
    have hmono := Submodule.finrank_mono hle
    omega
  obtain ⟨c, hc, hcNotKer⟩ := SetLike.not_le_iff_exists.mp hnotle
  refine ⟨c, hc, ?_⟩
  intro hzero
  apply hcNotKer
  rw [LinearMap.mem_ker]
  simpa [Q, q, maximalResidueVector] using hzero

private theorem finrank_map_add_finrank_inf_ker_quadratic_essential
    {K V Y : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y]
    (A : Submodule K V) [FiniteDimensional K A]
    (φ : V →ₗ[K] Y) :
    Module.finrank K (A.map φ) +
        Module.finrank K ↥(A ⊓ LinearMap.ker φ) =
      Module.finrank K A := by
  have h := (φ.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hcomap : (LinearMap.ker φ).comap A.subtype =
      (A ⊓ LinearMap.ker φ).comap A.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

/-- The rank-three numerical two-map count: a fourteen-dimensional invisible
product forces eleven independent exact quadratic classes. -/
theorem eleven_le_finrank_map_ker_of_thirty_fifteen_eighteen_fourteen
    {K X Y D : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hX : Module.finrank K X = 30)
    (hE : Module.finrank K (LinearMap.range E) = 15)
    (hT : Module.finrank K (LinearMap.range T) ≤ 18)
    (hTE : 14 ≤ Module.finrank K ((LinearMap.ker E).map T)) :
    11 ≤ Module.finrank K ((LinearMap.ker T).map E) := by
  have hTnull := T.finrank_range_add_finrank_ker
  have hEnull := E.finrank_range_add_finrank_ker
  have hMapT := finrank_map_add_finrank_inf_ker_quadratic_essential
    (LinearMap.ker T) E
  have hMapE := finrank_map_add_finrank_inf_ker_quadratic_essential
    (LinearMap.ker E) T
  rw [inf_comm (LinearMap.ker E) (LinearMap.ker T)] at hMapE
  omega

/-- A fourteen-dimensional product with the quadratic apolar kernel gives
eleven independent exact quadratic-syzygy classes in essential `(3,3)`. -/
theorem eleven_le_finrank_flatQuadraticSyzygyClassSpace_of_product_ge_fourteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hproduct : 14 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoTwo hflat)))) :
    11 ≤ Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu) := by
  let lambda := residualFunctional B p u
  let T := indexedFormMulMap (b := 2) (admissiblePointCubics u hu)
  let E := flatRhoTwoVector hflat
  have hX : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  have hE : Module.finrank ℝ (LinearMap.range E) = 15 := by
    have hrange : LinearMap.range E = ⊤ :=
      LinearMap.range_eq_top.mpr (flatRhoTwoVector_surjective hflat)
    letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
      instModuleFiniteFlatOperatorAlgebra hflat
    letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
      Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
    rw [hrange, finrank_top, Module.finrank_pi_fintype,
      finrank_flatOperatorAlgebra hflat, h2]
    norm_num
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
  have hT : Module.finrank ℝ (LinearMap.range T) ≤ 18 := by
    rw [← hK5]
    exact Submodule.finrank_mono hTrangeLe
  have hTE : 14 ≤ Module.finrank ℝ ((LinearMap.ker E).map T) := by
    change 14 ≤ Module.finrank ℝ
      ((LinearMap.ker (flatRhoTwoVector hflat)).map
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    rw [map_quadraticCoefficientKernel_eq_product hflat u hu]
    exact hproduct
  simpa [flatQuadraticSyzygyClassSpace, T, E] using
    eleven_le_finrank_map_ker_of_thirty_fifteen_eighteen_fourteen
      T E hX hE hT hTE

/-- Eleven exact quadratic classes give a nonzero honest universal residue
at every maximal ideal of an essential flat `(3,3)` algebra. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_eleven_quadraticClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hdim : 11 ≤ Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu)) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  have hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  intro m
  obtain ⟨c, hcClass, hcResidue⟩ :=
    @exists_mem_maximalResidueVector_ne_zero_of_eleven_three
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (instModuleFiniteFlatOperatorAlgebra hflat)
      hR (flatQuadraticSyzygyClassSpace hflat u hu) hdim m
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, hcResidue⟩
  apply Submodule.subset_span
  exact ⟨⟨c, hcUniversal⟩, rfl⟩

/-- Combined lower-degree endpoint. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticProduct_ge_fourteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hproduct : 14 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoTwo hflat)))) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_eleven_quadraticClasses
    hu ell hflat h1 h2
  exact eleven_le_finrank_flatQuadraticSyzygyClassSpace_of_product_ge_fourteen
    hu hfocp ell hflat h1 h2 hproduct

/-! ## Sharper pointwise range-fiber endpoint -/

/-- A maximal ideal, regarded only as a real subspace.  This avoids mixing
the custom flat-algebra module instance with quotient-ring instances. -/
def maximalIdealRealSubmodule
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Submodule ℝ (FlatOperatorAlgebra hflat) where
  carrier := m.asIdeal
  zero_mem' := m.asIdeal.zero_mem
  add_mem' := m.asIdeal.add_mem
  smul_mem' := by
    intro r x hx
    simpa [Algebra.smul_def] using
      m.asIdeal.mul_mem_left
        (algebraMap ℝ (FlatOperatorAlgebra hflat) r) hx

/-- Quadratic restriction modulo the underlying real subspace of a maximal
ideal, applied in each of the five coefficient coordinates. -/
def flatQuadraticMaximalRealQuotientVectorMap
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    letI : HasQuotient (FlatOperatorAlgebra hflat)
        (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
      Submodule.hasQuotient
    (Fin 5 → Form 2) →ₗ[ℝ]
      (Fin 5 → (FlatOperatorAlgebra hflat ⧸
        maximalIdealRealSubmodule m)) := by
  letI : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  exact ((Submodule.mkQ (maximalIdealRealSubmodule m)).comp
    (flatRhoTwo hflat)).compLeft (Fin 5)

/-- The real-quotient evaluation is onto. -/
theorem flatQuadraticMaximalRealQuotientVectorMap_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Function.Surjective (flatQuadraticMaximalRealQuotientVectorMap m) := by
  intro d
  choose r hr using fun i : Fin 5 ↦
    Submodule.mkQ_surjective (maximalIdealRealSubmodule m) (d i)
  choose f hf using fun i : Fin 5 ↦ flatRhoTwo_surjective hflat (r i)
  refine ⟨f, ?_⟩
  funext i
  change Submodule.mkQ (maximalIdealRealSubmodule m)
    (flatRhoTwo hflat (f i)) = d i
  rw [hf i, hr i]

/-- Vanishing in the real quotient is exactly coordinatewise membership in
the original maximal ideal. -/
theorem mem_ker_flatQuadraticMaximalRealQuotientVectorMap_iff
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (f : Fin 5 → Form 2) :
    f ∈ LinearMap.ker (flatQuadraticMaximalRealQuotientVectorMap m) ↔
      ∀ i : Fin 5, flatRhoTwo hflat (f i) ∈ m.asIdeal := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf i
    have hi := congrFun hf i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoTwo hflat (f i)) = 0 at hi
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
    exact hi
  · intro hf
    funext i
    change Submodule.mkQ (maximalIdealRealSubmodule m)
      (flatRhoTwo hflat (f i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hf i

/-- Generic sharp range-fiber count.  The loss of rank after restricting
coefficients to a fiber kernel must be smaller than the visible fiber rank. -/
theorem exists_ker_with_nonzero_evaluation_of_range_loss_lt
    {K X Y D : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hloss : Module.finrank K (LinearMap.range T) <
      Module.finrank K ((LinearMap.ker E).map T) +
        Module.finrank K (LinearMap.range E)) :
    ∃ x : X, T x = 0 ∧ E x ≠ 0 := by
  have hTnull := T.finrank_range_add_finrank_ker
  have hEnull := E.finrank_range_add_finrank_ker
  have hMapT := finrank_map_add_finrank_inf_ker_quadratic_essential
    (LinearMap.ker T) E
  have hMapE := finrank_map_add_finrank_inf_ker_quadratic_essential
    (LinearMap.ker E) T
  rw [inf_comm (LinearMap.ker E) (LinearMap.ker T)] at hMapE
  have hpos : 0 < Module.finrank K ((LinearMap.ker T).map E) := by
    omega
  obtain ⟨d, hdne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨x, hx, hxd⟩ := d.2
  refine ⟨x, LinearMap.mem_ker.mp hx, ?_⟩
  intro hzero
  apply hdne
  apply Subtype.ext
  rw [← hxd, hzero]
  rfl

/-- Concrete pointwise lower-degree condition: restricting quadratic
coefficients to vanish at a maximal residue loses at most four product
directions.  Since the five-coordinate residue target has real dimension at
least five, this guarantees a visible exact quadratic syzygy. -/
def HasEssentialFlat33QuadraticRangeLossFour
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) : Prop :=
  ∀ m : MaximalSpectrum (FlatOperatorAlgebra hflat),
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
          ((LinearMap.ker
              (flatQuadraticMaximalRealQuotientVectorMap m)).map
            (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))) + 4

/-- The pointwise range-loss-four bound supplies nonzero honest universal
residues throughout essential flat `(3,3)`. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticRangeLossFour
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (hloss : HasEssentialFlat33QuadraticRangeLossFour hflat u hu) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  intro m
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI quotientFlat : HasQuotient (FlatOperatorAlgebra hflat)
      (Submodule ℝ (FlatOperatorAlgebra hflat)) :=
    Submodule.hasQuotient
  let E := flatQuadraticMaximalRealQuotientVectorMap m
  let T := indexedFormMulMap (b := 2) (admissiblePointCubics u hu)
  have hEsurj : Function.Surjective E := by
    simpa [E] using flatQuadraticMaximalRealQuotientVectorMap_surjective m
  have hErange : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr hEsurj
  let qReal := Submodule.mkQ (maximalIdealRealSubmodule m)
  letI : Module.Finite ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) :=
    Module.Finite.of_surjective
      (hM := instModuleFiniteFlatOperatorAlgebra hflat) qReal
      (Submodule.mkQ_surjective (maximalIdealRealSubmodule m))
  have hresiduePos : 0 < Module.finrank ℝ
      (FlatOperatorAlgebra hflat ⧸ maximalIdealRealSubmodule m) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨Submodule.mkQ (maximalIdealRealSubmodule m) 1, ?_⟩
    intro hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact ((Ideal.ne_top_iff_one _).mp m.isMaximal.ne_top) hzero
  have hErangeFive : 5 ≤ Module.finrank ℝ (LinearMap.range E) := by
    rw [hErange, finrank_top, Module.finrank_pi_fintype]
    simp only [Fin.sum_univ_five]
    omega
  have hloss' : Module.finrank ℝ (LinearMap.range T) ≤
      Module.finrank ℝ ((LinearMap.ker E).map T) + 4 := by
    simpa [T, E] using hloss m
  have hstrict : Module.finrank ℝ (LinearMap.range T) <
      Module.finrank ℝ ((LinearMap.ker E).map T) +
        Module.finrank ℝ (LinearMap.range E) := by
    omega
  obtain ⟨f, hfT, hfE⟩ :=
    exists_ker_with_nonzero_evaluation_of_range_loss_lt T E hstrict
  let c := flatRhoTwoVector hflat f
  have hcClass : c ∈ flatQuadraticSyzygyClassSpace hflat u hu := by
    exact ⟨f, LinearMap.mem_ker.mpr hfT, rfl⟩
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    essentialFlat33_flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, ?_⟩
  · apply Submodule.subset_span
    exact ⟨⟨c, hcUniversal⟩, rfl⟩
  · intro hzero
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

end TernarySextic
