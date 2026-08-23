import TernarySextic.TernarySexticProof.BinaryFlat22RhoOneSurjective
import TernarySextic.TernarySexticProof.BinaryFlat22NonrealRangeFiber
import TernarySextic.TernarySexticProof.HessianNullUniversalResidues
import TernarySextic.TernarySexticProof.FlatRankOneInterpolationProduct

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace TernarySextic

/-! # A quadratic-syzygy dimension endpoint for flat `(2,2)`

In Hilbert pair `(2,2)`, every flat-algebra element has a linear
representative.  Consequently every exact syzygy with quadratic
coefficients already gives an element of the universal cubic-syzygy module.

This lowers the unresolved rank-two calculation by one coefficient degree.
It is enough to prove that the real space of quadratic syzygy classes has
dimension at least six.  Indeed, at a maximal ideal of a two-dimensional
real algebra the coordinatewise residue kernel in five coordinates has
dimension at most five. -/

/-- Flat classes represented by exact quadratic-coefficient syzygies. -/
def flatQuadraticSyzygyClassSpace
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    Submodule ℝ (Fin 5 → FlatOperatorAlgebra hflat) :=
  (LinearMap.ker
      (indexedFormMulMap (b := 2) (admissiblePointCubics u hu))).map
    (flatRhoTwoVector hflat)

/-- In flat `(2,2)`, every quadratic syzygy class is already universal. -/
theorem flatQuadraticSyzygyClassSpace_le_universal
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    flatQuadraticSyzygyClassSpace hflat u hu ≤
      (universalFlatCubicSyzygySubmodule hflat u hu).restrictScalars ℝ := by
  rintro c ⟨s, hs, rfl⟩
  exact flatRhoTwoVector_mem_universal_of_quadraticSyzygy_of_surjective
    hu hflat s hs
      (flatRhoOne_surjective_of_hilbert_one_two hflat h1 h2)

/-- The kernel of coordinatewise reduction at any maximal ideal has real
dimension at most five when the source algebra has real dimension two. -/
theorem finrank_ker_maximalResidueVector_le_five_of_finrank_two
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (hR : Module.finrank ℝ R = 2) (m : MaximalSpectrum R) :
    letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    Module.finrank ℝ
      (LinearMap.ker
        ((Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap.compLeft
          (Fin 5))) ≤ 5 := by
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
  have hsource : Module.finrank ℝ (Fin 5 → R) = 10 := by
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
  change Module.finrank ℝ (LinearMap.ker Q) ≤ 5
  omega

/-- A six-dimensional real subspace of five algebra-valued coordinates
cannot vanish after reduction at a maximal ideal of a two-dimensional real
algebra. -/
theorem exists_mem_maximalResidueVector_ne_zero_of_six_two
    {R : Type*} [CommRing R] [Algebra ℝ R] [Module.Finite ℝ R]
    (hR : Module.finrank ℝ R = 2)
    (C : Submodule ℝ (Fin 5 → R))
    (hC : 6 ≤ Module.finrank ℝ C)
    (m : MaximalSpectrum R) :
    ∃ c : Fin 5 → R, c ∈ C ∧ maximalResidueVector m c ≠ 0 := by
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (R ⧸ m.asIdeal) := inferInstance
  let q := (Ideal.Quotient.mkₐ ℝ m.asIdeal).toLinearMap
  let Q := q.compLeft (Fin 5)
  have hkerDim : Module.finrank ℝ (LinearMap.ker Q) ≤ 5 :=
    finrank_ker_maximalResidueVector_le_five_of_finrank_two hR m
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

/-- Coordinatewise quadratic flat restriction is onto. -/
theorem flatRhoTwoVector_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    Function.Surjective (flatRhoTwoVector hflat) := by
  intro c
  choose f hf using fun i : Fin 5 ↦ flatRhoTwo_surjective hflat (c i)
  refine ⟨f, ?_⟩
  funext i
  exact hf i

private theorem finrank_map_add_finrank_inf_ker_quadratic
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

/-- Generic two-map count behind the six-dimensional quadratic endpoint. -/
theorem six_le_finrank_map_ker_of_thirty_ten_nineteen_fifteen
    {K X Y D : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hX : Module.finrank K X = 30)
    (hE : Module.finrank K (LinearMap.range E) = 10)
    (hT : Module.finrank K (LinearMap.range T) ≤ 19)
    (hTE : 15 ≤ Module.finrank K ((LinearMap.ker E).map T)) :
    6 ≤ Module.finrank K ((LinearMap.ker T).map E) := by
  have hTnull := T.finrank_range_add_finrank_ker
  have hEnull := E.finrank_range_add_finrank_ker
  have hMapT := finrank_map_add_finrank_inf_ker_quadratic
    (LinearMap.ker T) E
  have hMapE := finrank_map_add_finrank_inf_ker_quadratic
    (LinearMap.ker E) T
  rw [inf_comm (LinearMap.ker E) (LinearMap.ker T)] at hMapE
  omega

/-- The quadratic coefficient kernel is the coordinatewise quadratic
apolar kernel. -/
theorem ker_flatRhoTwoVector_eq_pi
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    LinearMap.ker (flatRhoTwoVector hflat) =
      Submodule.pi Set.univ
        (fun _ : Fin 5 ↦ LinearMap.ker (flatRhoTwo hflat)) := by
  ext v
  constructor
  · intro hv i _hi
    rw [LinearMap.mem_ker] at hv
    change flatRhoTwo hflat (v i) = 0
    exact congrFun hv i
  · intro hv
    rw [LinearMap.mem_ker]
    funext i
    exact LinearMap.mem_ker.mp (hv i (Set.mem_univ i))

/-- Exact identification of the invisible quadratic-coefficient products. -/
theorem map_quadraticCoefficientKernel_eq_product
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (u : RankFiveVec) (hu : IsAdmissiblePoint u) :
    (LinearMap.ker (flatRhoTwoVector hflat)).map
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
      submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoTwo hflat)) := by
  rw [ker_flatRhoTwoVector_eq_pi]
  exact map_indexedFormMulMap_piSubmodule_eq_submoduleProduct
    (admissiblePointCubics u hu) (LinearMap.ker (flatRhoTwo hflat))

/-- A fifteen-dimensional product with the quadratic apolar kernel forces
six independent exact quadratic syzygy classes. -/
theorem six_le_finrank_flatQuadraticSyzygyClassSpace_of_product_ge_fifteen
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hfocp : IsFOCP B p u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hproduct : 15 ≤ Module.finrank ℝ
      (submoduleProduct
        (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
        (LinearMap.ker (flatRhoTwo hflat)))) :
    6 ≤ Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu) := by
  let lambda := residualFunctional B p u
  let T := indexedFormMulMap (b := 2) (admissiblePointCubics u hu)
  let E := flatRhoTwoVector hflat
  have hX : Module.finrank ℝ (Fin 5 → Form 2) = 30 := by
    rw [Module.finrank_pi_fintype, finrank_form_two]
    norm_num
  have hE : Module.finrank ℝ (LinearMap.range E) = 10 := by
    have hrange : LinearMap.range E = ⊤ :=
      LinearMap.range_eq_top.mpr (flatRhoTwoVector_surjective hflat)
    letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
      instModuleFiniteFlatOperatorAlgebra hflat
    letI : Module.Free ℝ (FlatOperatorAlgebra hflat) :=
      Module.Free.of_divisionRing ℝ (FlatOperatorAlgebra hflat)
    rw [hrange, finrank_top, Module.finrank_pi_fintype,
      finrank_flatOperatorAlgebra hflat, h2]
    norm_num
  have hK5 : Module.finrank ℝ (leftApolarKernel lambda 5 1) = 19 := by
    have h5 : apolarHilbertValue lambda 5 1 = 2 := by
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
  have hT : Module.finrank ℝ (LinearMap.range T) ≤ 19 := by
    rw [← hK5]
    exact Submodule.finrank_mono hTrangeLe
  have hTE : 15 ≤ Module.finrank ℝ ((LinearMap.ker E).map T) := by
    change 15 ≤ Module.finrank ℝ
      ((LinearMap.ker (flatRhoTwoVector hflat)).map
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)))
    rw [map_quadraticCoefficientKernel_eq_product hflat u hu]
    exact hproduct
  simpa [flatQuadraticSyzygyClassSpace, T, E] using
    six_le_finrank_map_ker_of_thirty_ten_nineteen_fifteen
      T E hX hE hT hTE

/-- Six independent quadratic syzygy classes force a nonzero honest
universal residue at every maximal ideal of the flat `(2,2)` algebra. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_six_quadraticClasses
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hdim : 6 ≤ Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu)) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  have hR : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 2 := by
    rw [finrank_flatOperatorAlgebra hflat, h2]
  intro m
  obtain ⟨c, hcClass, hcResidue⟩ :=
    @exists_mem_maximalResidueVector_ne_zero_of_six_two
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (instModuleFiniteFlatOperatorAlgebra hflat)
      hR (flatQuadraticSyzygyClassSpace hflat u hu) hdim m
  have hcUniversal : c ∈
      universalFlatCubicSyzygySubmodule hflat u hu :=
    flatQuadraticSyzygyClassSpace_le_universal
      hflat u hu h1 h2 hcClass
  refine ⟨maximalResidueVector m c, ?_, hcResidue⟩
  apply Submodule.subset_span
  exact ⟨⟨c, hcUniversal⟩, rfl⟩

end TernarySextic
