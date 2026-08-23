import TernarySextic.TernarySexticProof.BinaryFlatSaturatedSyzygyUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Linear representatives in the flat `(2,2)` branch

For a flat Lefschetz form, the degree-two-to-three colon equality propagates
one step down: if `ell * x` is in the degree-two apolar kernel, then
`x * y` is in that kernel for every linear `y`, hence `x` is already in the
degree-one apolar kernel.  When the first two Hilbert values are both two,
rank-nullity then shows that every element of the flat operator algebra has
a degree-one representative.

This supplies the exact surjectivity hypothesis required by
`flatRhoThreeVector_restoreQuadratic_mem_universal_of_surjective`. -/

open scoped BigOperators

/-- Multiplication by `ell` from degree one into the degree-two apolar
quotient. -/
def flatLinearProductMap
    (lambda : ApolarFunctional) (ell : Form 1) :
    Form 1 →ₗ[ℝ] ApolarPieceTwo lambda :=
  (apolarPieceTwoMk lambda).comp (formMulRight (a := 1) ell)

/-- The degree-one colon of the quadratic apolar kernel by `ell`. -/
def flatApolarColon12
    (lambda : ApolarFunctional) (ell : Form 1) :
    Submodule ℝ (Form 1) :=
  (leftApolarKernel lambda 2 4).comap (formMulRight (a := 1) ell)

theorem leftApolarKernel_one_le_flatApolarColon12
    (lambda : ApolarFunctional) (ell : Form 1) :
    leftApolarKernel lambda 1 5 ≤ flatApolarColon12 lambda ell := by
  intro x hx
  exact formMul_mem_leftApolarKernel x ell hx

/-- Flatness in degrees two and three forces the preceding degree-one colon
equality. -/
theorem flatApolarColon12_eq_of_flat
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    flatApolarColon12 lambda ell = leftApolarKernel lambda 1 5 := by
  apply le_antisymm
  · intro x hx
    change formMul x ell ∈ leftApolarKernel lambda 2 4 at hx
    have hcolon23 : flatApolarColon23 lambda ell =
        leftApolarKernel lambda 2 4 :=
      (flatLefschetzMap_injective_iff_colon_eq lambda ell).mp hflat.1
    have hxMul (y : Form 1) :
        formMul x y ∈ leftApolarKernel lambda 2 4 := by
      have hbase : formMul (formMul x ell) y ∈
          leftApolarKernel lambda 3 3 :=
        formMul_mem_leftApolarKernel (formMul x ell) y hx
      have heq : formMul (formMul x y) ell =
          formMul (formMul x ell) y := by
        apply Subtype.ext
        simp only [formMul_val]
        ring
      have hcolonMem : formMul x y ∈ flatApolarColon23 lambda ell := by
        change formMul (formMul x y) ell ∈
          leftApolarKernel lambda 3 3
        rw [heq]
        exact hbase
      rw [hcolon23] at hcolonMem
      exact hcolonMem
    rw [mem_leftApolarKernel]
    intro g
    have hg : g ∈ submoduleProduct
        (⊤ : Submodule ℝ (Form 1)) (⊤ : Submodule ℝ (Form 4)) := by
      rw [submoduleProduct_top_eq_top 1 4]
      trivial
    induction hg using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨yf, rfl⟩ := hf
        simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using
          (mem_leftApolarKernel.mp (hxMul yf.1) yf.2)
    | zero => simp
    | add f g _hf _hg hfzero hgzero =>
        change lambda (x.1 * (f.1 + g.1)) = 0
        rw [mul_add, map_add, hfzero, hgzero, add_zero]
    | smul r f _hf hfzero =>
        change lambda (x.1 * (r • f.1)) = 0
        rw [show x.1 * (r • f.1) = r • (x.1 * f.1) by
          simp only [MvPolynomial.smul_eq_C_mul]
          ring, map_smul, hfzero, smul_zero]
  · exact leftApolarKernel_one_le_flatApolarColon12 lambda ell

theorem ker_flatLinearProductMap
    (lambda : ApolarFunctional) (ell : Form 1) :
    LinearMap.ker (flatLinearProductMap lambda ell) =
      flatApolarColon12 lambda ell := by
  ext x
  rw [LinearMap.mem_ker]
  change apolarPieceTwoMk lambda (formMul x ell) = 0 ↔
    formMul x ell ∈ leftApolarKernel lambda 2 4
  exact Submodule.Quotient.mk_eq_zero _

/-- Linear generator classes evaluate to multiplication by `ell` in the
degree-two apolar quotient. -/
@[simp] theorem flatOperatorEvaluation_flatRhoOne
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) (x : Form 1) :
    flatOperatorEvaluation hflat (flatRhoOne hflat x) =
      flatLinearProductMap lambda ell x := by
  change flatMultiplicationOperator hflat x (flatBaseVector ell) =
    apolarPieceTwoMk lambda (formMul x ell)
  apply hflat.1
  rw [flatLefschetzMap_flatMultiplicationOperator]
  change apolarPieceThreeMk lambda (formMul (formMul ell ell) x) =
    apolarPieceThreeMk lambda (formMul (formMul x ell) ell)
  congr 1
  apply Subtype.ext
  simp only [formMul_val]
  ring

/-- Surjectivity of degree-one multiplication into the degree-two quotient
implies surjectivity of the degree-one flat quotient map. -/
theorem flatRhoOne_surjective_of_flatLinearProductMap_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (hsurj : Function.Surjective (flatLinearProductMap lambda ell)) :
    Function.Surjective (flatRhoOne hflat) := by
  intro r
  obtain ⟨x, hx⟩ := hsurj (flatOperatorEvaluation hflat r)
  refine ⟨x, ?_⟩
  apply flatOperatorEvaluation_injective hflat
  rw [flatOperatorEvaluation_flatRhoOne]
  exact hx

/-- In Hilbert pair `(2,2)`, multiplication by a flat form from degree one
to degree two is onto. -/
theorem flatLinearProductMap_surjective_of_hilbert_one_two
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    Function.Surjective (flatLinearProductMap lambda ell) := by
  have hKdim : Module.finrank ℝ (leftApolarKernel lambda 1 5) = 1 := by
    have hrankNullity :=
      (apolarPairingAt lambda 1 5).finrank_range_add_finrank_ker
    change apolarHilbertValue lambda 1 5 +
        Module.finrank ℝ (leftApolarKernel lambda 1 5) =
      Module.finrank ℝ (Form 1) at hrankNullity
    rw [h1, finrank_form_one] at hrankNullity
    omega
  have hker : Module.finrank ℝ
      (LinearMap.ker (flatLinearProductMap lambda ell)) = 1 := by
    rw [ker_flatLinearProductMap, flatApolarColon12_eq_of_flat hflat,
      hKdim]
  have hrankNullity :=
    (flatLinearProductMap lambda ell).finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ
      (LinearMap.range (flatLinearProductMap lambda ell)) = 2 := by
    rw [hker, finrank_form_one] at hrankNullity
    omega
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  calc
    Module.finrank ℝ (LinearMap.range (flatLinearProductMap lambda ell)) =
        2 := hrange
    _ = Module.finrank ℝ (ApolarPieceTwo lambda) := by
      rw [finrank_apolarPieceTwo_eq_hilbert, h2]

/-- Every element of the flat operator algebra has a linear representative
in the flat `(2,2)` branch. -/
theorem flatRhoOne_surjective_of_hilbert_one_two
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    Function.Surjective (flatRhoOne hflat) := by
  apply flatRhoOne_surjective_of_flatLinearProductMap_surjective hflat
  exact flatLinearProductMap_surjective_of_hilbert_one_two hflat h1 h2

/-- The kernel of the degree-one flat quotient map is exactly the
degree-one apolar kernel.  This is the degree-one version of
`flatRhoTwo_eq_zero_iff`, using flatness to identify the preceding colon. -/
theorem ker_flatRhoOne_eq_leftApolarKernel
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell) :
    LinearMap.ker (flatRhoOne hflat) =
      leftApolarKernel lambda 1 5 := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have heval := congrArg (flatOperatorEvaluation hflat) hx
    rw [flatOperatorEvaluation_flatRhoOne, map_zero] at heval
    have hxColon : x ∈ flatApolarColon12 lambda ell := by
      rw [← ker_flatLinearProductMap]
      exact (LinearMap.mem_ker).mpr heval
    rwa [flatApolarColon12_eq_of_flat hflat] at hxColon
  · intro hx
    apply flatOperatorEvaluation_injective hflat
    rw [flatOperatorEvaluation_flatRhoOne, map_zero]
    apply (LinearMap.mem_ker).mp
    rw [ker_flatLinearProductMap,
      flatApolarColon12_eq_of_flat hflat]
    exact hx

/-- In the binary flat `(2,2)` branch, restricting the degree-one quotient
map to the chosen essential-variable complement is a linear equivalence. -/
def flatRhoOneEssentialEquivOfHilbertOneTwo
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2) :
    essentialLinearSpace lambda ≃ₗ[ℝ] FlatOperatorAlgebra hflat := by
  let f := (flatRhoOne hflat).domRestrict
    (essentialLinearSpace lambda)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hdiff : f (x - y) = 0 := by
      calc
        f (x - y) = f x - f y := map_sub f x y
        _ = 0 := sub_eq_zero.mpr hxy
    have hdiffKernel : ((x - y : essentialLinearSpace lambda) : Form 1) ∈
          leftApolarKernel lambda 1 5 := by
      rw [← ker_flatRhoOne_eq_leftApolarKernel hflat]
      exact hdiff
    have hdiffZero : ((x - y : essentialLinearSpace lambda) : Form 1) = 0 :=
      Submodule.disjoint_def.mp
        (essentialLinearSpace_isCompl lambda).disjoint.symm
        (((x - y : essentialLinearSpace lambda) : Form 1))
        (x - y).2 hdiffKernel
    exact Subtype.ext (sub_eq_zero.mp hdiffZero)
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨z, hz⟩ :=
      flatRhoOne_surjective_of_hilbert_one_two hflat h1 h2 r
    have hzMem : z ∈ leftApolarKernel lambda 1 5 ⊔
        essentialLinearSpace lambda := by
      rw [apolarKernel_sup_essentialLinearSpace]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hzMem with ⟨k, hk, w, hw, hkw⟩
    have hkZero : flatRhoOne hflat k = 0 := by
      apply (LinearMap.mem_ker).mp
      rw [ker_flatRhoOne_eq_leftApolarKernel hflat]
      exact hk
    refine ⟨⟨w, hw⟩, ?_⟩
    change flatRhoOne hflat w = r
    calc
      flatRhoOne hflat w = flatRhoOne hflat (k + w) := by
        symm
        rw [map_add, hkZero]
        exact zero_add _
      _ = flatRhoOne hflat z := congrArg (flatRhoOne hflat) hkw
      _ = r := hz
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] theorem flatRhoOneEssentialEquivOfHilbertOneTwo_apply
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (h1 : apolarHilbertValue lambda 1 5 = 2)
    (h2 : apolarHilbertValue lambda 2 4 = 2)
    (x : essentialLinearSpace lambda) :
    flatRhoOneEssentialEquivOfHilbertOneTwo hflat h1 h2 x =
      flatRhoOne hflat x := by
  unfold flatRhoOneEssentialEquivOfHilbertOneTwo
  rfl

end TernarySextic
