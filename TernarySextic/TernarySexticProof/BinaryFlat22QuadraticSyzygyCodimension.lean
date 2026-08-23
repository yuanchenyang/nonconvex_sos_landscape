import TernarySextic.TernarySexticProof.BinaryFlat22QuadraticSyzygyDimension

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

namespace TernarySextic

/-! # The exact quadratic-syzygy codimension identity

The absolute product estimate `dim (L · ker rho₂) ≥ 15` is stronger than
needed.  Rank-nullity gives the exact formula

`dim(quadratic syzygy classes) + dim(L · S₂)
  = 10 + dim(L · ker rho₂)`.

Thus the six-dimensional universal-residue endpoint follows whenever the
invisible product has codimension at most four in the full degree-five
product. -/

private theorem finrank_map_add_finrank_inf_ker_codimension
    {K V Y : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y]
    (A : Submodule K V) [FiniteDimensional K A]
    (phi : V →ₗ[K] Y) :
    Module.finrank K (A.map phi) +
        Module.finrank K ↥(A ⊓ LinearMap.ker phi) =
      Module.finrank K A := by
  have h := (phi.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hcomap : (LinearMap.ker phi).comap A.subtype =
      (A ⊓ LinearMap.ker phi).comap A.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

/-- Exact dimension identity for a pair of maps with a thirty-dimensional
source and a ten-dimensional evaluation range. -/
theorem finrank_map_ker_add_finrank_range_eq_ten_add_invisibleImage
    {K X Y D : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D]
    (T : X →ₗ[K] Y) (E : X →ₗ[K] D)
    (hX : Module.finrank K X = 30)
    (hE : Module.finrank K (LinearMap.range E) = 10) :
    Module.finrank K ((LinearMap.ker T).map E) +
        Module.finrank K (LinearMap.range T) =
      10 + Module.finrank K ((LinearMap.ker E).map T) := by
  have hTnull := T.finrank_range_add_finrank_ker
  have hEnull := E.finrank_range_add_finrank_ker
  have hMapT := finrank_map_add_finrank_inf_ker_codimension
    (LinearMap.ker T) E
  have hMapE := finrank_map_add_finrank_inf_ker_codimension
    (LinearMap.ker E) T
  rw [inf_comm (LinearMap.ker E) (LinearMap.ker T)] at hMapE
  omega

/-- In the flat quadratic setup, the exact-syzygy class dimension is the
ten-dimensional coefficient allowance minus the codimension of the
invisible product in the full degree-five factor product. -/
theorem finrank_flatQuadraticSyzygyClassSpace_add_fullProduct_eq
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2) :
    Module.finrank ℝ (flatQuadraticSyzygyClassSpace hflat u hu) +
        Module.finrank ℝ
          (LinearMap.range
            (indexedFormMulMap (b := 2)
              (admissiblePointCubics u hu))) =
      10 + Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) := by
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
  have hid :=
    finrank_map_ker_add_finrank_range_eq_ten_add_invisibleImage
      T E hX hE
  change Module.finrank ℝ ((LinearMap.ker T).map E) +
      Module.finrank ℝ (LinearMap.range T) = _
  rw [← map_quadraticCoefficientKernel_eq_product hflat u hu]
  exact hid

/-- Codimension at most four of the invisible quadratic product is the
sharp dimension hypothesis needed for six universal quadratic-syzygy
classes. -/
theorem six_le_finrank_flatQuadraticSyzygyClassSpace_of_product_codim_le_four
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hcodim : Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2)
            (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 4) :
    6 ≤ Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu) := by
  have hid :=
    finrank_flatQuadraticSyzygyClassSpace_add_fullProduct_eq
      hu ell hflat h2
  omega

/-- The codimension-four form directly supplies a nonzero honest universal
residue at every maximal ideal. -/
theorem hasNonzeroUniversalFlatCubicSyzygyResidues_of_quadraticProductCodim
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 2)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hcodim : Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2)
            (admissiblePointCubics u hu))) ≤
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 4) :
    HasNonzeroUniversalFlatCubicSyzygyResidues hu ell hflat := by
  apply hasNonzeroUniversalFlatCubicSyzygyResidues_of_six_quadraticClasses
    hu ell hflat h1 h2
  exact
    six_le_finrank_flatQuadraticSyzygyClassSpace_of_product_codim_le_four
      hu ell hflat h2 hcodim

/-- The only numerical branch not covered by codimension four has exactly
five quadratic exact classes.  Since a real maximal-residue kernel can also
have dimension five, no dimension-only refinement can resolve this case. -/
theorem finrank_flatQuadraticSyzygyClassSpace_eq_five_of_product_codim_five
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 2)
    (hcodim : Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2)
            (admissiblePointCubics u hu))) =
      Module.finrank ℝ
        (submoduleProduct
          (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
          (LinearMap.ker (flatRhoTwo hflat))) + 5) :
    Module.finrank ℝ
      (flatQuadraticSyzygyClassSpace hflat u hu) = 5 := by
  have hid :=
    finrank_flatQuadraticSyzygyClassSpace_add_fullProduct_eq
      hu ell hflat h2
  omega

end TernarySextic
