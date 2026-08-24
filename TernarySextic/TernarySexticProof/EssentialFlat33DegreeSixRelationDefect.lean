import TernarySextic.TernarySexticProof.EssentialFlat33DegreeSixInterpolationCriterion
import TernarySextic.TernarySexticProof.FiveCubicQuotientKoszulStrand

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # The exact degree-six relation defect

The all-augmented-relations interpolation statement is stronger than the
socle-selected statement needed in the final proof.  This file computes its
remaining defect without assuming saturation.  For a surjective restriction
map `E`, a product map `T`, and a target relation space `U`, the excess of
`T (E⁻¹ U)` over `T (ker E)` is exactly the codimension in `U` of the
restrictions of honest `T`-relations.

The additive formula is useful in characteristic zero because it avoids
truncated natural-number subtraction.  Its specialization below shows that
the only term not controlled by the five-cubic Hilbert-function calculation
is the intersection of the augmented relation space with the honest cubic
syzygy restriction image.
-/

section LinearAlgebra

variable {F V Q W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup Q] [Module F Q]
  [AddCommGroup W] [Module F W]

private theorem finrank_map_add_finrank_inf_ker_relationDefect
    (A : Submodule F V) (phi : V →ₗ[F] W) :
    Module.finrank F (A.map phi) +
        Module.finrank F ↥(A ⊓ LinearMap.ker phi) =
      Module.finrank F A := by
  have h := (phi.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hcomap : (LinearMap.ker phi).comap A.subtype =
      (A ⊓ LinearMap.ker phi).comap A.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [hcomap,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

/-- Exact dimension identity for a restriction/product square.  The term
`U ⊓ (ker T).map E` is the part of the prescribed relation space already
realized by restrictions of honest product relations. -/
theorem finrank_preimage_product_add_finrank_honestIntersection
    (E : V →ₗ[F] Q) (hE : Function.Surjective E)
    (T : V →ₗ[F] W) (U : Submodule F Q) :
    Module.finrank F ((U.comap E).map T) +
        Module.finrank F ↥(U ⊓ (LinearMap.ker T).map E) =
      Module.finrank F ((LinearMap.ker E).map T) +
        Module.finrank F U := by
  let A : Submodule F V := LinearMap.ker E
  let B : Submodule F V := U.comap E
  let D : Submodule F V := B ⊓ LinearMap.ker T
  have hAB : A ≤ B := by
    intro v hv
    change E v ∈ U
    rw [LinearMap.mem_ker.mp hv]
    exact U.zero_mem
  have hBE : B.map E = U := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · intro q hq
      obtain ⟨v, rfl⟩ := hE q
      exact ⟨v, hq, rfl⟩
  have hDE : D.map E = U ⊓ (LinearMap.ker T).map E := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨hv.1, ⟨v, hv.2, rfl⟩⟩
    · rintro q ⟨hqU, v, hvT, rfl⟩
      exact ⟨v, ⟨hqU, hvT⟩, rfl⟩
  have hBkerE : B ⊓ LinearMap.ker E = A := by
    exact inf_eq_right.mpr hAB
  have hDkerE : D ⊓ LinearMap.ker E = A ⊓ LinearMap.ker T := by
    ext v
    simp only [Submodule.mem_inf, D, A, B]
    constructor
    · rintro ⟨⟨_hvB, hvT⟩, hvE⟩
      exact ⟨hvE, hvT⟩
    · rintro ⟨hvE, hvT⟩
      have hvB : E v ∈ U := by
        change E v ∈ U
        rw [LinearMap.mem_ker.mp hvE]
        exact U.zero_mem
      exact ⟨⟨hvB, hvT⟩, hvE⟩
  have hBdim :=
    finrank_map_add_finrank_inf_ker_relationDefect B E
  have hDdim :=
    finrank_map_add_finrank_inf_ker_relationDefect D E
  have hAdim :=
    finrank_map_add_finrank_inf_ker_relationDefect A T
  have hBprod :=
    finrank_map_add_finrank_inf_ker_relationDefect B T
  rw [hBE, hBkerE] at hBdim
  rw [hDE, hDkerE] at hDdim
  change Module.finrank F (B.map T) + Module.finrank F D =
    Module.finrank F B at hBprod
  change Module.finrank F (A.map T) +
    Module.finrank F ↥(A ⊓ LinearMap.ker T) =
      Module.finrank F A at hAdim
  change Module.finrank F (B.map T) +
      Module.finrank F ↥(U ⊓ (LinearMap.ker T).map E) =
    Module.finrank F (A.map T) + Module.finrank F U
  omega

/-- The desired image equality is equivalent to the honest-intersection
having the full dimension of `U`.  Unlike the original image equality, the
right side isolates the obstruction entirely in the fifteen-dimensional
restriction space. -/
theorem finrank_kernelProduct_eq_preimageProduct_iff_honestIntersection
    (E : V →ₗ[F] Q) (hE : Function.Surjective E)
    (T : V →ₗ[F] W) (U : Submodule F Q) :
    Module.finrank F ((LinearMap.ker E).map T) =
        Module.finrank F ((U.comap E).map T) ↔
      Module.finrank F ↥(U ⊓ (LinearMap.ker T).map E) =
        Module.finrank F U := by
  have hformula :=
    finrank_preimage_product_add_finrank_honestIntersection E hE T U
  constructor <;> intro h <;> omega

end LinearAlgebra

/-! ## Essential `(3,3)` specialization -/

/-- Exact additive dimension formula at the essential rank-three endpoint.
No saturation statement is used.  The intersection term is the smallest
remaining finite-dimensional quantity: augmented conormal relations which
are restrictions of honest cubic-coefficient syzygies. -/
theorem essentialFlat33_degreeSixRelationImage_add_honestIntersection
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1) :
    Module.finrank ℝ
          (((essentialFlat33AugmentedFactorRelationSpace hflat a s).comap
            (flatRhoThreeVector hflat)).map
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))) +
        Module.finrank ℝ
          ↥(essentialFlat33AugmentedFactorRelationSpace hflat a s ⊓
            (LinearMap.ker
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))).map
                  (flatRhoThreeVector hflat)) =
      Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))) +
        Module.finrank ℝ
          (essentialFlat33AugmentedFactorRelationSpace hflat a s) := by
  exact finrank_preimage_product_add_finrank_honestIntersection
    (flatRhoThreeVector hflat) (flatRhoThreeVector_surjective hflat)
    (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))
    (essentialFlat33AugmentedFactorRelationSpace hflat a s)

/-- Under the actual five-independent, gcd-free Hilbert--Burch hypotheses,
the established five-cubic Koszul calculation controls the preceding
degree-five strand, while the degree-six relation-image equality reduces
exactly to one intersection dimension in the flat restriction space.

The conclusion deliberately records both facts: the first is the
unconditional Hilbert-function input, and the second identifies the sole
unproved interpolation term rather than assuming it. -/
theorem essentialFlat33_fiveCubicShadow_and_degreeSixRelationDefect
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u)
    (huLI : LinearIndependent ℝ (admissiblePointCubics u hu))
    (hnoCommon : ¬ CubicSubspaceHasCommonLinearFactor
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu))))
    (hlinearShadow : Module.finrank ℝ
      (LinearMap.range
        (indexedFormMulMap (b := 1) (admissiblePointCubics u hu))) = 10)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Fin 3 → Form 1)
    (_ha : ∀ t : Fin 5,
      admissiblePointCubics u hu t =
        ∑ j : Fin 3, formMul
          (degreeTwoApolarQuadrics33
            (residualFunctional B p u) h2 j) (a t j))
    (s : Fin 2 → Fin 3 → Form 1)
    (_hs : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s) :
    Module.finrank ℝ
        (LinearMap.range
          (indexedFormMulMap (b := 2)
            (admissiblePointCubics u hu))) ≤ 16 ∧
      (Module.finrank ℝ
          ((LinearMap.ker (flatRhoThreeVector hflat)).map
            (indexedFormMulMap (b := 3)
              (admissiblePointCubics u hu))) =
        Module.finrank ℝ
          (((essentialFlat33AugmentedFactorRelationSpace hflat a s).comap
            (flatRhoThreeVector hflat)).map
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))) ↔
       Module.finrank ℝ
          ↥(essentialFlat33AugmentedFactorRelationSpace hflat a s ⊓
            (LinearMap.ker
              (indexedFormMulMap (b := 3)
                (admissiblePointCubics u hu))).map
                  (flatRhoThreeVector hflat)) =
        Module.finrank ℝ
          (essentialFlat33AugmentedFactorRelationSpace hflat a s)) := by
  constructor
  · let L : Submodule ℝ (Form 3) :=
      Submodule.span ℝ (Set.range (admissiblePointCubics u hu))
    have hL : Module.finrank ℝ L = 5 := by
      dsimp only [L]
      rw [finrank_span_eq_card huLI]
      simp
    have hrangeOne : LinearMap.range
        (indexedFormMulMap (b := 1) (admissiblePointCubics u hu)) =
        submoduleProduct L (⊤ : Submodule ℝ (Form 1)) := by
      dsimp only [L]
      rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
      simp only [Submodule.pi_top, Submodule.map_top]
    have hrangeTwo : LinearMap.range
        (indexedFormMulMap (b := 2) (admissiblePointCubics u hu)) =
        submoduleProduct L (⊤ : Submodule ℝ (Form 2)) := by
      dsimp only [L]
      rw [← map_indexedFormMulMap_piSubmodule_eq_submoduleProduct]
      simp only [Submodule.pi_top, Submodule.map_top]
    rw [hrangeTwo]
    apply finrank_fiveCubic_quadraticShadow_le_sixteen_of_shadow_ten
      L hL hnoCommon
    rw [← hrangeOne]
    exact hlinearShadow
  · exact finrank_kernelProduct_eq_preimageProduct_iff_honestIntersection
      (flatRhoThreeVector hflat) (flatRhoThreeVector_surjective hflat)
      (indexedFormMulMap (b := 3) (admissiblePointCubics u hu))
      (essentialFlat33AugmentedFactorRelationSpace hflat a s)

end TernarySextic
