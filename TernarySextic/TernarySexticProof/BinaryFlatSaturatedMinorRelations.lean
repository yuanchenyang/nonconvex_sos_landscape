import TernarySextic.TernarySexticProof.BinaryFlatSaturatedSyzygyCancellation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Saturated three-column minor relations

The ordinary Pluecker relation depends only on the pair coefficients, not on
the presentation of those coefficients as determinants.  This observation
lets us divide every pair coefficient by one common polynomial factor and
then reuse the same three-column construction.  The common factor cancels
from exactness by the domain argument in
`BinaryFlatSaturatedSyzygyCancellation`.

This file deliberately separates that exact polynomial statement from the
later local assertion that a maximally divided pair coefficient is nonzero in
a chosen residue field. -/

open scoped BigOperators

/-- The three-column relation associated to arbitrary pair coefficients. -/
def threeColumnPairRelation
    {R : Type*} [AddMonoid R] (D : Fin 5 → Fin 5 → R)
    (i j k : Fin 5) : Fin 5 → R :=
  Pi.single i (D j k) + Pi.single j (D k i) + Pi.single k (D i j)

/-- The three indices outside the distinguished first pair. -/
private def saturatedMinorTail : Fin 3 → Fin 5 := ![2, 3, 4]

/-- A nonzero distinguished pair coefficient produces three independent
three-column relations.  No determinantal identities or skew symmetry are
needed for this elementary coordinate argument. -/
theorem linearIndependent_threeColumnPairRelations_of_entry_ne_zero
    {K : Type*} [Field K]
    (D : Fin 5 → Fin 5 → K) (sigma : Fin 5 ≃ Fin 5)
    (hentry : D (sigma 0) (sigma 1) ≠ 0) :
    LinearIndependent K (fun r : Fin 3 ↦
      threeColumnPairRelation D (sigma 0) (sigma 1)
        (sigma (saturatedMinorTail r))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  rw [Fin.sum_univ_three] at hc
  fin_cases r
  · have hcoord := congrFun hc (sigma 2)
    simp [threeColumnPairRelation, saturatedMinorTail] at hcoord
    exact hcoord.resolve_right hentry
  · have hcoord := congrFun hc (sigma 3)
    simp [threeColumnPairRelation, saturatedMinorTail] at hcoord
    exact hcoord.resolve_right hentry
  · have hcoord := congrFun hc (sigma 4)
    simp [threeColumnPairRelation, saturatedMinorTail] at hcoord
    exact hcoord.resolve_right hentry

/-- Three divided pair relations contained in a subspace force residue
dimension at least three. -/
theorem three_le_finrank_of_threeColumnPairRelations_mem
    {K : Type*} [Field K]
    (D : Fin 5 → Fin 5 → K) (sigma : Fin 5 ≃ Fin 5)
    (hentry : D (sigma 0) (sigma 1) ≠ 0)
    (W : Submodule K (Fin 5 → K))
    (hmem : ∀ r : Fin 3,
      threeColumnPairRelation D (sigma 0) (sigma 1)
        (sigma (saturatedMinorTail r)) ∈ W) :
    3 ≤ Module.finrank K W := by
  let v : Fin 3 → Fin 5 → K := fun r ↦
    threeColumnPairRelation D (sigma 0) (sigma 1)
      (sigma (saturatedMinorTail r))
  have hvLI : LinearIndependent K v :=
    linearIndependent_threeColumnPairRelations_of_entry_ne_zero
      D sigma hentry
  let V := Submodule.span K (Set.range v)
  have hVdim : Module.finrank K V = 3 := by
    rw [finrank_span_eq_card hvLI]
    simp
  have hVW : V ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hmem r
  rw [← hVdim]
  exact Submodule.finrank_mono hVW

private theorem piSingle_common_polynomial_factor
    {d e : ℕ} (i t : Fin 5) (f : Form d) (g : Form e)
    (h : Poly) (hfactor : f.1 = h * g.1) :
    ((Pi.single i f : Fin 5 → Form d) t).1 =
      h * ((Pi.single i g : Fin 5 → Form e) t).1 := by
  classical
  by_cases hti : t = i
  · subst t
    simpa using hfactor
  · rw [Pi.single_eq_of_ne hti, Pi.single_eq_of_ne hti]
    simp

/-- Componentwise factorization of all pair coefficients factors the entire
three-column relation by the same polynomial. -/
theorem threeColumnPairRelation_common_polynomial_factor
    {d e : ℕ} (F : Fin 5 → Fin 5 → Form d)
    (D : Fin 5 → Fin 5 → Form e) (h : Poly)
    (hfactor : ∀ i j : Fin 5, (F i j).1 = h * (D i j).1)
    (i j k t : Fin 5) :
    (threeColumnPairRelation F i j k t).1 =
      h * (threeColumnPairRelation D i j k t).1 := by
  classical
  simp only [threeColumnPairRelation, Pi.add_apply, Submodule.coe_add]
  rw [piSingle_common_polynomial_factor i t (F j k) (D j k) h
      (hfactor j k),
    piSingle_common_polynomial_factor j t (F k i) (D k i) h
      (hfactor k i),
    piSingle_common_polynomial_factor k t (F i j) (D i j) h
      (hfactor i j)]
  ring

/-- A common factor may be cancelled from an exact three-column relation,
and the quotient relation may then be restored from quadratic to cubic
coefficient degree using the flat form. -/
theorem restoredQuadratic_threeColumnPairRelation_mem_kernel
    (u : Fin 5 → Form 3) (ell : Form 1)
    (F : Fin 5 → Fin 5 → Form 3)
    (D : Fin 5 → Fin 5 → Form 2)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5, (F i j).1 = h * (D i j).1)
    (i j k : Fin 5)
    (hraw : threeColumnPairRelation F i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u)) :
    restoreQuadraticCoefficientVector ell
        (threeColumnPairRelation D i j k) ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  apply restoredQuadratic_mem_kernel_of_common_polynomial_factor
    u ell (threeColumnPairRelation F i j k)
      (threeColumnPairRelation D i j k) h hh
  · exact threeColumnPairRelation_common_polynomial_factor
      F D h hfactor i j k
  · exact hraw

/-- Specialization of saturated cancellation to the quadratic-linear
cofactor minors of a flat `(2,2)` complete-intersection presentation. -/
theorem restoredQuadratic_dividedQuadraticLinearMinor_mem_kernel
    (e : Form 1) (q : Form 2)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (u : Fin 5 → Form 3) (ell : Form 1)
    (hu : ∀ t : Fin 5,
      u t = formMul e (a t) + formMul q (b t))
    (D : Fin 5 → Fin 5 → Form 2)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5,
      (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1)
    (i j k : Fin 5) :
    restoreQuadraticCoefficientVector ell
        (threeColumnPairRelation D i j k) ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  let F : Fin 5 → Fin 5 → Form 3 :=
    fun r s ↦ quadraticLinearCofactorMinor a b r s
  apply restoredQuadratic_threeColumnPairRelation_mem_kernel
    u ell F D h hh hfactor i j k
  change quadraticLinearMinorSyzygy a b i j k ∈
    LinearMap.ker (indexedFormMulMap (b := 3) u)
  exact quadraticLinearMinorSyzygy_mem_kernel e q a b u hu i j k

/-! ## Flat classes of divided pair relations -/

/-- Residue-field values of a family of divided quadratic pair
coefficients. -/
def maximalResidueDividedQuadraticPairs
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 2)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 5 → Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
  fun i j ↦ flatMaximalResidueQuotientMk hflat m
    (flatRhoTwo hflat (D i j))

/-- Restoring the divided relation by `ell` does not change its residue
coordinates. -/
theorem maximalResidueVector_restoredQuadratic_threeColumnPairRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 2)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    maximalResidueVector m
        (flatRhoThreeVector hflat
          (restoreQuadraticCoefficientVector ell
            (threeColumnPairRelation D i j k))) =
      threeColumnPairRelation
        (maximalResidueDividedQuadraticPairs D m) i j k := by
  classical
  funext t
  change flatMaximalResidueQuotientMk hflat m
      (flatRhoThree hflat
        (restoreQuadraticCoefficientVector ell
          (threeColumnPairRelation D i j k) t)) = _
  rw [flatRhoThree_restoreQuadraticCoefficientVector]
  by_cases hti : t = i
  · subst t
    simp [threeColumnPairRelation, maximalResidueDividedQuadraticPairs,
      hij, hik]
  · by_cases htj : t = j
    · subst t
      simp [threeColumnPairRelation, maximalResidueDividedQuadraticPairs,
        hij, hjk]
    · by_cases htk : t = k
      · subst t
        simp [threeColumnPairRelation, maximalResidueDividedQuadraticPairs,
          hik, hjk]
      · simp [threeColumnPairRelation, maximalResidueDividedQuadraticPairs,
          hti, htj, htk]

end TernarySextic
