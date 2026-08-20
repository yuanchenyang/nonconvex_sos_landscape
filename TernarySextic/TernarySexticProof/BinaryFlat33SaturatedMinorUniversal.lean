import TernarySextic.TernarySexticProof.BinaryFlatSaturatedSyzygyUniversal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Saturated minor syzygies in the flat `(3,3)` branch

The quadratic-scalar cofactor minors are already exact relations with
quadratic coefficients.  The earlier public construction tagged them as
cubics by a common linear multiplier.  Since `Form d` records an upper
degree bound, the constant polynomial `1` may be given a degree-one tag;
cancelling that nonzero common multiplier recovers the underlying exact
quadratic relation without duplicating the complete-intersection
calculation.

If the quadratic pair coefficients then share a nonzero polynomial factor
and the quotients have degree at most one, cancellation produces an exact
linear relation.  Its restored cubic class is universally realizable by the
generic theorem in `BinaryFlatSaturatedSyzygyUniversal`. -/

/-- The constant polynomial one, tagged as a degree-at-most-one form. -/
private def taggedOneLinearForm : Form 1 := ⟨1, by simp⟩

private theorem taggedOneLinearForm_ne_zero : taggedOneLinearForm ≠ 0 := by
  intro hzero
  have hval := congrArg Subtype.val hzero
  simp [taggedOneLinearForm] at hval

/-- The raw quadratic-scalar minor vector is an exact
quadratic-coefficient syzygy. -/
theorem quadraticScalarMinorSyzygy_mem_kernel
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5, u t = formMul e (a t) + c t • g)
    (i j k : Fin 5) :
    quadraticScalarMinorSyzygy a c i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) := by
  let x : Form 1 := taggedOneLinearForm
  let f : Fin 5 → Form 3 :=
    linearTimesQuadraticVector x (quadraticScalarMinorSyzygy a c i j k)
  apply quotient_mem_kernel_of_common_polynomial_factor
    u f (quadraticScalarMinorSyzygy a c i j k) x.1
  · intro hx
    apply taggedOneLinearForm_ne_zero
    apply Subtype.ext
    exact hx
  · intro t
    change (quadraticScalarMinorSyzygy a c i j k t).1 * x.1 =
      x.1 * (quadraticScalarMinorSyzygy a c i j k t).1
    ring
  · exact linearTimesQuadraticScalarMinor_mem_kernel
      e x g a c u hu i j k

/-- Cancelling a common factor from all quadratic-scalar pair coefficients
produces an exact linear three-column relation. -/
theorem dividedQuadraticScalarMinorRelation_mem_kernel
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (u : Fin 5 → Form 3)
    (hu : ∀ t : Fin 5, u t = formMul e (a t) + c t • g)
    (D : Fin 5 → Fin 5 → Form 1)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5,
      (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1)
    (i j k : Fin 5) :
    threeColumnPairRelation D i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 1) u) := by
  let F : Fin 5 → Fin 5 → Form 2 :=
    fun r s ↦ quadraticScalarCofactorMinor a c r s
  apply quotient_mem_kernel_of_common_polynomial_factor
    u (threeColumnPairRelation F i j k)
      (threeColumnPairRelation D i j k) h hh
  · exact threeColumnPairRelation_common_polynomial_factor
      F D h hfactor i j k
  · change quadraticScalarMinorSyzygy a c i j k ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u)
    exact quadraticScalarMinorSyzygy_mem_kernel e g a c u hu i j k

/-- The restored divided minor relation is a member of the universal
cubic-syzygy module in the flat `(3,3)` presentation. -/
theorem flatRhoThreeVector_restored_dividedQuadraticScalarMinor_mem_universal
    {lambda : ApolarFunctional} {ell : Form 1}
    {u : RankFiveVec} (huAdm : IsAdmissiblePoint u)
    (hflat : IsFlatLefschetzForm lambda ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : ∀ t : Fin 5,
      (admissiblePointCubics u huAdm) t =
        formMul e (a t) + c t • g)
    (D : Fin 5 → Fin 5 → Form 1)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i j : Fin 5,
      (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1)
    (i j k : Fin 5) :
    flatRhoThreeVector hflat
        (restoreLinearCoefficientVector ell
          (threeColumnPairRelation D i j k)) ∈
      universalFlatCubicSyzygySubmodule hflat u huAdm := by
  apply flatRhoThreeVector_restoreLinear_mem_universal huAdm hflat
  exact dividedQuadraticScalarMinorRelation_mem_kernel
    e g a c (admissiblePointCubics u huAdm) hu D h hh hfactor i j k

/-! ## Residues of the divided linear pair coefficients -/

/-- Residue-field values of the divided linear pair coefficients. -/
def maximalResidueDividedLinearPairs
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Fin 5 → Fin 5 → FlatOperatorAlgebra hflat ⧸ m.asIdeal :=
  fun i j ↦ flatMaximalResidueQuotientMk hflat m
    (flatRhoOne hflat (D i j))

/-- Restoring a divided linear relation with two copies of `ell` does not
change its residue coordinates. -/
theorem maximalResidueVector_restoredLinear_threeColumnPairRelation
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    maximalResidueVector m
        (flatRhoThreeVector hflat
          (restoreLinearCoefficientVector ell
            (threeColumnPairRelation D i j k))) =
      threeColumnPairRelation
        (maximalResidueDividedLinearPairs D m) i j k := by
  classical
  funext t
  change flatMaximalResidueQuotientMk hflat m
      (flatRhoThree hflat
        (restoreLinearCoefficientVector ell
          (threeColumnPairRelation D i j k) t)) = _
  rw [flatRhoThree_restoreLinearCoefficientVector]
  by_cases hti : t = i
  · subst t
    simp [threeColumnPairRelation, maximalResidueDividedLinearPairs,
      hij, hik]
  · by_cases htj : t = j
    · subst t
      simp [threeColumnPairRelation, maximalResidueDividedLinearPairs,
        hij, hjk]
    · by_cases htk : t = k
      · subst t
        simp [threeColumnPairRelation, maximalResidueDividedLinearPairs,
          hik, hjk]
      · simp [threeColumnPairRelation, maximalResidueDividedLinearPairs,
          hti, htj, htk]
        rw [← flatRhoOne_apply, map_zero, map_zero]

end TernarySextic
