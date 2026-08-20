import TernarySextic.TernarySexticProof.BinaryFlatSaturatedGlobalChart

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Bézout certificates for the global saturated binary chart

The flat class of the Lefschetz form is one.  Thus a homogeneous Bézout
identity expressing `ell³` through divided quadratic minors, or `ell`
through divided linear minors, immediately says that their flat classes
generate the unit ideal.  These identities are the coordinate-free target
of the remaining primitive-binary-form calculation. -/

/-- A common-factor cancellation of the flat `(2,2)` minors together with
a degree-three Bézout identity for the divided quadratic minors. -/
def HasSaturatedFlat22BezoutIdentity
    (ell : Form 1)
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1) : Prop :=
  ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 2,
    ∃ w : Equiv.Perm (Fin 5) → Form 1,
      h ≠ 0 ∧
        (∀ i j : Fin 5,
          (quadraticLinearCofactorMinor a b i j).1 = h * (D i j).1) ∧
        (∑ sigma : Equiv.Perm (Fin 5),
          formMul (D (sigma 0) (sigma 1)) (w sigma)) =
            formMul (formMul ell ell) ell

/-- A common-factor cancellation of the flat `(3,3)` minors together with
a degree-one Bézout identity for the divided linear minors. -/
def HasSaturatedFlat33BezoutIdentity
    (ell : Form 1) (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Prop :=
  ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 1,
    ∃ r : Equiv.Perm (Fin 5) → ℝ,
      h ≠ 0 ∧
        (∀ i j : Fin 5,
          (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1) ∧
        (∑ sigma : Equiv.Perm (Fin 5),
          r sigma • D (sigma 0) (sigma 1)) = ell

private theorem quadratic_divided_classes_span_eq_top_of_bezout
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 2)
    (w : Equiv.Perm (Fin 5) → Form 1)
    (hbezout : (∑ sigma : Equiv.Perm (Fin 5),
      formMul (D (sigma 0) (sigma 1)) (w sigma)) =
        formMul (formMul ell ell) ell) :
    Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoTwo hflat (D (sigma 0) (sigma 1))) = ⊤ := by
  let I : Ideal (FlatOperatorAlgebra hflat) :=
    Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoTwo hflat (D (sigma 0) (sigma 1)))
  apply (Ideal.eq_top_iff_one I).mpr
  have hmapped := congrArg (flatRhoThree hflat) hbezout
  rw [map_sum] at hmapped
  simp only [flatRhoThree_formMul] at hmapped
  have hellMapped :
      flatRhoTwo hflat (formMul ell ell) * flatRhoOne hflat ell = 1 := by
    rw [flatRhoTwo_formMul, flatRhoOne_ell]
    calc
      (1 * 1 : FlatOperatorAlgebra hflat) * 1 = 1 * 1 :=
        (instCommRingFlatOperatorAlgebra hflat).mul_one _
      _ = 1 := (instCommRingFlatOperatorAlgebra hflat).mul_one _
  rw [hellMapped] at hmapped
  rw [← hmapped]
  apply Ideal.sum_mem
  intro sigma _hsigma
  rw [(instCommRingFlatOperatorAlgebra hflat).mul_comm
    (flatRhoTwo hflat (D (sigma 0) (sigma 1)))
    (flatRhoOne hflat (w sigma))]
  exact I.mul_mem_left (flatRhoOne hflat (w sigma))
    (Ideal.subset_span (Set.mem_range_self sigma))

private theorem linear_divided_classes_span_eq_top_of_bezout
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (D : Fin 5 → Fin 5 → Form 1)
    (r : Equiv.Perm (Fin 5) → ℝ)
    (hbezout : (∑ sigma : Equiv.Perm (Fin 5),
      r sigma • D (sigma 0) (sigma 1)) = ell) :
    Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoOne hflat (D (sigma 0) (sigma 1))) = ⊤ := by
  let I : Ideal (FlatOperatorAlgebra hflat) :=
    Ideal.span (Set.range fun sigma : Equiv.Perm (Fin 5) ↦
      flatRhoOne hflat (D (sigma 0) (sigma 1)))
  apply (Ideal.eq_top_iff_one I).mpr
  have hmapped := congrArg (flatRhoOne hflat) hbezout
  rw [map_sum, flatRhoOne_ell] at hmapped
  rw [← hmapped]
  apply Ideal.sum_mem
  intro sigma _hsigma
  rw [map_smul, Algebra.smul_def]
  exact I.mul_mem_left (algebraMap ℝ (FlatOperatorAlgebra hflat) (r sigma))
    (Ideal.subset_span (Set.mem_range_self sigma))

/-- A homogeneous degree-three Bézout identity implies the global
unit-ideal certificate for the saturated `(2,2)` minors. -/
theorem hasGloballyUnimodularSaturatedFlat22Minors_of_bezout
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (b : Fin 5 → Form 1)
    (hbezout : HasSaturatedFlat22BezoutIdentity ell a b) :
    HasGloballyUnimodularSaturatedFlat22Minors
      (hflat := hflat) a b := by
  obtain ⟨h, D, w, hh, hfactor, hidentity⟩ := hbezout
  exact ⟨h, D, hh, hfactor,
    quadratic_divided_classes_span_eq_top_of_bezout D w hidentity⟩

/-- A homogeneous degree-one Bézout identity implies the global
unit-ideal certificate for the saturated `(3,3)` minors. -/
theorem hasGloballyUnimodularSaturatedFlat33Minors_of_bezout
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hbezout : HasSaturatedFlat33BezoutIdentity ell a c) :
    HasGloballyUnimodularSaturatedFlat33Minors
      (hflat := hflat) a c := by
  obtain ⟨h, D, r, hh, hfactor, hidentity⟩ := hbezout
  exact ⟨h, D, hh, hfactor,
    linear_divided_classes_span_eq_top_of_bezout D r hidentity⟩

end TernarySextic
