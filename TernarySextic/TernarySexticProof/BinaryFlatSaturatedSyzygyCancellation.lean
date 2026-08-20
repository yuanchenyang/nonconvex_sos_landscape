import TernarySextic.TernarySexticProof.BinaryFlatCubicMinorSyzygies

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Cancellation and degree restoration for saturated binary syzygies

At a rank-drop residue, every raw two-row minor can vanish even though the
minor syzygy has a nonzero first nonvanishing term.  The construction used in
that case has two elementary steps:

1. cancel a common polynomial factor from every coordinate of an exact
   syzygy (the polynomial ring is a domain);
2. multiply the lower-degree quotient coefficients by enough copies of the
   flat Lefschetz form to return to cubic coefficient degree.

Multiplication by the Lefschetz form does not change the corresponding flat
class because its degree-one class is `1`.  This file proves those bounded
steps independently of the later factor-selection argument. -/

/-- Multiply every coordinate of a tagged coefficient vector on the right
by the same tagged form. -/
def formMulCoefficientVector
    {d e : ℕ} (s : Fin 5 → Form d) (h : Form e) :
    Fin 5 → Form (d + e) :=
  fun i ↦ formMul (s i) h

/-- A common multiplier preserves every exact polynomial syzygy. -/
theorem formMulCoefficientVector_mem_kernel
    {a d e : ℕ} (u : Fin 5 → Form a)
    (s : Fin 5 → Form d) (h : Form e)
    (hs : s ∈ LinearMap.ker (indexedFormMulMap (b := d) u)) :
    formMulCoefficientVector s h ∈
      LinearMap.ker (indexedFormMulMap (b := d + e) u) := by
  rw [LinearMap.mem_ker] at hs ⊢
  apply Subtype.ext
  have hsVal := congrArg Subtype.val hs
  change (∑ i : Fin 5, (u i).1 * (s i).1) = 0 at hsVal
  change (∑ i : Fin 5, (u i).1 * ((s i).1 * h.1)) = 0
  calc
    (∑ i : Fin 5, (u i).1 * ((s i).1 * h.1)) =
        (∑ i : Fin 5, (u i).1 * (s i).1) * h.1 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = 0 := by rw [hsVal, zero_mul]

/-- Cancel a common nonzero polynomial factor from all coordinates of an
exact syzygy.  The tagged degrees of the original and quotient vectors are
kept independent; the explicit coordinate factorization contains exactly
the degree information needed by applications. -/
theorem quotient_mem_kernel_of_common_polynomial_factor
    {a d e : ℕ} (u : Fin 5 → Form a)
    (f : Fin 5 → Form d) (g : Fin 5 → Form e)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i : Fin 5, (f i).1 = h * (g i).1)
    (hf : f ∈ LinearMap.ker (indexedFormMulMap (b := d) u)) :
    g ∈ LinearMap.ker (indexedFormMulMap (b := e) u) := by
  rw [LinearMap.mem_ker] at hf ⊢
  apply Subtype.ext
  have hfVal := congrArg Subtype.val hf
  change (∑ i : Fin 5, (u i).1 * (f i).1) = 0 at hfVal
  change (∑ i : Fin 5, (u i).1 * (g i).1) = 0
  have hproduct :
      h * (∑ i : Fin 5, (u i).1 * (g i).1) = 0 := by
    calc
      h * (∑ i : Fin 5, (u i).1 * (g i).1) =
          ∑ i : Fin 5, (u i).1 * (h * (g i).1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = ∑ i : Fin 5, (u i).1 * (f i).1 := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hfactor i]
      _ = 0 := hfVal
  exact (mul_eq_zero.mp hproduct).resolve_left hh

/-! Degree restoration in the only three bounded cases needed below. -/

/-- Restore quadratic coefficient vectors to cubic degree. -/
def restoreQuadraticCoefficientVector
    (ell : Form 1) (s : Fin 5 → Form 2) : Fin 5 → Form 3 :=
  formMulCoefficientVector s ell

/-- Restore linear coefficient vectors to cubic degree. -/
def restoreLinearCoefficientVector
    (ell : Form 1) (s : Fin 5 → Form 1) : Fin 5 → Form 3 :=
  formMulCoefficientVector (formMulCoefficientVector s ell) ell

/-- Restore scalar coefficient vectors to cubic degree. -/
def restoreScalarCoefficientVector
    (ell : Form 1) (c : Fin 5 → ℝ) : Fin 5 → Form 3 :=
  fun i ↦ c i • formMul (formMul ell ell) ell

theorem restoreQuadraticCoefficientVector_mem_kernel
    (u : Fin 5 → Form 3) (ell : Form 1)
    (s : Fin 5 → Form 2)
    (hs : s ∈ LinearMap.ker (indexedFormMulMap (b := 2) u)) :
    restoreQuadraticCoefficientVector ell s ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  exact formMulCoefficientVector_mem_kernel u s ell hs

theorem restoreLinearCoefficientVector_mem_kernel
    (u : Fin 5 → Form 3) (ell : Form 1)
    (s : Fin 5 → Form 1)
    (hs : s ∈ LinearMap.ker (indexedFormMulMap (b := 1) u)) :
    restoreLinearCoefficientVector ell s ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  have hsTwo : formMulCoefficientVector s ell ∈
      LinearMap.ker (indexedFormMulMap (b := 2) u) :=
    formMulCoefficientVector_mem_kernel u s ell hs
  exact formMulCoefficientVector_mem_kernel u
    (formMulCoefficientVector s ell) ell hsTwo

theorem restoreScalarCoefficientVector_mem_kernel
    (u : Fin 5 → Form 3) (ell : Form 1)
    (c : Fin 5 → ℝ)
    (hc : (∑ i : Fin 5, c i • u i) = 0) :
    restoreScalarCoefficientVector ell c ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  have hcVal := congrArg Subtype.val hc
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul, Submodule.coe_zero] at hcVal
  simp only [indexedFormMulMap_apply, Submodule.coe_sum, formMul_val,
    restoreScalarCoefficientVector, Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul, Submodule.coe_zero]
  calc
    (∑ i : Fin 5,
        (u i).1 * (MvPolynomial.C (c i) *
          ((ell.1 * ell.1) * ell.1))) =
        (∑ i : Fin 5, MvPolynomial.C (c i) * (u i).1) *
          ((ell.1 * ell.1) * ell.1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = 0 := by rw [hcVal, zero_mul]

/-! Restoring degree with `ell` preserves the dehomogenized flat class. -/

@[simp] theorem flatRhoThree_restoreQuadraticCoefficientVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 2) (i : Fin 5) :
    flatRhoThree hflat (restoreQuadraticCoefficientVector ell s i) =
      flatRhoTwo hflat (s i) := by
  change flatRhoThree hflat (formMul (s i) ell) = _
  rw [flatRhoThree_formMul, flatRhoOne_ell]
  exact (instCommRingFlatOperatorAlgebra hflat).mul_one _

@[simp] theorem flatRhoThree_restoreLinearCoefficientVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (s : Fin 5 → Form 1) (i : Fin 5) :
    flatRhoThree hflat (restoreLinearCoefficientVector ell s i) =
      flatRhoOne hflat (s i) := by
  change flatRhoThree hflat (formMul (formMul (s i) ell) ell) = _
  rw [flatRhoThree_formMul, flatRhoTwo_formMul,
    flatRhoOne_ell]
  calc
    flatRhoOne hflat (s i) * 1 * 1 =
        flatRhoOne hflat (s i) * 1 :=
      (instCommRingFlatOperatorAlgebra hflat).mul_one _
    _ = flatRhoOne hflat (s i) :=
      (instCommRingFlatOperatorAlgebra hflat).mul_one _

@[simp] theorem flatRhoThree_restoreScalarCoefficientVector
    {lambda : ApolarFunctional} {ell : Form 1}
    (hflat : IsFlatLefschetzForm lambda ell)
    (c : Fin 5 → ℝ) (i : Fin 5) :
    flatRhoThree hflat (restoreScalarCoefficientVector ell c i) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) := by
  change flatRhoThree hflat
    (c i • formMul (formMul ell ell) ell) = _
  rw [map_smul, flatRhoThree_formMul, flatRhoTwo_formMul,
    flatRhoOne_ell, Algebra.smul_def]
  have hone :
      (1 * 1 * 1 : FlatOperatorAlgebra hflat) = 1 := by
    calc
      1 * 1 * 1 = 1 * 1 := congrArg (fun z : FlatOperatorAlgebra hflat ↦ z * 1)
        ((instCommRingFlatOperatorAlgebra hflat).mul_one 1)
      _ = 1 := (instCommRingFlatOperatorAlgebra hflat).mul_one 1
  rw [hone]
  exact (instCommRingFlatOperatorAlgebra hflat).mul_one _

/-! One-shot cancellation-and-restoration wrappers. -/

theorem restoredQuadratic_mem_kernel_of_common_polynomial_factor
    (u : Fin 5 → Form 3) (ell : Form 1)
    (f : Fin 5 → Form 3) (s : Fin 5 → Form 2)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i : Fin 5, (f i).1 = h * (s i).1)
    (hf : f ∈ LinearMap.ker (indexedFormMulMap (b := 3) u)) :
    restoreQuadraticCoefficientVector ell s ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  apply restoreQuadraticCoefficientVector_mem_kernel
  exact quotient_mem_kernel_of_common_polynomial_factor
    u f s h hh hfactor hf

theorem restoredLinear_mem_kernel_of_common_polynomial_factor
    (u : Fin 5 → Form 3) (ell : Form 1)
    (f : Fin 5 → Form 3) (s : Fin 5 → Form 1)
    (h : Poly) (hh : h ≠ 0)
    (hfactor : ∀ i : Fin 5, (f i).1 = h * (s i).1)
    (hf : f ∈ LinearMap.ker (indexedFormMulMap (b := 3) u)) :
    restoreLinearCoefficientVector ell s ∈
      LinearMap.ker (indexedFormMulMap (b := 3) u) := by
  apply restoreLinearCoefficientVector_mem_kernel
  exact quotient_mem_kernel_of_common_polynomial_factor
    u f s h hh hfactor hf

end TernarySextic
