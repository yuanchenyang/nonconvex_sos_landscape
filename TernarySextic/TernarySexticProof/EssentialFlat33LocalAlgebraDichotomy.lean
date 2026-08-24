import TernarySextic.TernarySexticProof.EssentialFlat33SocleComponentCases
import Mathlib.LinearAlgebra.Basis.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace TernarySextic

/-! # The length-three local algebra dichotomy

At a real length-three component the maximal ideal is two-dimensional and
its cube vanishes.  The local algebra is therefore of exactly one of the two
types which occur in the rank-three proof: either every product in the
maximal ideal vanishes, or it has a curvilinear basis `t, t^2`.

This statement deliberately uses the intrinsic multiplication in the flat
algebra.  In particular, it does not identify either case from the rank of a
chosen residue matrix; that implication is false for curvilinear examples.
-/

/-- Over a real algebra, failure of square-zero multiplication on an ideal
is witnessed by the square of one element.  This is the polarization step
which separates the fat and curvilinear cases. -/
theorem ideal_squareZero_or_exists_nonzero_square
    {R : Type*} [CommRing R] [Algebra ℝ R] (I : Ideal R) :
    (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∨
      ∃ x ∈ I, x ^ 2 ≠ 0 := by
  classical
  by_cases hzero : ∀ x ∈ I, ∀ y ∈ I, x * y = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨x, hxI, y, hyI, hxy⟩ := hzero
    by_cases hx : x ^ 2 ≠ 0
    · exact ⟨x, hxI, hx⟩
    by_cases hy : y ^ 2 ≠ 0
    · exact ⟨y, hyI, hy⟩
    refine ⟨x + y, I.add_mem hxI hyI, ?_⟩
    intro hsq
    have htwo : (2 : ℝ) • (x * y) = 0 := by
      rw [Algebra.smul_def]
      simp only [map_ofNat]
      calc
        (2 : R) * (x * y) = (x + y) ^ 2 - x ^ 2 - y ^ 2 := by ring
        _ = 0 := by rw [hsq, not_ne_iff.mp hx, not_ne_iff.mp hy]; ring
    exact hxy ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- Under cube-zero, the nonzero square furnished by polarization is a
socle element. -/
theorem square_mem_annihilator_of_ideal_cube_zero
    {R : Type*} [CommRing R] (I : Ideal R)
    (hcube : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, (x * y) * z = 0)
    {x : R} (hxI : x ∈ I) :
    x ^ 2 ∈ I.annihilator := by
  apply Submodule.mem_annihilator.mpr
  intro z hzI
  simpa [pow_two] using hcube x hxI x hxI z hzI

/-- If `x^2` is nonzero and the ideal cube vanishes, then `x,x^2` are
linearly independent. -/
theorem linearIndependent_element_square_of_ideal_cube_zero
    {R : Type*} [CommRing R] [Algebra ℝ R] (I : Ideal R)
    (hcube : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, (x * y) * z = 0)
    {x : R} (hxI : x ∈ I) (hxSq : x ^ 2 ≠ 0) :
    LinearIndependent ℝ
      ![(⟨x, hxI⟩ : I), ⟨x ^ 2,
        by simpa [pow_two] using I.mul_mem_left x hxI⟩] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have habVal : a • x + b • (x ^ 2) = 0 :=
    congrArg Subtype.val hab
  have hcubeX : (x ^ 2) * x = 0 := by
    simpa [pow_two] using hcube x hxI x hxI x hxI
  have hbCube : (b • (x ^ 2)) * x = 0 := by
    rw [smul_mul_assoc, hcubeX, smul_zero]
  have haSq : a • (x ^ 2) = 0 := by
    calc
      a • (x ^ 2) = (a • x) * x := by rw [smul_mul_assoc, pow_two]
      _ = (a • x + b • (x ^ 2)) * x := by
        rw [add_mul, hbCube, add_zero]
      _ = 0 := by rw [habVal, zero_mul]
  have ha : a = 0 :=
    (smul_eq_zero.mp haSq).resolve_right hxSq
  subst a
  have hbSq : b • (x ^ 2) = 0 := by simpa using habVal
  exact ⟨rfl, (smul_eq_zero.mp hbSq).resolve_right hxSq⟩

/-- A two-dimensional cube-zero ideal which is not square-zero has the
curvilinear basis `t,t^2`; the latter is a nonzero socle element. -/
theorem exists_curvilinear_basis_of_ideal_finrank_two_cube_zero
    {R : Type*} [CommRing R] [Algebra ℝ R] (I : Ideal R)
    (hfin : Module.finrank ℝ I = 2)
    (hcube : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, (x * y) * z = 0)
    (hnotSquareZero : ¬ ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    ∃ (t : R) (_htI : t ∈ I), t ^ 2 ≠ 0 ∧
      t ^ 2 ∈ I.annihilator ∧
      ∃ b : Module.Basis (Fin 2) ℝ I,
        (b 0 : R) = t ∧ (b 1 : R) = t ^ 2 := by
  obtain hsq | ⟨t, htI, htSq⟩ := ideal_squareZero_or_exists_nonzero_square I
  · exact (hnotSquareZero hsq).elim
  have hli : LinearIndependent ℝ
      ![(⟨t, htI⟩ : I), ⟨t ^ 2,
        by simpa [pow_two] using I.mul_mem_left t htI⟩] :=
    linearIndependent_element_square_of_ideal_cube_zero I hcube htI htSq
  have hspan : Submodule.span ℝ
      (Set.range ![(⟨t, htI⟩ : I),
        ⟨t ^ 2, by simpa [pow_two] using I.mul_mem_left t htI⟩]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simpa using hfin.symm)
  let b : Module.Basis (Fin 2) ℝ I := Module.Basis.mk hli hspan.ge
  refine ⟨t, htI, htSq,
    square_mem_annihilator_of_ideal_cube_zero I hcube htI, b, ?_, ?_⟩
  · simp [b, Module.Basis.mk_apply]
  · simp [b, Module.Basis.mk_apply]

/-- Intrinsic exhaustive form of the real length-three local algebra split. -/
theorem ideal_squareZero_or_curvilinear_basis_of_finrank_two_cube_zero
    {R : Type*} [CommRing R] [Algebra ℝ R] (I : Ideal R)
    (hfin : Module.finrank ℝ I = 2)
    (hcube : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, (x * y) * z = 0) :
    (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∨
      ∃ (t : R) (_htI : t ∈ I), t ^ 2 ≠ 0 ∧
        t ^ 2 ∈ I.annihilator ∧
        ∃ b : Module.Basis (Fin 2) ℝ I,
          (b 0 : R) = t ∧ (b 1 : R) = t ^ 2 := by
  by_cases hzero : ∀ x ∈ I, ∀ y ∈ I, x * y = 0
  · exact Or.inl hzero
  · exact Or.inr
      (exists_curvilinear_basis_of_ideal_finrank_two_cube_zero
        I hfin hcube hzero)

/-! ## Instance-stable submodule form

The flat operator algebra deliberately carries explicit module instances.
For applications it is therefore useful to state the same result for a real
submodule supplied with multiplication closure, without asking Lean to build
a scalar-module structure on an ideal subtype. -/

/-- Polarization for a multiplication-closed real subspace. -/
theorem submodule_squareZero_or_exists_nonzero_square
    {R : Type*} [CommRing R] [Module ℝ R]
    (W : Submodule ℝ R) :
    (∀ x ∈ W, ∀ y ∈ W, x * y = 0) ∨
      ∃ x ∈ W, x ^ 2 ≠ 0 := by
  classical
  by_cases hzero : ∀ x ∈ W, ∀ y ∈ W, x * y = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    obtain ⟨x, hxW, y, hyW, hxy⟩ := hzero
    by_cases hx : x ^ 2 ≠ 0
    · exact ⟨x, hxW, hx⟩
    by_cases hy : y ^ 2 ≠ 0
    · exact ⟨y, hyW, hy⟩
    refine ⟨x + y, W.add_mem hxW hyW, ?_⟩
    intro hsq
    have htwo : (2 : ℝ) • (x * y) = 0 := by
      calc
        (2 : ℝ) • (x * y) = (x * y) + (x * y) := by
          exact two_smul ℝ (x * y)
        _ = (x + y) ^ 2 - x ^ 2 - y ^ 2 := by ring
        _ = 0 := by rw [hsq, not_ne_iff.mp hx, not_ne_iff.mp hy]; ring
    exact hxy ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- Curvilinear basis theorem for a two-dimensional multiplication-closed
real subspace. -/
theorem submodule_squareZero_or_curvilinear_basis_of_finrank_two_cube_zero
    {R : Type*} [CommRing R] [Module ℝ R]
    (W : Submodule ℝ R)
    (hfin : Module.finrank ℝ W = 2)
    (hsmulMul : ∀ (a : ℝ) (x y : R), (a • x) * y = a • (x * y))
    (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (hcube : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, (x * y) * z = 0) :
    (∀ x ∈ W, ∀ y ∈ W, x * y = 0) ∨
      ∃ (t : R) (_htW : t ∈ W), t ^ 2 ≠ 0 ∧
        (∀ z ∈ W, (t ^ 2) * z = 0) ∧
        ∃ b : Module.Basis (Fin 2) ℝ W,
          (b 0 : R) = t ∧ (b 1 : R) = t ^ 2 := by
  by_cases hzero : ∀ x ∈ W, ∀ y ∈ W, x * y = 0
  · exact Or.inl hzero
  obtain _ | ⟨t, htW, htSq⟩ :=
    submodule_squareZero_or_exists_nonzero_square W
  · contradiction
  have htSqW : t ^ 2 ∈ W := by
    simpa [pow_two] using hmul t htW t htW
  have htSocle : ∀ z ∈ W, (t ^ 2) * z = 0 := by
    intro z hzW
    simpa [pow_two] using hcube t htW t htW z hzW
  have hli : LinearIndependent ℝ
      ![(⟨t, htW⟩ : W), ⟨t ^ 2, htSqW⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have habVal : a • t + b • (t ^ 2) = 0 :=
      congrArg Subtype.val hab
    have hbCube : (b • (t ^ 2)) * t = 0 := by
      rw [hsmulMul, htSocle t htW, smul_zero]
    have haSq : a • (t ^ 2) = 0 := by
      calc
        a • (t ^ 2) = (a • t) * t := by rw [hsmulMul, pow_two]
        _ = (a • t + b • (t ^ 2)) * t := by
          rw [add_mul, hbCube, add_zero]
        _ = 0 := by rw [habVal, zero_mul]
    have ha : a = 0 :=
      (smul_eq_zero.mp haSq).resolve_right htSq
    subst a
    have hbSq : b • (t ^ 2) = 0 := by simpa using habVal
    exact ⟨rfl, (smul_eq_zero.mp hbSq).resolve_right htSq⟩
  have hspan : Submodule.span ℝ
      (Set.range ![(⟨t, htW⟩ : W), ⟨t ^ 2, htSqW⟩]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simpa using hfin.symm)
  let b : Module.Basis (Fin 2) ℝ W := Module.Basis.mk hli hspan.ge
  refine Or.inr ⟨t, htW, htSq, htSocle, b, ?_, ?_⟩
  · simp [b, Module.Basis.mk_apply]
  · simp [b, Module.Basis.mk_apply]

end TernarySextic
