import TernarySextic.TernarySexticProof.BinaryFlatSaturatedGlobalChart
import TernarySextic.TernarySexticProof.ProductSpaces

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Dimension obstruction to a common factor of the `(3,3)` minors

For five independent columns `(a_i,c_i)`, pivoting at a nonzero scalar
cofactor produces four independent quadratic-scalar minors.  Consequently
those four quadrics cannot all be multiples of one nonzero linear form: the
space of such multiples has dimension only three.  Thus the saturated-minor
chart is not the generic consequence of gcd-freeness; it is incompatible
with linear independence whenever the scalar row is nonzero.
-/

/-- The first four pivot differences of a five-tuple, with the last entry as
pivot. -/
def pivotDifferenceFamily
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin 5 → V) (c : Fin 5 → ℝ) : Fin 4 → V :=
  ![c 4 • u 0 - c 0 • u 4,
    c 4 • u 1 - c 1 • u 4,
    c 4 • u 2 - c 2 • u 4,
    c 4 • u 3 - c 3 • u 4]

/-- Pivot differences remain independent when the original five vectors are
independent and the pivot scalar is nonzero. -/
theorem pivotDifferenceFamily_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin 5 → V) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0) :
    LinearIndependent ℝ (pivotDifferenceFamily u c) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro r hr i
  let d : Fin 5 → ℝ :=
    ![r 0 * c 4, r 1 * c 4, r 2 * c 4, r 3 * c 4,
      -(r 0 * c 0 + r 1 * c 1 + r 2 * c 2 + r 3 * c 3)]
  have hdSum : ∑ k : Fin 5, d k • u k = 0 := by
    calc
      (∑ k : Fin 5, d k • u k) =
          ∑ k : Fin 4, r k • pivotDifferenceFamily u c k := by
        simp [d, pivotDifferenceFamily, Fin.sum_univ_four,
          Fin.sum_univ_five, smul_sub, add_smul, mul_smul]
        abel
      _ = 0 := hr
  have hd := hu d hdSum
  fin_cases i
  · have hi := hd (0 : Fin 5)
    simp [d] at hi
    exact hi.resolve_right hc
  · have hi := hd (1 : Fin 5)
    simp [d] at hi
    exact hi.resolve_right hc
  · have hi := hd (2 : Fin 5)
    simp [d] at hi
    exact hi.resolve_right hc
  · have hi := hd (3 : Fin 5)
    simp [d] at hi
    exact hi.resolve_right hc

/-- The four quadratic-scalar cofactors pivoted at the last column. -/
def quadraticScalarPivotMinorFamily
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ) : Fin 4 → Form 2 :=
  ![quadraticScalarCofactorMinor a c 0 4,
    quadraticScalarCofactorMinor a c 1 4,
    quadraticScalarCofactorMinor a c 2 4,
    quadraticScalarCofactorMinor a c 3 4]

/-- Multiplication by a fixed polynomial, as a real-linear map. -/
def polyMulLeftLinear (h : Poly) : Poly →ₗ[ℝ] Poly where
  toFun f := h * f
  map_add' f g := mul_add h f g
  map_smul' r f := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    ring

/-- A complete-intersection presentation transports the independent pivot
differences of the cubics back to four independent quadratic minors. -/
theorem quadraticScalarPivotMinorFamily_linearIndependent
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    LinearIndependent ℝ (quadraticScalarPivotMinorFamily a c) := by
  have hpivot : LinearIndependent ℝ (pivotDifferenceFamily u c) :=
    pivotDifferenceFamily_linearIndependent u c hu hc
  rw [Fintype.linearIndependent_iff] at hpivot ⊢
  intro r hr i
  apply hpivot r ?_ i
  calc
    (∑ k : Fin 4, r k • pivotDifferenceFamily u c k) =
        formMul e
          (∑ k : Fin 4, r k • quadraticScalarPivotMinorFamily a c k) := by
      apply Subtype.ext
      simp [quadraticScalarPivotMinorFamily, pivotDifferenceFamily,
        quadraticScalarCofactorMinor, hdecomp, Fin.sum_univ_four,
        formMul, MvPolynomial.smul_eq_C_mul]
      ring
    _ = 0 := by rw [hr, formMul_zero_right]

/-- Four independent pivot minors cannot all be divided by one nonzero
linear form into linear cofactors: four divided cofactors would then be
independent in the three-dimensional space of linear forms. -/
theorem no_commonLinearFactor_quadraticScalarPivotMinors
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    ¬ ∃ h : Form 1, ∃ D : Fin 5 → Fin 5 → Form 1,
      h ≠ 0 ∧ ∀ i j : Fin 5,
        quadraticScalarCofactorMinor a c i j = formMul h (D i j) := by
  intro hfactor
  obtain ⟨h, D, _hh, hD⟩ := hfactor
  let d : Fin 4 → Form 1 := ![D 0 4, D 1 4, D 2 4, D 3 4]
  have hminorLI : LinearIndependent ℝ
      (quadraticScalarPivotMinorFamily a c) :=
    quadraticScalarPivotMinorFamily_linearIndependent
      u e g a c hu hc hdecomp
  have hmulLI : LinearIndependent ℝ (fun i : Fin 4 ↦ formMul h (d i)) := by
    have heq : (fun i : Fin 4 ↦ formMul h (d i)) =
        quadraticScalarPivotMinorFamily a c := by
      funext i
      fin_cases i <;> simp [d, quadraticScalarPivotMinorFamily, hD]
    rw [heq]
    exact hminorLI
  have hdLI : LinearIndependent ℝ d := by
    apply LinearIndependent.of_comp (formMulLeft h)
    simpa only [Function.comp_apply, formMulLeft_apply] using hmulLI
  have hdDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range d)) = 4 := by
    rw [finrank_span_eq_card hdLI]
    simp
  have hle := (Submodule.span ℝ (Set.range d)).finrank_le
  rw [hdDim, finrank_form_one] at hle
  omega

/-- Stronger obstruction in the exact format used by the saturated chart:
even allowing an arbitrary polynomial common factor, four divided linear
cofactors cannot represent the independent pivot minors. -/
theorem no_polynomialFactor_quadraticScalarPivotMinors
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u) (hc : c 4 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    ¬ ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 1,
      ∀ i j : Fin 5,
        (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1 := by
  intro hfactor
  obtain ⟨h, D, hD⟩ := hfactor
  let d : Fin 4 → Form 1 := ![D 0 4, D 1 4, D 2 4, D 3 4]
  have hminorLI : LinearIndependent ℝ
      (quadraticScalarPivotMinorFamily a c) :=
    quadraticScalarPivotMinorFamily_linearIndependent
      u e g a c hu hc hdecomp
  have hminorValLI : LinearIndependent ℝ
      (fun i : Fin 4 ↦ (quadraticScalarPivotMinorFamily a c i).1) := by
    apply hminorLI.map' (formSpace 2).subtype
    exact LinearMap.ker_eq_bot.mpr Subtype.coe_injective
  have hmulLI : LinearIndependent ℝ
      (fun i : Fin 4 ↦ h * (d i).1) := by
    have heq : (fun i : Fin 4 ↦ h * (d i).1) =
        fun i : Fin 4 ↦ (quadraticScalarPivotMinorFamily a c i).1 := by
      funext i
      fin_cases i <;> simp [d, quadraticScalarPivotMinorFamily, hD]
    rw [heq]
    exact hminorValLI
  have hdValLI : LinearIndependent ℝ (fun i : Fin 4 ↦ (d i).1) := by
    apply LinearIndependent.of_comp (polyMulLeftLinear h)
    simpa only [Function.comp_apply, polyMulLeftLinear] using hmulLI
  have hdLI : LinearIndependent ℝ d := by
    apply LinearIndependent.of_comp (formSpace 1).subtype
    simpa only [Function.comp_apply] using hdValLI
  have hdDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range d)) = 4 := by
    rw [finrank_span_eq_card hdLI]
    simp
  have hle := (Submodule.span ℝ (Set.range d)).finrank_le
  rw [hdDim, finrank_form_one] at hle
  omega

/-- Permutation-invariant form of the obstruction: any nonzero entry of the
scalar row can be moved to the pivot position. -/
theorem no_polynomialFactor_quadraticScalarMinors_of_permutation
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u)
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    ¬ ∃ h : Poly, ∃ D : Fin 5 → Fin 5 → Form 1,
      ∀ i j : Fin 5,
        (quadraticScalarCofactorMinor a c i j).1 = h * (D i j).1 := by
  let u' : Fin 5 → Form 3 := fun i ↦ u (sigma i)
  let a' : Fin 5 → Form 2 := fun i ↦ a (sigma i)
  let c' : Fin 5 → ℝ := fun i ↦ c (sigma i)
  have hu' : LinearIndependent ℝ u' := hu.comp sigma sigma.injective
  have hc' : c' 4 ≠ 0 := hc
  have hdecomp' : ∀ i : Fin 5,
      u' i = formMul e (a' i) + c' i • g := fun i ↦ hdecomp (sigma i)
  intro hfactor
  obtain ⟨h, D, hD⟩ := hfactor
  apply no_polynomialFactor_quadraticScalarPivotMinors
    u' e g a' c' hu' hc' hdecomp'
  refine ⟨h, fun i j ↦ D (sigma i) (sigma j), ?_⟩
  intro i j
  exact hD (sigma i) (sigma j)

/-- In a gcd-free complete-intersection presentation the scalar cofactor row
cannot vanish identically; otherwise the complete-intersection linear
generator would divide all five factor cubics. -/
theorem exists_scalarCofactor_ne_zero_of_gcdFree
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (he : e.1 ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u) :
    ∃ i : Fin 5, c i ≠ 0 := by
  by_contra hzero
  push Not at hzero
  apply hgcdFree
  refine ⟨e, a, he, ?_⟩
  intro i
  have hi := congrArg Subtype.val (hdecomp i)
  simpa [admissiblePointCubics, hzero i] using hi

end TernarySextic
