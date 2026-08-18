import TernarySextic.TernarySexticProof.Socp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

open scoped BigOperators

/-! Degree-tagged affine-chart forms and the apolar pairing of a sextic
functional.  Forms are polynomials in two affine variables of total degree
at most the displayed bound. -/

def formSpace (d : ℕ) : Submodule ℝ Poly where
  carrier := {f | f.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)
  smul_mem' := by
    intro r f hf
    exact (MvPolynomial.totalDegree_smul_le r f).trans hf

@[simp] theorem mem_formSpace {d : ℕ} {f : Poly} :
    f ∈ formSpace d ↔ f.totalDegree ≤ d := Iff.rfl

theorem formSpace_eq_restrictTotalDegree (d : ℕ) :
    formSpace d = MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  ext f
  simp [formSpace, MvPolynomial.mem_restrictTotalDegree]

instance formSpace_moduleFinite (d : ℕ) : Module.Finite ℝ (formSpace d) := by
  rw [formSpace_eq_restrictTotalDegree]
  infer_instance

abbrev Form (d : ℕ) := formSpace d

private abbrev FormExponentSet (d : ℕ) :=
  {s : Fin 2 →₀ ℕ // s.sum (fun _ e ↦ e) ≤ d}

private abbrev BoundedExponentPair (d : ℕ) :=
  {f : Fin 2 → Fin (d + 1) // ∑ i, (f i).val ≤ d}

private theorem finsupp_sum_eq_finset_sum (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e ↦ e) = ∑ i, s i := by
  rw [Finsupp.sum_fintype]
  intro i
  simp

private theorem formExponent_value_lt (d : ℕ) (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ d) (i : Fin 2) :
    s i < d + 1 := by
  have hle : s i ≤ s.sum (fun _ e ↦ e) := by
    simpa using
      (Finsupp.single_eval_le_sum (f := s) (g := fun n : ℕ ↦ n)
        (by simp) (fun n ↦ Nat.zero_le n) i)
  omega

private theorem equivFunOnFinite_symm_sum_pair
    (d : ℕ) (f : Fin 2 → Fin (d + 1)) :
    (Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).val)).sum
        (fun _ e ↦ e) = ∑ i, (f i).val := by
  simpa using
    (Finsupp.equivFunOnFinite_symm_sum (f := fun i : Fin 2 ↦ (f i).val))

private def formExponentEquivBoundedPair (d : ℕ) :
    FormExponentSet d ≃ BoundedExponentPair d where
  toFun s := ⟨fun i ↦ ⟨s.1 i, formExponent_value_lt d s.1 s.2 i⟩, by
    simpa [finsupp_sum_eq_finset_sum s.1] using s.2⟩
  invFun f :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f.1 i).val), by
      simpa [equivFunOnFinite_symm_sum_pair d f.1] using f.2⟩
  left_inv := by
    intro s
    apply Subtype.ext
    ext i
    simp
  right_inv := by
    intro f
    apply Subtype.ext
    ext i
    simp

private instance formExponentSet_fintype (d : ℕ) :
    Fintype (FormExponentSet d) :=
  Fintype.ofEquiv (BoundedExponentPair d)
    (formExponentEquivBoundedPair d).symm

theorem finrank_form_eq_natCard (d : ℕ) :
    Module.finrank ℝ (Form d) = Nat.card (FormExponentSet d) := by
  change Module.finrank ℝ (formSpace d) = _
  rw [formSpace_eq_restrictTotalDegree]
  change Module.finrank ℝ
    (MvPolynomial.restrictSupport ℝ
      {n : Fin 2 →₀ ℕ | n.sum (fun _ e ↦ e) ≤ d}) = _
  exact Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport ℝ
      {n : Fin 2 →₀ ℕ | n.sum (fun _ e ↦ e) ≤ d})

private theorem natCard_formExponentSet_zero :
    Nat.card (FormExponentSet 0) = 1 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 0)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_one :
    Nat.card (FormExponentSet 1) = 3 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 1)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_two :
    Nat.card (FormExponentSet 2) = 6 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 2)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_three :
    Nat.card (FormExponentSet 3) = 10 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 3)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_four :
    Nat.card (FormExponentSet 4) = 15 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 4)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_five :
    Nat.card (FormExponentSet 5) = 21 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 5)]
  rw [Nat.card_eq_fintype_card]
  decide

private theorem natCard_formExponentSet_six :
    Nat.card (FormExponentSet 6) = 28 := by
  rw [Nat.card_congr (formExponentEquivBoundedPair 6)]
  rw [Nat.card_eq_fintype_card]
  decide

theorem finrank_form_zero : Module.finrank ℝ (Form 0) = 1 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_zero]

theorem finrank_form_one : Module.finrank ℝ (Form 1) = 3 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_one]

theorem finrank_form_two : Module.finrank ℝ (Form 2) = 6 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_two]

theorem finrank_form_three : Module.finrank ℝ (Form 3) = 10 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_three]

theorem finrank_form_four : Module.finrank ℝ (Form 4) = 15 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_four]

theorem form_finrank_four : Module.finrank ℝ (Form 4) = 15 :=
  finrank_form_four

theorem finrank_form_five : Module.finrank ℝ (Form 5) = 21 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_five]

theorem finrank_form_six : Module.finrank ℝ (Form 6) = 28 := by
  rw [finrank_form_eq_natCard, natCard_formExponentSet_six]

/-- Multiplication with the sum of the declared degree bounds. -/
def formMul {a b : ℕ} (f : Form a) (g : Form b) : Form (a + b) :=
  ⟨f.1 * g.1, by
    exact (MvPolynomial.totalDegree_mul f.1 g.1).trans
      (Nat.add_le_add f.2 g.2)⟩

@[simp] theorem formMul_val {a b : ℕ} (f : Form a) (g : Form b) :
    (formMul f g).1 = f.1 * g.1 := rfl

@[simp] theorem formMul_zero_left {a b : ℕ} (g : Form b) :
    formMul (0 : Form a) g = 0 := by
  apply Subtype.ext
  simp [formMul]

@[simp] theorem formMul_zero_right {a b : ℕ} (f : Form a) :
    formMul f (0 : Form b) = 0 := by
  apply Subtype.ext
  simp [formMul]

@[simp] theorem formMul_add_left {a b : ℕ}
    (f g : Form a) (h : Form b) :
    formMul (f + g) h = formMul f h + formMul g h := by
  apply Subtype.ext
  simp [formMul, add_mul]

@[simp] theorem formMul_add_right {a b : ℕ}
    (f : Form a) (g h : Form b) :
    formMul f (g + h) = formMul f g + formMul f h := by
  apply Subtype.ext
  simp [formMul, mul_add]

@[simp] theorem formMul_smul_left {a b : ℕ}
    (r : ℝ) (f : Form a) (g : Form b) :
    formMul (r • f) g = r • formMul f g := by
  apply Subtype.ext
  simp [formMul, MvPolynomial.smul_eq_C_mul]
  ring

@[simp] theorem formMul_smul_right {a b : ℕ}
    (f : Form a) (r : ℝ) (g : Form b) :
    formMul f (r • g) = r • formMul f g := by
  apply Subtype.ext
  simp [formMul, MvPolynomial.smul_eq_C_mul]
  ring

theorem formMul_comm {a b : ℕ} (f : Form a) (g : Form b) :
    (formMul f g).1 = (formMul g f).1 := by
  simp [formMul, mul_comm]

theorem formMul_assoc {a b c : ℕ}
    (f : Form a) (g : Form b) (h : Form c) :
    (formMul (formMul f g) h).1 = (formMul f (formMul g h)).1 := by
  simp [formMul, mul_assoc]

def formMulLeft {a b : ℕ} (f : Form a) : Form b →ₗ[ℝ] Form (a + b) where
  toFun g := formMul f g
  map_add' := formMul_add_right f
  map_smul' := formMul_smul_right f

def formMulRight {a b : ℕ} (g : Form b) : Form a →ₗ[ℝ] Form (a + b) where
  toFun f := formMul f g
  map_add' := fun f h ↦ formMul_add_left f h g
  map_smul' := fun r f ↦ formMul_smul_left r f g

@[simp] theorem formMulLeft_apply {a b : ℕ} (f : Form a) (g : Form b) :
    formMulLeft f g = formMul f g := rfl

@[simp] theorem formMulRight_apply {a b : ℕ} (f : Form a) (g : Form b) :
    formMulRight g f = formMul f g := rfl

/-- A functional on the ambient affine polynomial ring.  Only its
restrictions to degree at most six are used in the sextic proof. -/
abbrev ApolarFunctional := Module.Dual ℝ Poly

/-- The residual sextic, paired through the fixed dot form. -/
def residualFunctional (B : DotForm) (p : Poly) (u : RankFiveVec) :
    ApolarFunctional where
  toFun f := B f (residual p u)
  map_add' := by
    intro f g
    exact LinearMap.congr_fun (B.map_add f g) (residual p u)
  map_smul' := by
    intro r f
    exact LinearMap.congr_fun (B.map_smul r f) (residual p u)

@[simp] theorem residualFunctional_apply
    (B : DotForm) (p : Poly) (u : RankFiveVec) (f : Poly) :
    residualFunctional B p u f = B f (residual p u) := rfl

/-- The `(a,b)` catalecticant as a map from degree-`a` forms to the dual of
degree-`b` forms. -/
def apolarPairingAt (lambda : ApolarFunctional) (a b : ℕ) :
    Form a →ₗ[ℝ] Module.Dual ℝ (Form b) where
  toFun f := {
    toFun := fun g ↦ lambda (f.1 * g.1)
    map_add' := by
      intro g h
      rw [Submodule.coe_add, mul_add, map_add]
    map_smul' := by
      intro r g
      rw [Submodule.coe_smul]
      calc
        lambda (f.1 * (r • g.1)) =
            lambda (r • (f.1 * g.1)) := by
          congr 1
          simp only [MvPolynomial.smul_eq_C_mul]
          ring
        _ = r • lambda (f.1 * g.1) := map_smul lambda r _
        _ = r * lambda (f.1 * g.1) := by simp }
  map_add' := by
    intro f g
    ext h
    change lambda ((f.1 + g.1) * h.1) =
      lambda (f.1 * h.1) + lambda (g.1 * h.1)
    rw [add_mul, map_add]
  map_smul' := by
    intro r f
    ext g
    rw [Submodule.coe_smul]
    calc
      lambda ((r • f.1) * g.1) =
          lambda (r • (f.1 * g.1)) := by
        congr 1
        simp only [MvPolynomial.smul_eq_C_mul]
        rw [mul_assoc]
      _ = r • lambda (f.1 * g.1) := map_smul lambda r _
      _ = r * lambda (f.1 * g.1) := by simp

@[simp] theorem apolarPairingAt_apply
    (lambda : ApolarFunctional) {a b : ℕ} (f : Form a) (g : Form b) :
    apolarPairingAt lambda a b f g = lambda (f.1 * g.1) := rfl

def leftApolarKernel (lambda : ApolarFunctional) (a b : ℕ) :
    Submodule ℝ (Form a) := LinearMap.ker (apolarPairingAt lambda a b)

@[simp] theorem mem_leftApolarKernel
    {lambda : ApolarFunctional} {a b : ℕ} {f : Form a} :
    f ∈ leftApolarKernel lambda a b ↔
      ∀ g : Form b, lambda (f.1 * g.1) = 0 := by
  rw [leftApolarKernel, LinearMap.mem_ker]
  constructor
  · intro hf g
    exact LinearMap.congr_fun hf g
  · intro hf
    ext g
    exact hf g

/-- The Hilbert value is the catalecticant rank. -/
def apolarHilbertValue (lambda : ApolarFunctional) (a b : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (apolarPairingAt lambda a b))

theorem apolarHilbertValue_eq_finrank_range
    (lambda : ApolarFunctional) (a b : ℕ) :
    apolarHilbertValue lambda a b =
      Module.finrank ℝ (LinearMap.range (apolarPairingAt lambda a b)) := rfl

/-- The annihilator propagates after multiplication. -/
theorem formMul_mem_leftApolarKernel
    {lambda : ApolarFunctional} {a b c : ℕ}
    (f : Form a) (g : Form b)
    (hf : f ∈ leftApolarKernel lambda a (b + c)) :
    formMul f g ∈ leftApolarKernel lambda (a + b) c := by
  rw [mem_leftApolarKernel] at hf ⊢
  intro h
  have hz := hf (formMul g h)
  simpa [formMul, mul_assoc] using hz

/-- Right-factor version of apolar propagation. -/
theorem formMul_mem_leftApolarKernel_of_right
    {lambda : ApolarFunctional} {a b c : ℕ}
    (f : Form a) (g : Form b)
    (hg : g ∈ leftApolarKernel lambda b (a + c)) :
    formMul f g ∈ leftApolarKernel lambda (a + b) c := by
  rw [mem_leftApolarKernel] at hg ⊢
  intro h
  have hz := hg (formMul f h)
  simpa [formMul, mul_assoc, mul_comm, mul_left_comm] using hz

end TernarySextic
