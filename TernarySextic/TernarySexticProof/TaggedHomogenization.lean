import TernarySextic.TernarySexticProof.Apolar
import Mathlib.Data.Fin.Embedding
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Homogenization of the affine-chart model `Form d` into three honest
homogeneous variables.  The first two homogeneous coordinates are the affine
variables and the last coordinate is the homogenizing variable. -/

abbrev HomPoly := MvPolynomial (Fin 3) ℝ

private def affineVariableEmbedding : Fin 2 ↪ Fin 3 := Fin.castSuccEmb

private def affineExponent (s : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.embDomain affineVariableEmbedding s

private def homogenizedExponent (d : ℕ) (s : Fin 2 →₀ ℕ) :
    Fin 3 →₀ ℕ :=
  affineExponent s +
    Finsupp.single (Fin.last 2) (d - s.sum (fun _ e ↦ e))

/-- Homogenize a degree-at-most-`d` affine form to an honestly homogeneous
polynomial of degree `d` in three variables. -/
def homogenizeForm {d : ℕ} (f : Form d) : HomPoly :=
  f.1.sum fun s c ↦ MvPolynomial.monomial (homogenizedExponent d s) c

private def dehomogenizeVariable : Fin 3 → Poly :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, 1]

/-- Set the homogenizing coordinate equal to one. -/
def dehomogenizeHomPoly : HomPoly →+* Poly :=
  MvPolynomial.eval₂Hom MvPolynomial.C dehomogenizeVariable

@[simp] theorem dehomogenizeHomPoly_X (i : Fin 3) :
    dehomogenizeHomPoly (MvPolynomial.X i) = dehomogenizeVariable i := by
  simp [dehomogenizeHomPoly]

@[simp] theorem dehomogenizeVariable_zero :
    dehomogenizeVariable 0 = MvPolynomial.X 0 := rfl

@[simp] theorem dehomogenizeVariable_one :
    dehomogenizeVariable 1 = MvPolynomial.X 1 := rfl

@[simp] theorem dehomogenizeVariable_two :
    dehomogenizeVariable 2 = 1 := rfl

@[simp] private theorem affineExponent_castSucc
    (s : Fin 2 →₀ ℕ) (i : Fin 2) :
    affineExponent s i.castSucc = s i := by
  exact Finsupp.embDomain_apply_self affineVariableEmbedding s i

@[simp] private theorem affineExponent_zero (s : Fin 2 →₀ ℕ) :
    affineExponent s (0 : Fin 3) = s 0 := by
  simpa using affineExponent_castSucc s (0 : Fin 2)

@[simp] private theorem affineExponent_one (s : Fin 2 →₀ ℕ) :
    affineExponent s (1 : Fin 3) = s 1 := by
  simpa using affineExponent_castSucc s (1 : Fin 2)

@[simp] private theorem affineExponent_last (s : Fin 2 →₀ ℕ) :
    affineExponent s (Fin.last 2) = 0 := by
  apply Finsupp.embDomain_notin_range
  rintro ⟨i, hi⟩
  have hval := congrArg Fin.val hi
  simp [affineVariableEmbedding] at hval
  omega

private theorem affineExponent_sum (s : Fin 2 →₀ ℕ) :
    (affineExponent s).sum (fun _ e ↦ e) =
      s.sum (fun _ e ↦ e) := by
  simp [affineExponent, Finsupp.sum_embDomain]

@[simp] private theorem homogenizedExponent_zero
    (d : ℕ) (s : Fin 2 →₀ ℕ) :
    homogenizedExponent d s 0 = s 0 := by
  rw [homogenizedExponent, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide), add_zero]
  exact affineExponent_zero s

@[simp] private theorem homogenizedExponent_one
    (d : ℕ) (s : Fin 2 →₀ ℕ) :
    homogenizedExponent d s 1 = s 1 := by
  rw [homogenizedExponent, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide), add_zero]
  exact affineExponent_one s

@[simp] private theorem homogenizedExponent_last
    (d : ℕ) (s : Fin 2 →₀ ℕ) :
    homogenizedExponent d s (Fin.last 2) =
      d - s.sum (fun _ e ↦ e) := by
  rw [homogenizedExponent, Finsupp.add_apply,
    Finsupp.single_eq_same, affineExponent_last, zero_add]

@[simp] private theorem homogenizedExponent_two
    (d : ℕ) (s : Fin 2 →₀ ℕ) :
    homogenizedExponent d s (2 : Fin 3) =
      d - s.sum (fun _ e ↦ e) := by
  rw [show (2 : Fin 3) = Fin.last 2 by decide]
  exact homogenizedExponent_last d s

private theorem homogenizedExponent_degree
    (d : ℕ) (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ d) :
    (homogenizedExponent d s).degree = d := by
  have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype]
    · exact Fin.sum_univ_two _
    · intro i
      simp
  rw [Finsupp.degree_eq_sum]
  simp [Fin.sum_univ_succ, hsum]
  omega

/-- Homogenization really lands in homogeneous degree `d`. -/
theorem homogenizeForm_isHomogeneous {d : ℕ} (f : Form d) :
    (homogenizeForm f).IsHomogeneous d := by
  rw [homogenizeForm, MvPolynomial.sum_def]
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  apply MvPolynomial.isHomogeneous_monomial
  exact homogenizedExponent_degree d s
    ((MvPolynomial.le_totalDegree hs).trans f.2)

private theorem dehomogenize_monomial_homogenizedExponent
    (d : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    dehomogenizeHomPoly
        (MvPolynomial.monomial (homogenizedExponent d s) c) =
      MvPolynomial.monomial s c := by
  simp [dehomogenizeHomPoly, dehomogenizeVariable,
    homogenizedExponent,
    Fin.prod_univ_succ]
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype s (fun n e ↦ MvPolynomial.X n ^ e)
    (by intro i; simp)]
  rw [Fin.prod_univ_two]

private def dehomogenizedExponent (t : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.comapDomain Fin.castSucc t (Fin.castSucc_injective 2).injOn

@[simp] private theorem dehomogenizedExponent_apply
    (t : Fin 3 →₀ ℕ) (i : Fin 2) :
    dehomogenizedExponent t i = t i.castSucc := by
  simp [dehomogenizedExponent, Finsupp.comapDomain_apply]

private theorem dehomogenize_monomial
    (t : Fin 3 →₀ ℕ) (c : ℝ) :
    dehomogenizeHomPoly (MvPolynomial.monomial t c) =
      MvPolynomial.monomial (dehomogenizedExponent t) c := by
  simp [dehomogenizeHomPoly, dehomogenizeVariable,
    Fin.prod_univ_succ]
  rw [MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype (dehomogenizedExponent t)
    (fun n e ↦ MvPolynomial.X n ^ e) (by intro i; simp)]
  rw [Fin.prod_univ_two]
  simp

private theorem dehomogenize_eq_support_sum (p : HomPoly) :
    dehomogenizeHomPoly p =
      ∑ t ∈ p.support,
        MvPolynomial.monomial (dehomogenizedExponent t) (p.coeff t) := by
  calc
    dehomogenizeHomPoly p =
        dehomogenizeHomPoly
          (∑ t ∈ p.support, MvPolynomial.monomial t (p.coeff t)) := by
      rw [MvPolynomial.support_sum_monomial_coeff]
    _ = ∑ t ∈ p.support,
        dehomogenizeHomPoly (MvPolynomial.monomial t (p.coeff t)) := by
      simp only [map_sum]
    _ = ∑ t ∈ p.support,
        MvPolynomial.monomial (dehomogenizedExponent t) (p.coeff t) := by
      exact Finset.sum_congr rfl fun t _ht ↦ dehomogenize_monomial t (p.coeff t)

private theorem exponent_eq_of_dehomogenized_eq_of_degree_eq
    {t u : Fin 3 →₀ ℕ}
    (hdrop : dehomogenizedExponent t = dehomogenizedExponent u)
    (hdegree : t.degree = u.degree) :
    t = u := by
  have h₀ : t 0 = u 0 := by
    have h := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) hdrop
    simpa using h
  have h₁ : t 1 = u 1 := by
    have h := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hdrop
    simpa using h
  have hsumt : t.degree = t 0 + t 1 + t 2 := by
    rw [Finsupp.degree_eq_sum]
    simp [Fin.sum_univ_succ, add_assoc]
  have hsumu : u.degree = u 0 + u 1 + u 2 := by
    rw [Finsupp.degree_eq_sum]
    simp [Fin.sum_univ_succ, add_assoc]
  have h₂ : t 2 = u 2 := by omega
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem dehomogenizedExponent_sum_le (t : Fin 3 →₀ ℕ) :
    (dehomogenizedExponent t).sum (fun _ e ↦ e) ≤
      t.sum (fun _ e ↦ e) := by
  have hdrop : (dehomogenizedExponent t).sum (fun _ e ↦ e) =
      t 0 + t 1 := by
    rw [Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro i
      simp
  have htotal : t.sum (fun _ e ↦ e) = t 0 + t 1 + t 2 := by
    rw [Finsupp.sum_fintype]
    · simp [Fin.sum_univ_succ, add_assoc]
    · intro i
      simp
  rw [hdrop, htotal]
  omega

private theorem support_exponent_degree_of_isHomogeneous
    {p : HomPoly} {d : ℕ} (hp : p.IsHomogeneous d)
    {t : Fin 3 →₀ ℕ} (ht : t ∈ p.support) :
    t.degree = d := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp (MvPolynomial.mem_support_iff.mp ht)

private theorem coeff_dehomogenize_eq_of_isHomogeneous
    {p : HomPoly} {d : ℕ} (hp : p.IsHomogeneous d)
    {t : Fin 3 →₀ ℕ} (htDegree : t.degree = d) :
    MvPolynomial.coeff (dehomogenizedExponent t)
        (dehomogenizeHomPoly p) = p.coeff t := by
  rw [dehomogenize_eq_support_sum, MvPolynomial.coeff_sum]
  by_cases ht : t ∈ p.support
  · rw [Finset.sum_eq_single t]
    · simp
    · intro u hu hut
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hdrop
      apply hut
      apply exponent_eq_of_dehomogenized_eq_of_degree_eq hdrop
      rw [support_exponent_degree_of_isHomogeneous hp hu, htDegree]
    · exact fun hnot ↦ (hnot ht).elim
  · rw [MvPolynomial.notMem_support_iff.mp ht]
    apply Finset.sum_eq_zero
    intro u hu
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro hdrop
    apply ht
    have hut : u = t := by
      apply exponent_eq_of_dehomogenized_eq_of_degree_eq hdrop
      rw [support_exponent_degree_of_isHomogeneous hp hu, htDegree]
    rwa [← hut]

/-- Setting the last homogeneous coordinate to one is injective on each
homogeneous degree. -/
theorem dehomogenizeHomPoly_injective_on_isHomogeneous
    {d : ℕ} {p q : HomPoly}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hdehom : dehomogenizeHomPoly p = dehomogenizeHomPoly q) :
    p = q := by
  apply MvPolynomial.ext
  intro t
  by_cases htDegree : t.degree = d
  · have hcoeff := congrArg
      (MvPolynomial.coeff (dehomogenizedExponent t)) hdehom
    rw [coeff_dehomogenize_eq_of_isHomogeneous hp htDegree,
      coeff_dehomogenize_eq_of_isHomogeneous hq htDegree] at hcoeff
    exact hcoeff
  · rw [hp.coeff_eq_zero htDegree, hq.coeff_eq_zero htDegree]

/-- Dehomogenization is a left inverse on every fixed-degree tagged form. -/
@[simp] theorem dehomogenize_homogenizeForm
    {d : ℕ} (f : Form d) :
    dehomogenizeHomPoly (homogenizeForm f) = f.1 := by
  rw [homogenizeForm, MvPolynomial.sum_def, map_sum]
  simp_rw [dehomogenize_monomial_homogenizedExponent]
  exact MvPolynomial.support_sum_monomial_coeff f.1

/-- Fixed-degree homogenization is injective. -/
theorem homogenizeForm_injective (d : ℕ) :
    Function.Injective (@homogenizeForm d) := by
  intro f g hfg
  apply Subtype.ext
  simpa only [dehomogenize_homogenizeForm] using
    congrArg dehomogenizeHomPoly hfg

/-- Dehomogenization cannot increase total degree. -/
theorem totalDegree_dehomogenizeHomPoly_le (p : HomPoly) :
    (dehomogenizeHomPoly p).totalDegree ≤ p.totalDegree := by
  rw [dehomogenize_eq_support_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t ht
  exact (MvPolynomial.totalDegree_monomial_le
    (dehomogenizedExponent t) (p.coeff t)).trans
      ((dehomogenizedExponent_sum_le t).trans
        (MvPolynomial.le_totalDegree ht))

/-- Every honestly homogeneous polynomial of degree `d` is the
homogenization of a degree-tagged affine form.  This is the projective-safe
surjectivity companion to `homogenizeForm_injective`. -/
theorem exists_form_homogenizeForm_eq_of_isHomogeneous
    {d : ℕ} {p : HomPoly} (hp : p.IsHomogeneous d) :
    ∃ f : Form d, homogenizeForm f = p := by
  by_cases hzero : p = 0
  · refine ⟨0, ?_⟩
    rw [hzero, homogenizeForm]
    exact Finsupp.sum_zero_index
  let f : Form d := ⟨dehomogenizeHomPoly p,
    (totalDegree_dehomogenizeHomPoly_le p).trans_eq
      (hp.totalDegree hzero)⟩
  refine ⟨f, ?_⟩
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
    (homogenizeForm_isHomogeneous f) hp
  simp [f]

@[simp] theorem homogenizeForm_zero (d : ℕ) :
    homogenizeForm (0 : Form d) = 0 := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (0 : Form d)
  · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℝ d
  · simp

@[simp] theorem homogenizeForm_add
    {d : ℕ} (f g : Form d) :
    homogenizeForm (f + g) = homogenizeForm f + homogenizeForm g := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (f + g)
  · exact (homogenizeForm_isHomogeneous f).add
      (homogenizeForm_isHomogeneous g)
  · simp

@[simp] theorem homogenizeForm_neg
    {d : ℕ} (f : Form d) :
    homogenizeForm (-f) = -homogenizeForm f := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (-f)
  · exact (homogenizeForm_isHomogeneous f).neg
  · simp

@[simp] theorem homogenizeForm_sub
    {d : ℕ} (f g : Form d) :
    homogenizeForm (f - g) = homogenizeForm f - homogenizeForm g := by
  simp [sub_eq_add_neg]

@[simp] theorem homogenizeForm_smul
    {d : ℕ} (r : ℝ) (f : Form d) :
    homogenizeForm (r • f) = MvPolynomial.C r * homogenizeForm f := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (r • f)
  · exact (homogenizeForm_isHomogeneous f).C_mul r
  · have hC : dehomogenizeHomPoly (MvPolynomial.C r) =
        MvPolynomial.C r := by
      simp [dehomogenizeHomPoly]
    rw [map_mul, dehomogenize_homogenizeForm, hC,
      dehomogenize_homogenizeForm]
    exact MvPolynomial.smul_eq_C_mul f.1 r

/-- Homogenization respects multiplication when the degree tags are added. -/
@[simp] theorem homogenizeForm_formMul
    {a b : ℕ} (f : Form a) (g : Form b) :
    homogenizeForm (formMul f g) = homogenizeForm f * homogenizeForm g := by
  apply dehomogenizeHomPoly_injective_on_isHomogeneous
  · exact homogenizeForm_isHomogeneous (formMul f g)
  · exact (homogenizeForm_isHomogeneous f).mul
      (homogenizeForm_isHomogeneous g)
  · simp [formMul]

private theorem homogenizeForm_ne_zero
    {d : ℕ} {f : Form d} (hf : f ≠ 0) :
    homogenizeForm f ≠ 0 := by
  intro hzero
  apply hf
  apply homogenizeForm_injective d
  simpa using hzero

private theorem homogenizedLinear_irreducible
    {f : Form 1} (hf : f ≠ 0) :
    Irreducible (homogenizeForm f) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · exact (homogenizeForm_isHomogeneous f).totalDegree
      (homogenizeForm_ne_zero hf)
  · intro x hx
    obtain ⟨i, hi⟩ := MvPolynomial.exists_coeff_ne_zero
      (homogenizeForm_ne_zero hf)
    have hxdvd := hx i
    have hxne : x ≠ 0 := by
      intro hxzero
      obtain ⟨y, hy⟩ := hxdvd
      rw [hxzero, zero_mul] at hy
      exact hi hy
    exact isUnit_iff_ne_zero.mpr hxne

/-- Two linearly independent tagged linear forms remain relatively prime
after honest homogenization. -/
theorem homogenizedLinearPair_isRelPrime
    {q : Fin 2 → Form 1} (hqLI : LinearIndependent ℝ q) :
    IsRelPrime (homogenizeForm (q 0)) (homogenizeForm (q 1)) := by
  have hq₀ne : q 0 ≠ 0 := LinearIndependent.ne_zero 0 hqLI
  have hq₁ne : q 1 ≠ 0 := LinearIndependent.ne_zero 1 hqLI
  apply (homogenizedLinear_irreducible hq₀ne).isRelPrime_iff_not_dvd.mpr
  intro hdvd
  obtain ⟨r, hr⟩ := hdvd
  have hH₀ne : homogenizeForm (q 0) ≠ 0 := homogenizeForm_ne_zero hq₀ne
  have hH₁ne : homogenizeForm (q 1) ≠ 0 := homogenizeForm_ne_zero hq₁ne
  have hrne : r ≠ 0 := by
    intro hrzero
    apply hH₁ne
    simpa [hrzero] using hr
  have hdeg₀ : (homogenizeForm (q 0)).totalDegree = 1 :=
    (homogenizeForm_isHomogeneous (q 0)).totalDegree hH₀ne
  have hdeg₁ : (homogenizeForm (q 1)).totalDegree = 1 :=
    (homogenizeForm_isHomogeneous (q 1)).totalDegree hH₁ne
  have hmuldeg := MvPolynomial.totalDegree_mul_of_isDomain hH₀ne hrne
  rw [← hr, hdeg₀, hdeg₁] at hmuldeg
  have hrdeg : r.totalDegree = 0 := by omega
  have hrC : r = MvPolynomial.C (r.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrdeg
  let c : ℝ := r.coeff 0
  have hqSmul : q 1 = c • q 0 := by
    apply Subtype.ext
    have h := congrArg dehomogenizeHomPoly hr
    simp only [map_mul, dehomogenize_homogenizeForm] at h
    rw [hrC] at h
    have hC : dehomogenizeHomPoly (MvPolynomial.C c) =
        MvPolynomial.C c := by
      simp [dehomogenizeHomPoly]
    rw [hC] at h
    simpa [c, MvPolynomial.smul_eq_C_mul, mul_comm] using h
  let coeff : Fin 2 → ℝ := ![c, -1]
  have hrel : ∑ i : Fin 2, coeff i • q i = 0 := by
    rw [Fin.sum_univ_two]
    simp [coeff, hqSmul, smul_smul]
  have hcoeffZero :=
    Fintype.linearIndependent_iff.mp hqLI coeff hrel (1 : Fin 2)
  simp [coeff] at hcoeffZero

end TernarySextic
