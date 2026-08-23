import TernarySextic.TernarySexticProof.ProductSpaces
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section

namespace TernarySextic

open scoped BigOperators MonomialOrder

/-! The finite leading-monomial reduction for the ternary cubic Macaulay
step.  A dehomogenized tagged degree-`d` monomial is represented by its two
visible exponents; the missing homogeneous exponent is `d - x - y`. -/

/-- Pairs of visible exponents whose total is at most `d`. -/
abbrev BoundedExponentPair (d : ℕ) :=
  {f : Fin 2 → Fin (d + 1) // ∑ i, (f i).val ≤ d}

abbrev CubicExponent := BoundedExponentPair 3

abbrev QuarticExponent := BoundedExponentPair 4

/-- Regard a cubic exponent as a quartic exponent, corresponding to
multiplication by the homogenizing variable. -/
def cubicExponentHomogenizingSuccessor
    (s : CubicExponent) : QuarticExponent :=
  ⟨fun i ↦ Fin.castLE (by omega) (s.1 i), by
    simpa using s.2.trans (by omega)⟩

/-- Add one to one of the two visible exponents. -/
def cubicExponentVariableSuccessor
    (s : CubicExponent) (j : Fin 2) : QuarticExponent :=
  ⟨fun i ↦
      ⟨(s.1 i).val + if i = j then 1 else 0, by
        have hi := (s.1 i).isLt
        by_cases hij : i = j <;> simp [hij] <;> omega⟩,
    by
      have hs := s.2
      simp only [Fin.sum_univ_two] at hs ⊢
      fin_cases j <;> simp <;> omega⟩

/-- The `{z,x,y}` monomial shadow of a set of ternary cubic monomials. -/
def cubicExponentShadow (S : Finset CubicExponent) :
    Finset QuarticExponent :=
  S.image cubicExponentHomogenizingSuccessor ∪
    S.image (fun s ↦ cubicExponentVariableSuccessor s 0) ∪
    S.image (fun s ↦ cubicExponentVariableSuccessor s 1)

/-- Seven cubic leading monomials have at least twelve distinct linear
successors.  This is the finite `h₃ = 3` Macaulay count. -/
theorem cubicExponentShadow_card_ge_twelve_of_card_seven :
    ∀ S : Finset CubicExponent,
      S.card = 7 → 12 ≤ (cubicExponentShadow S).card := by
  native_decide

/-- Eight cubic leading monomials have at least thirteen distinct linear
successors. -/
theorem cubicExponentShadow_card_ge_thirteen_of_card_eight :
    ∀ S : Finset CubicExponent,
      S.card = 8 → 13 ≤ (cubicExponentShadow S).card := by
  native_decide

/-- Nine cubic leading monomials have at least fourteen distinct linear
successors. -/
theorem cubicExponentShadow_card_ge_fourteen_of_card_nine :
    ∀ S : Finset CubicExponent,
      S.card = 9 → 14 ≤ (cubicExponentShadow S).card := by
  native_decide

/-- Six cubic leading monomials have at least ten distinct linear
successors. -/
theorem cubicExponentShadow_card_ge_ten_of_card_six :
    ∀ S : Finset CubicExponent,
      S.card = 6 → 10 ≤ (cubicExponentShadow S).card := by
  native_decide

/-- Five cubic leading monomials have at least nine distinct linear
successors. -/
theorem cubicExponentShadow_card_ge_nine_of_card_five :
    ∀ S : Finset CubicExponent,
      S.card = 5 → 9 ≤ (cubicExponentShadow S).card := by
  native_decide

private theorem finsuppExponent_sum_eq_finset_sum
    (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e ↦ e) = ∑ i, s i := by
  rw [Finsupp.sum_fintype]
  intro i
  simp

private theorem finsuppExponent_value_lt
    (d : ℕ) (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ d) (i : Fin 2) :
    s i < d + 1 := by
  have hle : s i ≤ s.sum (fun _ e ↦ e) := by
    simpa using
      (Finsupp.single_eval_le_sum (f := s) (g := fun n : ℕ ↦ n)
        (by simp) (fun n ↦ Nat.zero_le n) i)
  omega

/-- Package a finitely supported exponent with its explicit degree bound. -/
def boundedExponentPairOfFinsupp
    (d : ℕ) (s : Fin 2 →₀ ℕ)
    (hs : s.sum (fun _ e ↦ e) ≤ d) : BoundedExponentPair d :=
  ⟨fun i ↦ ⟨s i, finsuppExponent_value_lt d s hs i⟩, by
    simpa [finsuppExponent_sum_eq_finset_sum s] using hs⟩

/-- The lexicographically leading visible exponent of a nonzero tagged
form. -/
def formLeadingExponent {d : ℕ}
    (f : Form d) (hf : f ≠ 0) : BoundedExponentPair d := by
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  have hdegreeMem : m.degree f.1 ∈ f.1.support :=
    m.degree_mem_support hfval
  have hdegree :
      (m.degree f.1).sum (fun _ e ↦ e) ≤ d :=
    (MvPolynomial.le_totalDegree hdegreeMem).trans f.2
  exact boundedExponentPairOfFinsupp d (m.degree f.1) hdegree

/-- Cubic specialization of `formLeadingExponent`. -/
def cubicLeadingExponent (f : Form 3) (hf : f ≠ 0) : CubicExponent :=
  formLeadingExponent f hf

/-- The leading exponent package retains the underlying monomial-order
degree. -/
theorem formLeadingExponent_val
    {d : ℕ} (f : Form d) (hf : f ≠ 0) (i : Fin 2) :
    ((formLeadingExponent f hf).1 i).val =
      (MonomialOrder.lex.degree f.1) i := by
  rfl

theorem cubicLeadingExponent_val
    (f : Form 3) (hf : f ≠ 0) (i : Fin 2) :
    ((cubicLeadingExponent f hf).1 i).val =
      (MonomialOrder.lex.degree f.1) i := by
  rfl

private theorem cubicExponentHomogenizingSuccessor_val
    (s : CubicExponent) (i : Fin 2) :
    ((cubicExponentHomogenizingSuccessor s).1 i).val =
      (s.1 i).val := by
  rfl

private theorem cubicExponentVariableSuccessor_val
    (s : CubicExponent) (j i : Fin 2) :
    ((cubicExponentVariableSuccessor s j).1 i).val =
      (s.1 i).val + if i = j then 1 else 0 := by
  rfl

/-- The hidden homogeneous variable is the constant polynomial in the
dehomogenized chart. -/
def homogenizingLinearForm : Form 1 :=
  ⟨1, by simp⟩

/-- One of the two visible coordinate linear forms. -/
def variableLinearForm (j : Fin 2) : Form 1 :=
  ⟨MvPolynomial.X j, (MvPolynomial.totalDegree_X (R := ℝ) j).le⟩

theorem homogenizingLinearForm_ne_zero :
    homogenizingLinearForm ≠ 0 := by
  intro hzero
  have hval := congrArg Subtype.val hzero
  simp [homogenizingLinearForm] at hval

theorem variableLinearForm_ne_zero (j : Fin 2) :
    variableLinearForm j ≠ 0 := by
  intro hzero
  have hval := congrArg Subtype.val hzero
  change MvPolynomial.X j = 0 at hval
  exact MvPolynomial.X_ne_zero j hval

theorem formMul_homogenizing_ne_zero
    {f : Form 3} (hf : f ≠ 0) :
    formMul f homogenizingLinearForm ≠ 0 := by
  intro hzero
  apply hf
  apply formMulRight_injective homogenizingLinearForm_ne_zero
  simpa using hzero

theorem formMul_variable_ne_zero
    {f : Form 3} (hf : f ≠ 0) (j : Fin 2) :
    formMul f (variableLinearForm j) ≠ 0 := by
  intro hzero
  apply hf
  apply formMulRight_injective (variableLinearForm_ne_zero j)
  simpa using hzero

private theorem lexDegree_formMul_homogenizing
    (f : Form 3) :
    MonomialOrder.lex.degree
        (formMul f homogenizingLinearForm).1 =
      MonomialOrder.lex.degree f.1 := by
  simp [formMul, homogenizingLinearForm]

private theorem lexDegree_formMul_variable
    (f : Form 3) (hf : f ≠ 0) (j : Fin 2) :
    MonomialOrder.lex.degree (formMul f (variableLinearForm j)).1 =
      MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
  have hfval : f.1 ≠ 0 := by
    intro hzero
    exact hf (Subtype.ext hzero)
  calc
    MonomialOrder.lex.degree
        (formMul f (variableLinearForm j)).1 =
        MonomialOrder.lex.degree f.1 +
          MonomialOrder.lex.degree (MvPolynomial.X j) := by
      exact MonomialOrder.lex.degree_mul hfval
        (MvPolynomial.X_ne_zero (R := ℝ) j)
    _ = MonomialOrder.lex.degree f.1 + Finsupp.single j 1 := by
      rw [MonomialOrder.degree_X]

theorem cubicLeadingExponent_formMul_homogenizing
    (f : Form 3) (hf : f ≠ 0) :
    formLeadingExponent
        (formMul f homogenizingLinearForm)
        (formMul_homogenizing_ne_zero hf) =
      cubicExponentHomogenizingSuccessor
        (cubicLeadingExponent f hf) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val,
    cubicExponentHomogenizingSuccessor_val,
    cubicLeadingExponent_val,
    lexDegree_formMul_homogenizing]

theorem cubicLeadingExponent_formMul_variable
    (f : Form 3) (hf : f ≠ 0) (j : Fin 2) :
    formLeadingExponent
        (formMul f (variableLinearForm j))
        (formMul_variable_ne_zero hf j) =
      cubicExponentVariableSuccessor
        (cubicLeadingExponent f hf) j := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [formLeadingExponent_val,
    cubicExponentVariableSuccessor_val,
    cubicLeadingExponent_val,
    lexDegree_formMul_variable f hf j]
  by_cases hij : i = j
  · subst i
    simp
  · simp [hij]

/-- Polynomials with pairwise distinct leading monomials are linearly
independent.  This elementary form is convenient for selecting one product
for every exponent in a shadow. -/
theorem linearIndependent_forms_of_injective_lexDegree
    {d : ℕ} {ι : Type*} [Fintype ι]
    (q : ι → Form d) (hne : ∀ i, q i ≠ 0)
    (hinj : Function.Injective
      (fun i ↦ MonomialOrder.lex.degree (q i).1)) :
    LinearIndependent ℝ q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  let active : Finset ι := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have hactive : active.Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact hci
  let degrees : Finset m.syn :=
    active.image (fun j ↦ m.toSyn (m.degree (q j).1))
  have hdegrees : degrees.Nonempty := hactive.image _
  let delta : m.syn := degrees.max' hdegrees
  have hdeltaMem : delta ∈ degrees :=
    Finset.max'_mem degrees hdegrees
  obtain ⟨j, hjactive, hjdegree⟩ :=
    Finset.mem_image.mp hdeltaMem
  have hjc : c j ≠ 0 := (Finset.mem_filter.mp hjactive).2
  let coeffMap : Form d →ₗ[ℝ] ℝ :=
    (MvPolynomial.lcoeff ℝ (m.degree (q j).1)).comp
      (formSpace d).subtype
  have hcoeff :
      ∑ k, c k * (q k).1.coeff (m.degree (q j).1) = 0 := by
    have hval := congrArg coeffMap hc
    simpa [coeffMap] using hval
  have hsum := hcoeff
  rw [Finset.sum_eq_single j] at hsum
  · have hjval : (q j).1 ≠ 0 := by
      intro hzero
      exact hne j (Subtype.ext hzero)
    have hjlead :
        (q j).1.coeff (m.degree (q j).1) ≠ 0 :=
      m.coeff_degree_ne_zero_iff.mpr hjval
    exact hjc ((mul_eq_zero.mp hsum).resolve_right hjlead)
  · intro k _hk hkj
    by_cases hck : c k = 0
    · simp [hck]
    · have hkactive : k ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
      have hkdegreeMem :
          m.toSyn (m.degree (q k).1) ∈ degrees :=
        Finset.mem_image.mpr ⟨k, hkactive, rfl⟩
      have hleDelta :
          m.toSyn (m.degree (q k).1) ≤ delta :=
        Finset.le_max' degrees _ hkdegreeMem
      have hle :
          m.toSyn (m.degree (q k).1) ≤
            m.toSyn (m.degree (q j).1) := by
        simpa [hjdegree] using hleDelta
      have hdegreeNe :
          m.degree (q k).1 ≠ m.degree (q j).1 := by
        intro heq
        exact hkj (hinj heq)
      have hsynNe :
          m.toSyn (m.degree (q k).1) ≠
            m.toSyn (m.degree (q j).1) := by
        intro heq
        exact hdegreeNe (m.toSyn.injective heq)
      have hlt :
          m.degree (q k).1 ≺[m] m.degree (q j).1 :=
        lt_of_le_of_ne hle hsynNe
      rw [m.coeff_eq_zero_of_lt hlt, mul_zero]
  · simp

/-- Row-echelon reduction for an injectively represented finite-dimensional
space of cubics.  Recursively remove the hyperplane on which the leading
coefficient of a chosen nonzero vector vanishes. -/
private theorem exists_finset_with_injective_lexDegree_of_finrank
    (d : ℕ) :
    ∀ (n : ℕ) (U : Type*) [AddCommGroup U] [Module ℝ U]
      [FiniteDimensional ℝ U],
      ∀ (e : U →ₗ[ℝ] Form d), Function.Injective e →
        Module.finrank ℝ U = n →
        ∃ S : Finset U,
          S.card = Module.finrank ℝ U ∧
          (∀ u ∈ S, e u ≠ 0) ∧
          Set.InjOn
            (fun u ↦ MonomialOrder.lex.degree (e u).1) S := by
  intro n
  induction n with
  | zero =>
      intro U _ _ _ e _hinj hdim
      refine ⟨∅, by simp [hdim], ?_, ?_⟩
      · simp
      · simp
  | succ n ih =>
      intro U _ _ _ e hinj hdim
      classical
      have hpos : 0 < Module.finrank ℝ U := by omega
      obtain ⟨u, hu⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have heu : e u ≠ 0 := by
        intro hzero
        apply hu
        apply hinj
        simpa using hzero
      let m : MonomialOrder (Fin 2) := MonomialOrder.lex
      let p : Fin 2 →₀ ℕ := m.degree (e u).1
      let phi : U →ₗ[ℝ] ℝ :=
        (MvPolynomial.lcoeff ℝ p).comp
          ((formSpace d).subtype.comp e)
      have heval : (e u).1 ≠ 0 := by
        intro hzero
        exact heu (Subtype.ext hzero)
      have hphiu : phi u ≠ 0 := by
        change (e u).1.coeff p ≠ 0
        exact m.coeff_degree_ne_zero_iff.mpr heval
      have hrange : LinearMap.range phi = ⊤ := by
        apply top_unique
        intro r _hr
        refine ⟨(r / phi u) • u, ?_⟩
        rw [map_smul]
        change (r / phi u) * phi u = r
        exact div_mul_cancel₀ r hphiu
      have hrankNullity := phi.finrank_range_add_finrank_ker
      have hrangeRank :
          Module.finrank ℝ (LinearMap.range phi) = 1 := by
        rw [hrange]
        simp
      have hkerRank :
          Module.finrank ℝ (LinearMap.ker phi) = n := by
        rw [hrangeRank, hdim] at hrankNullity
        omega
      let eKer : LinearMap.ker phi →ₗ[ℝ] Form d :=
        e.comp (LinearMap.ker phi).subtype
      have heKer : Function.Injective eKer := by
        intro a b hab
        apply Subtype.ext
        apply hinj
        exact hab
      obtain ⟨S, hScard, hSne, hSdegree⟩ :=
        ih (LinearMap.ker phi) eKer heKer hkerRank
      let inclusion : LinearMap.ker phi ↪ U :=
        ⟨Subtype.val, Subtype.val_injective⟩
      let T : Finset U := S.map inclusion
      have huT : u ∉ T := by
        intro huMem
        obtain ⟨w, _hwS, hwu⟩ := Finset.mem_map.mp huMem
        apply hphiu
        rw [← hwu]
        exact w.2
      have hTne : ∀ v ∈ T, e v ≠ 0 := by
        intro v hv
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_map.mp hv
        exact hSne w hwS
      have hTdegreeNe :
          ∀ v ∈ T,
            m.degree (e v).1 ≠ m.degree (e u).1 := by
        intro v hv hdegree
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_map.mp hv
        have hew : eKer w ≠ 0 := hSne w hwS
        have hewVal : (eKer w).1 ≠ 0 := by
          intro hzero
          exact hew (Subtype.ext hzero)
        have hlead : (eKer w).1.coeff (m.degree (eKer w).1) ≠ 0 :=
          m.coeff_degree_ne_zero_iff.mpr hewVal
        have hcoeff : (eKer w).1.coeff p ≠ 0 := by
          change (e (w : U)).1.coeff p ≠ 0
          change (e (w : U)).1.coeff
            (m.degree (e (w : U)).1) ≠ 0 at hlead
          dsimp only [p]
          rw [← hdegree]
          exact hlead
        have hwzero : phi w = 0 := w.2
        have hcoeffZero : (eKer w).1.coeff p = 0 := by
          change (e (w : U)).1.coeff p = 0
          change (e (w : U)).1.coeff p = 0 at hwzero
          exact hwzero
        exact hcoeff hcoeffZero
      refine ⟨insert u T, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem huT, Finset.card_map,
          hScard, hkerRank, hdim]
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvT
        · exact heu
        · exact hTne v hvT
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haT
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · rfl
          · exact (hTdegreeNe b hbT hab.symm).elim
        · rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact (hTdegreeNe a haT hab).elim
          · obtain ⟨w, hwS, rfl⟩ := Finset.mem_map.mp haT
            obtain ⟨z, hzS, rfl⟩ := Finset.mem_map.mp hbT
            exact congrArg Subtype.val (hSdegree hwS hzS hab)

/-- Every tagged-form subspace admits a basis whose leading exponents are
pairwise distinct. -/
theorem exists_finset_basis_with_injective_lexDegree_degree
    {d : ℕ} (Q : Submodule ℝ (Form d)) :
    ∃ S : Finset Q,
      S.card = Module.finrank ℝ Q ∧
      (∀ q ∈ S, (q.1 : Form d) ≠ 0) ∧
      Set.InjOn
        (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form d).1) S := by
  exact exists_finset_with_injective_lexDegree_of_finrank d
    (Module.finrank ℝ Q) Q Q.subtype Subtype.val_injective rfl

/-- Cubic specialization of
`exists_finset_basis_with_injective_lexDegree_degree`. -/
theorem exists_finset_basis_with_injective_lexDegree
    (Q : Submodule ℝ (Form 3)) :
    ∃ S : Finset Q,
      S.card = Module.finrank ℝ Q ∧
      (∀ q ∈ S, (q.1 : Form 3) ≠ 0) ∧
      Set.InjOn
        (fun q : Q ↦ MonomialOrder.lex.degree (q.1 : Form 3).1) S :=
  exists_finset_basis_with_injective_lexDegree_degree Q

/- The next layer connects this closed computation to arbitrary cubic
subspaces.  For the lexicographic monomial order, recursively kill the
coefficient of the largest active leading monomial.  The resulting basis has
distinct leading exponents.  Multiplication by `z`, `x`, and `y` adds exactly
the three successors above, so one product for every shadow exponent is
linearly independent.  The resulting target theorem is:

  `card_le_finrank_cubicProduct_of_leadingExponentSet`

and immediately supplies the unconditional bounds `7 ↦ 12`, `6 ↦ 10`, and
`5 ↦ 9`.  In the equality cases, finite enumeration leaves three six-pivot
shapes and nine five-pivot shapes.  Each is contained in a coordinate-linear
translate of the quadratic triangle; the remaining coefficient relations
are the small Gotzmann equality calculation needed to obtain a genuine
common linear factor. -/

end TernarySextic
