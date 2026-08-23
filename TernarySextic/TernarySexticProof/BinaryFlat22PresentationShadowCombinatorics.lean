import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadow

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Finite shadow counts for the flat `(2,2)` presentation module

The normalized complete intersection has presentation

`S(-3) → S(-1) ⊕ S(-2)`.

In coefficient degree three its middle term is `S₂ ⊕ S₁`, with nine
monomials.  We encode the first summand by its ordinary visible exponent and
the second by shifting the first visible exponent by five.  The two tags then
remain disjoint through two multiplications by linear forms.  This reduces
the low-shadow module calculation to a finite statement about bounded
exponent pairs.
-/

/-- Increase only the ambient degree bound, corresponding to multiplication
by the homogenizing variable. -/
def boundedExponentHomogenizingSuccessor
    {d : ℕ} (s : BoundedExponentPair d) : BoundedExponentPair (d + 1) :=
  ⟨fun i ↦ Fin.castLE (by omega) (s.1 i), by
    simpa using s.2.trans (by omega)⟩

/-- Increase one visible exponent, corresponding to multiplication by one
of the two affine variables. -/
def boundedExponentVariableSuccessor
    {d : ℕ} (s : BoundedExponentPair d) (j : Fin 2) :
    BoundedExponentPair (d + 1) :=
  ⟨fun i ↦
      ⟨(s.1 i).val + if i = j then 1 else 0, by
        have hi := (s.1 i).isLt
        by_cases hij : i = j
        · simp [hij]
          omega
        · simp [hij]
          ⟩,
    by
      have hs := s.2
      simp only [Fin.sum_univ_two] at hs ⊢
      fin_cases j <;> simp <;> omega⟩

/-- The three linear successors of a bounded exponent set. -/
def boundedExponentLinearShadow
    {d : ℕ} (S : Finset (BoundedExponentPair d)) :
    Finset (BoundedExponentPair (d + 1)) :=
  S.image boundedExponentHomogenizingSuccessor ∪
    S.image (fun s ↦ boundedExponentVariableSuccessor s 0) ∪
    S.image (fun s ↦ boundedExponentVariableSuccessor s 1)

/-- The nine encoded monomials of `S₂ ⊕ S₁`.  Exponents with first
coordinate below five belong to `S₂`; those with first coordinate at
least five encode `x⁵ S₁`. -/
def flat22PresentationExponentLabels : Finset (BoundedExponentPair 6) :=
  Finset.univ.filter fun s ↦
    ((s.1 0).val + (s.1 1).val ≤ 2) ∨
      (5 ≤ (s.1 0).val ∧
        ((s.1 0).val - 5) + (s.1 1).val ≤ 1)

theorem flat22PresentationExponentLabels_card :
    flat22PresentationExponentLabels.card = 9 := by
  native_decide

/-- A six-pivot presentation subspace with fourteen linear successors has
exactly twenty-three quadratic successors.  In module language,
this supplies the twenty-three-dimensional initial shadow.  A separate
Gotzmann/persistence argument is required to rule out new leading generators
and turn the finite count into an upper bound for `dim(W S₂)`. -/
theorem flat22Presentation_secondShadow_card_eq_twentyThree_of_first_eq_fourteen :
    ∀ S : Finset (BoundedExponentPair 6),
      S ⊆ flat22PresentationExponentLabels →
      S.card = 6 →
      (boundedExponentLinearShadow S).card = 14 →
      (boundedExponentLinearShadow
        (boundedExponentLinearShadow S)).card = 23 := by
  native_decide

/-- In the dimension-ten branch, thirteen linear successors always give at
least twenty-one quadratic successors. -/
theorem flat22Presentation_secondShadow_card_ge_twentyOne_of_first_eq_thirteen :
    ∀ S : Finset (BoundedExponentPair 6),
      S ⊆ flat22PresentationExponentLabels →
      S.card = 6 →
      (boundedExponentLinearShadow S).card = 13 →
      21 ≤ (boundedExponentLinearShadow
        (boundedExponentLinearShadow S)).card := by
  native_decide

/-- If at least two pivots lie in the shifted `S₁` summand, the
dimension-ten branch gains the twenty-second quadratic successor directly.
The sole remaining one-pivot case is where the nonmonomial presentation
relation contributes an additional S-polynomial direction.  As above, this
is the finite initial-shadow count, not yet the persistence theorem. -/
theorem flat22Presentation_secondShadow_card_ge_twentyTwo_of_first_eq_thirteen_of_two_shifted :
    ∀ S : Finset (BoundedExponentPair 6),
      S ⊆ flat22PresentationExponentLabels →
      S.card = 6 →
      (boundedExponentLinearShadow S).card = 13 →
      2 ≤ (S.filter fun s ↦ 5 ≤ (s.1 0).val).card →
      22 ≤ (boundedExponentLinearShadow
        (boundedExponentLinearShadow S)).card := by
  native_decide

end TernarySextic
