import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadowProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

noncomputable section

namespace TernarySextic

/-! Finite classification of the two equality cases in the cubic shadow
bound. -/

/-- Cubic monomials divisible by the hidden homogenizing coordinate. -/
def cubicExponentHomogenizingTriangle : Finset CubicExponent :=
  Finset.univ.filter fun s ↦ (s.1 0).val + (s.1 1).val ≤ 2

/-- Cubic monomials divisible by the first visible coordinate. -/
def cubicExponentFirstVariableTriangle : Finset CubicExponent :=
  Finset.univ.filter fun s ↦ 1 ≤ (s.1 0).val

/-- Cubic monomials divisible by the second visible coordinate. -/
def cubicExponentSecondVariableTriangle : Finset CubicExponent :=
  Finset.univ.filter fun s ↦ 1 ≤ (s.1 1).val

/-- Every exponent in `S` is divisible by one fixed homogeneous coordinate:
the hidden homogenizing variable, the first visible variable, or the second
visible variable. -/
abbrev CubicExponentSetHasCoordinateFactor
    (S : Finset CubicExponent) : Prop :=
  S ⊆ cubicExponentHomogenizingTriangle ∨
    S ⊆ cubicExponentFirstVariableTriangle ∨
    S ⊆ cubicExponentSecondVariableTriangle

/-- A six-element cubic exponent set with the minimal ten-element shadow
is exactly one of the three coordinate-linear translates of the full
quadratic triangle. -/
theorem cubicExponentSet_hasCoordinateFactor_of_card_six_shadow_card_ten :
    ∀ S : Finset CubicExponent,
      S.card = 6 → (cubicExponentShadow S).card = 10 →
        CubicExponentSetHasCoordinateFactor S := by
  decide

/-- In dimension six, containment upgrades to equality with one of the three
six-element coordinate triangles. -/
theorem cubicExponentSet_eq_coordinateTriangle_of_card_six_shadow_card_ten :
    ∀ S : Finset CubicExponent,
      S.card = 6 → (cubicExponentShadow S).card = 10 →
        S = cubicExponentHomogenizingTriangle ∨
          S = cubicExponentFirstVariableTriangle ∨
          S = cubicExponentSecondVariableTriangle := by
  decide

/-- A five-element cubic exponent set with the minimal nine-element shadow
is contained in one of the same three coordinate-linear triangles. -/
theorem cubicExponentSet_hasCoordinateFactor_of_card_five_shadow_card_nine :
    ∀ S : Finset CubicExponent,
      S.card = 5 → (cubicExponentShadow S).card = 9 →
        CubicExponentSetHasCoordinateFactor S := by
  decide

end TernarySextic
