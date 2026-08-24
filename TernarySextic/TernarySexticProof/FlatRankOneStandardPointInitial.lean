import TernarySextic.TernarySexticProof.SmallApolarGrowthCubicShadow

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

noncomputable section

namespace TernarySextic

/-! # The finite local staircase at the standard point

The visible exponent pair of a tagged cubic records its order at the
standard point `[0 : 0 : 1]`.  Minimal monomial generators form an
antichain for componentwise divisibility.  Among the nine nonconstant
visible cubic exponent pairs, such an antichain has cardinality at most
four. -/

/-- Componentwise divisibility of the visible monomials represented by two
bounded cubic exponent pairs. -/
def CubicExponent.LocalDivides (a b : CubicExponent) : Prop :=
  ∀ i : Fin 2, (a.1 i).val ≤ (b.1 i).val

instance (a b : CubicExponent) : Decidable (a.LocalDivides b) := by
  unfold CubicExponent.LocalDivides
  infer_instance

/-- The zero visible exponent is the hidden-coordinate cube `z³`. -/
def cubicExponentZero : CubicExponent :=
  ⟨fun _ ↦ 0, by simp⟩

/-- A divisibility antichain of nonconstant monomials of visible degree at
most three has at most four members.  The extremal antichain consists of
the four monomials of visible degree three. -/
theorem cubicExponent_localAntichain_card_le_four :
    ∀ S : Finset CubicExponent,
      cubicExponentZero ∉ S →
      (∀ a ∈ S, ∀ b ∈ S,
        CubicExponent.LocalDivides a b → a = b) →
      S.card ≤ 4 := by
  decide

/-- Consequently, any five distinct nonconstant cubic exponents contain a
strict local-divisibility pair.  This is the finite staircase contradiction
needed once a local reduced basis has been constructed. -/
theorem exists_strictLocalDivides_of_card_five
    (S : Finset CubicExponent)
    (hzero : cubicExponentZero ∉ S) (hcard : S.card = 5) :
    ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ CubicExponent.LocalDivides a b := by
  by_contra hnone
  have hantichain : ∀ a ∈ S, ∀ b ∈ S,
      CubicExponent.LocalDivides a b → a = b := by
    intro a ha b hb hab
    by_contra hne
    exact hnone ⟨a, ha, b, hb, hne, hab⟩
  have hle := cubicExponent_localAntichain_card_le_four
    S hzero hantichain
  omega

end TernarySextic
