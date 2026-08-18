import Mathlib.Algebra.Divisibility.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! A small, ring-generic three-coordinate Koszul interface.  Keeping this
separate from the polynomial realization lets the homogeneous complete-
intersection and Hilbert--Burch developments share the same exactness
assembly. -/

/-- The three-coordinate dot product. -/
def koszulDot3 {R : Type*} [CommRing R]
    (x a : Fin 3 → R) : R :=
  x 0 * a 0 + x 1 * a 1 + x 2 * a 2

/-- The three-coordinate cross product. -/
def koszulCross3 {R : Type*} [CommRing R]
    (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

@[simp] theorem koszulDot3_cross3
    {R : Type*} [CommRing R] (x a : Fin 3 → R) :
    koszulDot3 x (koszulCross3 x a) = 0 := by
  simp [koszulDot3, koszulCross3]
  ring

@[simp] theorem koszulCross3_self
    {R : Type*} [CommRing R] (x : Fin 3 → R) :
    koszulCross3 x x = 0 := by
  funext i
  fin_cases i <;> simp [koszulCross3] <;> ring

/-- Exactness of the length-three coordinate Koszul complex at its two
middle terms.  The first field says every dot relation is a cross product;
the second says every vector with zero cross product is a scalar multiple
of the coordinate vector. -/
structure ThreeCoordinateKoszulExact
    {R : Type*} [CommRing R] (x : Fin 3 → R) : Prop where
  dot_eq_zero : ∀ a : Fin 3 → R, koszulDot3 x a = 0 →
    ∃ b : Fin 3 → R, a = koszulCross3 x b
  cross_eq_zero : ∀ a : Fin 3 → R, koszulCross3 x a = 0 →
    ∃ r : R, a = fun i ↦ r * x i

/-- A syzygy between a relatively-prime pair is the elementary Koszul
syzygy. -/
theorem relPrime_pair_syzygy
    {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {q₀ q₁ a b : R}
    (hq₁ : q₁ ≠ 0) (hrel : IsRelPrime q₀ q₁)
    (h : q₀ * a + q₁ * b = 0) :
    ∃ c : R, a = q₁ * c ∧ b = -(q₀ * c) := by
  have hdiv : q₁ ∣ q₀ * a := by
    refine ⟨-b, ?_⟩
    linear_combination h
  obtain ⟨c, hc⟩ := hrel.symm.dvd_of_dvd_mul_left hdiv
  refine ⟨c, hc, ?_⟩
  have hzero : q₁ * (q₀ * c + b) = 0 := by
    calc
      q₁ * (q₀ * c + b) = q₀ * (q₁ * c) + q₁ * b := by ring
      _ = 0 := by simpa [hc] using h
  have := (mul_eq_zero.mp hzero).resolve_left hq₁
  linear_combination this

/-- Saturation assembly for a relatively-prime pair.  If multiplication by
each of three Koszul-exact coordinates puts `f` in `(q₀,q₁)`, then `f`
itself is already in that pair ideal. -/
theorem exists_pair_coefficients_of_coordinate_products
    {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {x : Fin 3 → R} {q₀ q₁ f : R}
    (hx₀ : x 0 ≠ 0) (hq₁ : q₁ ≠ 0)
    (hrel : IsRelPrime q₀ q₁)
    (hK : ThreeCoordinateKoszulExact x)
    (hprod : ∀ i : Fin 3, ∃ a b : R,
      x i * f = q₀ * a + q₁ * b) :
    ∃ a b : R, f = q₀ * a + q₁ * b := by
  choose a b hab using hprod
  have hcrossRelation : ∀ i : Fin 3,
      q₀ * koszulCross3 x a i + q₁ * koszulCross3 x b i = 0 := by
    intro i
    fin_cases i
    · simp [koszulCross3]
      linear_combination x 2 * hab 1 - x 1 * hab 2
    · simp [koszulCross3]
      linear_combination x 0 * hab 2 - x 2 * hab 0
    · simp [koszulCross3]
      linear_combination x 1 * hab 0 - x 0 * hab 1
  have hcomponent : ∀ i : Fin 3, ∃ c : R,
      koszulCross3 x a i = q₁ * c ∧
        koszulCross3 x b i = -(q₀ * c) := by
    intro i
    exact relPrime_pair_syzygy hq₁ hrel (hcrossRelation i)
  choose c hca hcb using hcomponent
  have hcDot : koszulDot3 x c = 0 := by
    have hmul : q₁ * koszulDot3 x c = 0 := by
      calc
        q₁ * koszulDot3 x c =
            koszulDot3 x (koszulCross3 x a) := by
          simp [koszulDot3, hca]
          ring
        _ = 0 := koszulDot3_cross3 x a
    exact (mul_eq_zero.mp hmul).resolve_left hq₁
  obtain ⟨d, hcd⟩ := hK.dot_eq_zero c hcDot
  let a' : Fin 3 → R := fun i ↦ a i - q₁ * d i
  have ha'Cross : koszulCross3 x a' = 0 := by
    funext i
    have hai := hca i
    have hcdi := congrFun hcd i
    fin_cases i <;>
      simp [a', koszulCross3] at hai hcdi ⊢ <;>
      linear_combination hai + q₁ * hcdi
  obtain ⟨r, har⟩ := hK.cross_eq_zero a' ha'Cross
  have haForm : ∀ i : Fin 3, a i = q₁ * d i + r * x i := by
    intro i
    have hi := congrFun har i
    dsimp [a'] at hi
    linear_combination hi
  let b' : Fin 3 → R := fun i ↦ b i + q₀ * d i
  have hb'Cross : koszulCross3 x b' = 0 := by
    funext i
    have hbi := hcb i
    have hcdi := congrFun hcd i
    fin_cases i <;>
      simp [b', koszulCross3] at hbi hcdi ⊢ <;>
      linear_combination hbi - q₀ * hcdi
  obtain ⟨s, hbs⟩ := hK.cross_eq_zero b' hb'Cross
  have hbForm : ∀ i : Fin 3, b i = -(q₀ * d i) + s * x i := by
    intro i
    have hi := congrFun hbs i
    dsimp [b'] at hi
    linear_combination hi
  refine ⟨r, s, ?_⟩
  apply mul_left_cancel₀ hx₀
  calc
    x 0 * f = q₀ * a 0 + q₁ * b 0 := hab 0
    _ = x 0 * (q₀ * r + q₁ * s) := by
      rw [haForm, hbForm]
      ring

end TernarySextic
