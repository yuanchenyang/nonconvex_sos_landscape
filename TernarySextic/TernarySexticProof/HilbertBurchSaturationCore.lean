import TernarySextic.TernarySexticProof.KoszulSaturationCore

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Exactness interface for a `3 x 2` Hilbert--Burch matrix.  The coordinate
Koszul operations are supplied by `KoszulSaturationCore`. -/

def hilbertBurchColumnCombination
    {R : Type*} [CommRing R]
    (s : Fin 2 → Fin 3 → R) (b : Fin 2 → R) : Fin 3 → R :=
  fun i ↦ s 0 i * b 0 + s 1 i * b 1

def HilbertBurchSyzygyExact
    {R : Type*} [CommRing R]
    (q : Fin 3 → R) (s : Fin 2 → Fin 3 → R) : Prop :=
  ∀ a : Fin 3 → R, koszulDot3 q a = 0 →
    ∃ b : Fin 2 → R, hilbertBurchColumnCombination s b = a

def HilbertBurchColumnsAreSyzygies
    {R : Type*} [CommRing R]
    (q : Fin 3 → R) (s : Fin 2 → Fin 3 → R) : Prop :=
  ∀ j : Fin 2, koszulDot3 q (s j) = 0

theorem cross_columns_are_syzygies
    {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    HilbertBurchColumnsAreSyzygies (koszulCross3 u v) ![u, v] := by
  intro j
  fin_cases j <;> simp [koszulDot3, koszulCross3] <;> ring

/-! The diagram chase behind saturation of a codimension-two
Hilbert--Burch ideal.  It is stated ring-generically so the homogeneous
polynomial realization only has to supply coordinate Koszul exactness. -/

theorem exists_hilbertBurch_coefficients_of_coordinate_products
    {R : Type*} [CommRing R] [IsDomain R]
    {x q : Fin 3 → R} {s : Fin 2 → Fin 3 → R} {f : R}
    (hx₀ : x 0 ≠ 0)
    (hK : ThreeCoordinateKoszulExact x)
    (hcolumns : HilbertBurchColumnsAreSyzygies q s)
    (hsyzygy : HilbertBurchSyzygyExact q s)
    (hcolumnInjective :
      Function.Injective (hilbertBurchColumnCombination s))
    (hprod : ∀ i : Fin 3, ∃ a : Fin 3 → R,
      x i * f = koszulDot3 q a) :
    ∃ a : Fin 3 → R, f = koszulDot3 q a := by
  choose a ha using hprod
  let aColumn : Fin 3 → Fin 3 → R :=
    fun k i ↦ a i k
  let crossRows : Fin 3 → Fin 3 → R :=
    fun j k ↦ koszulCross3 x (aColumn k) j
  have hcrossRows : ∀ j : Fin 3,
      koszulDot3 q (crossRows j) = 0 := by
    intro j
    fin_cases j
    · have h₁ := ha 1
      have h₂ := ha 2
      simp [koszulDot3, crossRows, aColumn, koszulCross3] at h₁ h₂ ⊢
      linear_combination -(x 1) * h₂ + (x 2) * h₁
    · have h₀ := ha 0
      have h₂ := ha 2
      simp [koszulDot3, crossRows, aColumn, koszulCross3] at h₀ h₂ ⊢
      linear_combination -(x 2) * h₀ + (x 0) * h₂
    · have h₀ := ha 0
      have h₁ := ha 1
      simp [koszulDot3, crossRows, aColumn, koszulCross3] at h₀ h₁ ⊢
      linear_combination -(x 0) * h₁ + (x 1) * h₀
  choose c hc using fun j ↦ hsyzygy (crossRows j) (hcrossRows j)
  let dotCoefficients : Fin 2 → R :=
    fun l ↦ koszulDot3 x (fun j ↦ c j l)
  have hcombinationDotZero :
      hilbertBurchColumnCombination s dotCoefficients = 0 := by
    funext k
    have h₀ := congrFun (hc 0) k
    have h₁ := congrFun (hc 1) k
    have h₂ := congrFun (hc 2) k
    simp [hilbertBurchColumnCombination, crossRows, aColumn,
      dotCoefficients, koszulDot3, koszulCross3] at h₀ h₁ h₂ ⊢
    linear_combination x 0 * h₀ + x 1 * h₁ + x 2 * h₂
  have hdotCoefficients : dotCoefficients = 0 := by
    apply hcolumnInjective
    rw [hcombinationDotZero]
    funext k
    change (0 : R) = s 0 k * 0 + s 1 k * 0
    ring
  have hcDot : ∀ l : Fin 2,
      koszulDot3 x (fun j ↦ c j l) = 0 := by
    intro l
    exact congrFun hdotCoefficients l
  choose e he using fun l ↦ hK.dot_eq_zero (fun j ↦ c j l) (hcDot l)
  let correction : Fin 3 → Fin 3 → R :=
    fun k i ↦ s 0 k * e 0 i + s 1 k * e 1 i
  have hcorrectedCross : ∀ k : Fin 3,
      koszulCross3 x (fun i ↦ aColumn k i - correction k i) = 0 := by
    intro k
    funext j
    fin_cases j
    · have hj := congrFun (hc 0) k
      have he₀ := congrFun (he 0) 0
      have he₁ := congrFun (he 1) 0
      simp [hilbertBurchColumnCombination, crossRows, aColumn,
        correction, koszulCross3] at hj he₀ he₁ ⊢
      linear_combination -hj + s 0 k * he₀ + s 1 k * he₁
    · have hj := congrFun (hc 1) k
      have he₀ := congrFun (he 0) 1
      have he₁ := congrFun (he 1) 1
      simp [hilbertBurchColumnCombination, crossRows, aColumn,
        correction, koszulCross3] at hj he₀ he₁ ⊢
      linear_combination -hj + s 0 k * he₀ + s 1 k * he₁
    · have hj := congrFun (hc 2) k
      have he₀ := congrFun (he 0) 2
      have he₁ := congrFun (he 1) 2
      simp [hilbertBurchColumnCombination, crossRows, aColumn,
        correction, koszulCross3] at hj he₀ he₁ ⊢
      linear_combination -hj + s 0 k * he₀ + s 1 k * he₁
  choose r hr using fun k ↦
    hK.cross_eq_zero (fun i ↦ aColumn k i - correction k i)
      (hcorrectedCross k)
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ hx₀
  rw [ha 0]
  have hcol₀ := hcolumns 0
  have hcol₁ := hcolumns 1
  have hrow : ∀ k : Fin 3,
      a 0 k = correction k 0 + r k * x 0 := by
    intro k
    have hk := congrFun (hr k) 0
    dsimp only [aColumn] at hk
    linear_combination hk
  simp only [koszulDot3] at hcol₀ hcol₁ ⊢
  simp only [hrow, correction]
  linear_combination
    e 0 0 * hcol₀ + e 1 0 * hcol₁

end TernarySextic
