import TernarySextic.TernarySexticProof.FlatLefschetz44
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! Linear-cofactor coordinates for a five-plane inside the cubic part of
a quadratic complete intersection. -/

/-- The unique choice is not needed here: for each cubic in the range of
the quadratic-pair product map, choose one pair of linear cofactors. -/
def quadraticPairCofactors
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (i : Fin 5) : Fin 2 → Form 1 :=
  Classical.choose (hu i)

@[simp] theorem quadraticPairProductMap_cofactors
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (i : Fin 5) :
    quadraticPairProductMap q (quadraticPairCofactors q u hu i) = u i :=
  Classical.choose_spec (hu i)

/-- Linear independence of the cubics transports back to their cofactor
pairs.  This direction does not need injectivity of the entire product map. -/
theorem quadraticPairCofactors_linearIndependent
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (huLI : LinearIndependent ℝ u) :
    LinearIndependent ℝ (quadraticPairCofactors q u hu) := by
  rw [Fintype.linearIndependent_iff] at huLI ⊢
  intro c hc i
  have hsum : ∑ j : Fin 5, c j • u j = 0 := by
    calc
      (∑ j : Fin 5, c j • u j) =
          quadraticPairProductMap q
            (∑ j : Fin 5, c j • quadraticPairCofactors q u hu j) := by
              rw [map_sum]
              refine Finset.sum_congr rfl ?_
              intro j _hj
              rw [map_smul, quadraticPairProductMap_cofactors]
      _ = 0 := by rw [hc, map_zero]
  exact huLI c hsum i

/-- The five cofactor pairs span a hyperplane in the six-dimensional
space of pairs of ternary linear forms. -/
def quadraticPairCofactorSpan
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q)) :
    Submodule ℝ (Fin 2 → Form 1) :=
  Submodule.span ℝ (Set.range (quadraticPairCofactors q u hu))

theorem finrank_quadraticPairCofactorSpan
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (huLI : LinearIndependent ℝ u) :
    Module.finrank ℝ (quadraticPairCofactorSpan q u hu) = 5 := by
  rw [quadraticPairCofactorSpan, finrank_span_eq_card
    (quadraticPairCofactors_linearIndependent q u hu huLI)]
  simp

theorem finrank_quadraticPairCofactorAmbient :
    Module.finrank ℝ (Fin 2 → Form 1) = 6 := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_form_one]

theorem quadraticPairCofactorSpan_ne_top
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (huLI : LinearIndependent ℝ u) :
    quadraticPairCofactorSpan q u hu ≠ ⊤ := by
  intro htop
  have hfive := finrank_quadraticPairCofactorSpan q u hu huLI
  rw [htop] at hfive
  have hsix : Module.finrank ℝ
      (⊤ : Submodule ℝ (Fin 2 → Form 1)) = 6 := by
    simpa using finrank_quadraticPairCofactorAmbient
  omega

/-- A five-dimensional cofactor span is the kernel of a nonzero real
linear functional on the six-dimensional ambient cofactor space. -/
theorem exists_cofactorHyperplaneFunctional
    (q : Fin 2 → Form 2) (u : Fin 5 → Form 3)
    (hu : ∀ i, u i ∈ LinearMap.range (quadraticPairProductMap q))
    (huLI : LinearIndependent ℝ u) :
    ∃ L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ,
      L ≠ 0 ∧ LinearMap.ker L = quadraticPairCofactorSpan q u hu := by
  let H := quadraticPairCofactorSpan q u hu
  have hHlt : H < ⊤ :=
    (lt_top_iff_ne_top).2
      (quadraticPairCofactorSpan_ne_top q u hu huLI)
  obtain ⟨L, hLne, hLmap⟩ :=
    H.exists_dual_map_eq_bot_of_lt_top hHlt inferInstance
  have hHle : H ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hxmap : L x ∈ H.map L := ⟨x, hx, rfl⟩
    rw [hLmap] at hxmap
    simpa using hxmap
  have hkerDim : Module.finrank ℝ (LinearMap.ker L) = 5 := by
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hLne
    rw [finrank_quadraticPairCofactorAmbient] at hdim
    omega
  refine ⟨L, hLne, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq hHle
  rw [finrank_quadraticPairCofactorSpan q u hu huLI, hkerDim]

/-- Include a linear form in the first cofactor row. -/
def cofactorLeftInjection : Form 1 →ₗ[ℝ] (Fin 2 → Form 1) where
  toFun a := ![a, 0]
  map_add' := by
    intro a b
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro r a
    funext i
    fin_cases i <;> simp

/-- Include a linear form in the second cofactor row. -/
def cofactorRightInjection : Form 1 →ₗ[ℝ] (Fin 2 → Form 1) where
  toFun b := ![0, b]
  map_add' := by
    intro a b
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro r a
    funext i
    fin_cases i <;> simp

/-- First-row part of a cofactor hyperplane functional. -/
def cofactorLeftFunctional
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ) : Form 1 →ₗ[ℝ] ℝ :=
  L.comp cofactorLeftInjection

/-- Second-row part of a cofactor hyperplane functional. -/
def cofactorRightFunctional
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ) : Form 1 →ₗ[ℝ] ℝ :=
  L.comp cofactorRightInjection

/-- Hyperplane normal form `L(a,b)=alpha(a)+beta(b)`. -/
theorem cofactorFunctional_eq_left_add_right
    (L : (Fin 2 → Form 1) →ₗ[ℝ] ℝ)
    (v : Fin 2 → Form 1) :
    L v = cofactorLeftFunctional L (v 0) +
      cofactorRightFunctional L (v 1) := by
  have hv : v = cofactorLeftInjection (v 0) +
      cofactorRightInjection (v 1) := by
    funext i
    fin_cases i <;> simp [cofactorLeftInjection, cofactorRightInjection]
  calc
    L v = L (cofactorLeftInjection (v 0) +
        cofactorRightInjection (v 1)) := congrArg L hv
    _ = L (cofactorLeftInjection (v 0)) +
        L (cofactorRightInjection (v 1)) := map_add L _ _
    _ = cofactorLeftFunctional L (v 0) +
        cofactorRightFunctional L (v 1) := rfl

end TernarySextic
