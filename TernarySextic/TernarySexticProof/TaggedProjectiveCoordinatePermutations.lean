import TernarySextic.TernarySexticProof.ProjectiveLinearCoordinateChange
import TernarySextic.TernarySexticProof.FlatLefschetz44InterpolationNonrealField

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySextic

/-! # Permuting the three tagged projective coordinates

The third tagged linear coordinate is the hidden homogenizing coordinate.
Thus a permutation of `Fin 3` gives an honest projective linear coordinate
change, even when it exchanges a visible variable with homogenization.  This
file packages that change and the invariants needed by the quadratic `(4,8)`
classification: products, their dimensions, and containment of a complete
linear-factor block.

This deliberately does not claim that a reduced lexicographic pivot set is
carried to the naively permuted pivot set.  Reduced leading terms depend on
the chosen order and must be controlled separately.
-/

/-- The standard tagged basis with its coordinates relabelled by `σ`.
Its `i`th vector is the old `σ i`th vector. -/
def taggedPermutedLinearBasis (σ : Equiv.Perm (Fin 3)) :
    Module.Basis (Fin 3) ℝ (Form 1) :=
  taggedStandardLinearBasis.reindex σ.symm

@[simp] theorem taggedPermutedLinearBasis_apply
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    taggedPermutedLinearBasis σ i = taggedStandardLinearFamily (σ i) := by
  simp [taggedPermutedLinearBasis]

/-- The degree-`d` linear equivalence which sends tagged coordinate `i` to
tagged coordinate `σ i`. -/
def taggedCoordinatePermutationFormEquiv
    (σ : Equiv.Perm (Fin 3)) (d : ℕ) : Form d ≃ₗ[ℝ] Form d :=
  projectiveLinearBasisChangeFormEquiv
    (taggedPermutedLinearBasis σ) taggedStandardLinearBasis d

/-- The underlying linear map of a tagged coordinate permutation. -/
abbrev taggedCoordinatePermutationForm
    (σ : Equiv.Perm (Fin 3)) (d : ℕ) : Form d →ₗ[ℝ] Form d :=
  (taggedCoordinatePermutationFormEquiv σ d : Form d →ₗ[ℝ] Form d)

@[simp] theorem taggedCoordinatePermutationForm_apply_coordinate
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    taggedCoordinatePermutationForm σ 1 (taggedStandardLinearFamily i) =
      taggedStandardLinearFamily (σ i) := by
  apply homogenizeForm_injective 1
  simp [taggedCoordinatePermutationForm,
    taggedCoordinatePermutationFormEquiv,
    projectiveLinearBasisChangeFormEquiv,
    standardSymmetricCoordinates_ι]

/-- Tagged coordinate permutations commute with multiplication, including
the degree tags. -/
theorem taggedCoordinatePermutationForm_formMul
    (σ : Equiv.Perm (Fin 3)) {a b : ℕ} (f : Form a) (g : Form b) :
    taggedCoordinatePermutationForm σ (a + b) (formMul f g) =
      formMul (taggedCoordinatePermutationForm σ a f)
        (taggedCoordinatePermutationForm σ b g) := by
  exact projectiveLinearBasisChangeForm_formMul
    (taggedPermutedLinearBasis σ) taggedStandardLinearBasis f g

/-- Coordinate permutation carries a product submodule exactly to the
product of the carried submodules. -/
theorem map_submoduleProduct_taggedCoordinatePermutation
    (σ : Equiv.Perm (Fin 3)) {a b : ℕ}
    (H : Submodule ℝ (Form a)) (K : Submodule ℝ (Form b)) :
    (submoduleProduct H K).map
        (taggedCoordinatePermutationForm σ (a + b)) =
      submoduleProduct
        (H.map (taggedCoordinatePermutationForm σ a))
        (K.map (taggedCoordinatePermutationForm σ b)) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction
      (p := fun (x : Form (a + b)) _hx ↦
        taggedCoordinatePermutationForm σ (a + b) x ∈
          submoduleProduct
            (H.map (taggedCoordinatePermutationForm σ a))
            (K.map (taggedCoordinatePermutationForm σ b)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z, rfl⟩
      rw [taggedCoordinatePermutationForm_formMul]
      apply formMul_mem_submoduleProduct
      · exact ⟨(z.1 : Form a), z.1.2, rfl⟩
      · exact ⟨(z.2 : Form b), z.2.2, rfl⟩
    · simp
    · intro x y _hx _hy hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _hx hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨f, hf, hfeq⟩ := z.1.2
    obtain ⟨g, hg, hgeq⟩ := z.2.2
    refine ⟨formMul f g, formMul_mem_submoduleProduct hf hg, ?_⟩
    calc
      taggedCoordinatePermutationForm σ (a + b) (formMul f g) =
          formMul (taggedCoordinatePermutationForm σ a f)
            (taggedCoordinatePermutationForm σ b g) :=
        taggedCoordinatePermutationForm_formMul σ f g
      _ = formMul (z.1 : Form a) (z.2 : Form b) := by
        rw [hfeq, hgeq]

/-- Every submodule retains its dimension under a tagged coordinate
permutation. -/
theorem finrank_map_taggedCoordinatePermutation_eq
    (σ : Equiv.Perm (Fin 3)) {d : ℕ} (V : Submodule ℝ (Form d)) :
    Module.finrank ℝ (V.map (taggedCoordinatePermutationForm σ d)) =
      Module.finrank ℝ V := by
  exact LinearEquiv.finrank_map_eq
    (taggedCoordinatePermutationFormEquiv σ d) V

/-- In particular, the dimension of a product submodule is invariant under
simultaneously permuting both factors. -/
theorem finrank_submoduleProduct_taggedCoordinatePermutation_eq
    (σ : Equiv.Perm (Fin 3)) {a b : ℕ}
    (H : Submodule ℝ (Form a)) (K : Submodule ℝ (Form b)) :
    Module.finrank ℝ
        (submoduleProduct
          (H.map (taggedCoordinatePermutationForm σ a))
          (K.map (taggedCoordinatePermutationForm σ b))) =
      Module.finrank ℝ (submoduleProduct H K) := by
  rw [← map_submoduleProduct_taggedCoordinatePermutation]
  exact finrank_map_taggedCoordinatePermutation_eq σ (submoduleProduct H K)

/-- A coordinate permutation carries all quadrics divisible by `n` to all
quadrics divisible by the carried linear form. -/
theorem map_linearFactorQuadrics_taggedCoordinatePermutation
    (σ : Equiv.Perm (Fin 3)) (n : Form 1) :
    (linearFactorQuadrics n).map
        (taggedCoordinatePermutationForm σ 2) =
      linearFactorQuadrics (taggedCoordinatePermutationForm σ 1 n) := by
  rw [linearFactorQuadrics_eq_product,
    linearFactorQuadrics_eq_product]
  calc
    (submoduleProduct (ℝ ∙ n) (⊤ : Submodule ℝ (Form 1))).map
          (taggedCoordinatePermutationForm σ 2) =
        submoduleProduct
          ((ℝ ∙ n).map (taggedCoordinatePermutationForm σ 1))
          ((⊤ : Submodule ℝ (Form 1)).map
            (taggedCoordinatePermutationForm σ 1)) := by
      simpa using map_submoduleProduct_taggedCoordinatePermutation σ
        (ℝ ∙ n) (⊤ : Submodule ℝ (Form 1))
    _ = submoduleProduct
          (ℝ ∙ taggedCoordinatePermutationForm σ 1 n)
          (⊤ : Submodule ℝ (Form 1)) := by
      congr 1
      · rw [Submodule.map_span]
        simp
      · rw [Submodule.map_top]
        exact LinearMap.range_eq_top.mpr
          (taggedCoordinatePermutationFormEquiv σ 1).surjective

/-- Containment of a complete linear-factor block is preserved and
reflected by a tagged coordinate permutation. -/
theorem linearFactorQuadrics_le_map_taggedCoordinatePermutation_iff
    (σ : Equiv.Perm (Fin 3)) (n : Form 1)
    (V : Submodule ℝ (Form 2)) :
    linearFactorQuadrics (taggedCoordinatePermutationForm σ 1 n) ≤
        V.map (taggedCoordinatePermutationForm σ 2) ↔
      linearFactorQuadrics n ≤ V := by
  rw [← map_linearFactorQuadrics_taggedCoordinatePermutation]
  exact Submodule.map_le_map_iff_of_injective
    (taggedCoordinatePermutationFormEquiv σ 2).injective _ _

/-- The existence of a nonzero complete linear-factor block is invariant
under every tagged projective coordinate permutation. -/
theorem exists_linearFactorQuadrics_le_map_taggedCoordinatePermutation_iff
    (σ : Equiv.Perm (Fin 3)) (V : Submodule ℝ (Form 2)) :
    (∃ n : Form 1, n ≠ 0 ∧
        linearFactorQuadrics n ≤
          V.map (taggedCoordinatePermutationForm σ 2)) ↔
      ∃ n : Form 1, n ≠ 0 ∧ linearFactorQuadrics n ≤ V := by
  constructor
  · rintro ⟨n, hn, hblock⟩
    obtain ⟨m, rfl⟩ :=
      (taggedCoordinatePermutationFormEquiv σ 1).surjective n
    refine ⟨m, ?_, ?_⟩
    · intro hm
      apply hn
      simp [hm]
    · exact
        (linearFactorQuadrics_le_map_taggedCoordinatePermutation_iff
          σ m V).mp hblock
  · rintro ⟨n, hn, hblock⟩
    refine ⟨taggedCoordinatePermutationForm σ 1 n, ?_, ?_⟩
    · exact (taggedCoordinatePermutationFormEquiv σ 1).map_ne_zero_iff.mpr hn
    · exact
        (linearFactorQuadrics_le_map_taggedCoordinatePermutation_iff
          σ n V).mpr hblock

/-! The six concrete elements of `Equiv.Perm (Fin 3)`.  The generic results
above apply to all of them; the names below make case-specific transport
statements readable. -/

def taggedCoordinatePermutationId : Equiv.Perm (Fin 3) := Equiv.refl _

def taggedCoordinatePermutationSwap01 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

def taggedCoordinatePermutationSwap02 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 2

def taggedCoordinatePermutationSwap12 : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

def taggedCoordinatePermutationCycle012 : Equiv.Perm (Fin 3) :=
  taggedCoordinatePermutationSwap01.trans taggedCoordinatePermutationSwap12

def taggedCoordinatePermutationCycle021 : Equiv.Perm (Fin 3) :=
  taggedCoordinatePermutationSwap12.trans taggedCoordinatePermutationSwap01

/-- The names above exhaust all six permutations of the three tagged
projective coordinates. -/
theorem taggedCoordinatePermutation_eq_one_of_six :
    ∀ σ : Equiv.Perm (Fin 3),
      σ = taggedCoordinatePermutationId ∨
      σ = taggedCoordinatePermutationSwap01 ∨
      σ = taggedCoordinatePermutationSwap02 ∨
      σ = taggedCoordinatePermutationSwap12 ∨
      σ = taggedCoordinatePermutationCycle012 ∨
      σ = taggedCoordinatePermutationCycle021 := by
  native_decide

end TernarySextic
