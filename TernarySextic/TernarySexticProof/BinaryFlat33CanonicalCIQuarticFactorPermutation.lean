import TernarySextic.TernarySexticProof.BinaryFlat33CanonicalCIQuarticFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Moving the binary `(3,3)` quartic pivot

The scalar cofactor row is only known to have *some* nonzero entry.  This
file transports the concrete quartic-defect map along a permutation which
moves that entry to the distinguished last coordinate.  In particular, the
codimension-two estimate no longer assumes `c 4 ≠ 0`.
-/

/-- The pivot-minor four-plane after relabelling the five factor cubics by
`sigma`.  The distinguished pivot in the relabelled coordinates is `4`, so
the actual pivot in the original coordinates is `sigma 4`. -/
def binaryFlat33PivotMinorSpaceOfPermutation
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5)) : Submodule ℝ (Form 2) :=
  binaryFlat33PivotMinorSpace (fun i ↦ a (sigma i)) (fun i ↦ c (sigma i))

/-- Relabelling by a permutation does not change the span of the five
factor cubics. -/
theorem span_range_comp_permutation_eq
    (v : Fin 5 → Form 3) (sigma : Equiv.Perm (Fin 5)) :
    Submodule.span ℝ (Set.range (fun i ↦ v (sigma i))) =
      Submodule.span ℝ (Set.range v) := by
  congr 1
  ext f
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨sigma i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨sigma.symm i, by simp⟩

/-- The quartic defect at any nonzero scalar pivot has dimension at most
two. -/
theorem finrank_quotient_binaryFlat33PivotMinorQuarticsOfPermutation_le_two
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hu : LinearIndependent ℝ u)
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g) :
    Module.finrank ℝ
        (Form 4 ⧸
          submoduleProduct
            (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
            (⊤ : Submodule ℝ (Form 2))) ≤ 2 := by
  apply finrank_quotient_binaryFlat33PivotMinorQuartics_le_two
    (fun i ↦ u (sigma i)) e g
    (fun i ↦ a (sigma i)) (fun i ↦ c (sigma i))
    (hu.comp sigma sigma.injective) hc
  intro i
  exact hdecomp (sigma i)

/-- The fixed `e²` block at a permuted pivot still lands in the product by
the original, unpermuted factor span. -/
theorem binaryFlat33_eSq_permutedPivotMinorQuartics_mem_factorCubicKernelProduct
    (u : Fin 5 → Form 3) (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5))
    (hdecomp : ∀ i : Fin 5,
      u i = formMul e (a i) + c i • g)
    (f : Form 4)
    (hf : f ∈ submoduleProduct
      (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
      (⊤ : Submodule ℝ (Form 2))) :
    formMul (formMul e e) f ∈
      submoduleProduct
        (Submodule.span ℝ (Set.range u))
        (binaryFlat33CompleteIntersectionCubicSpace e g) := by
  have hmem :=
    binaryFlat33_eSq_pivotMinorQuartics_mem_factorCubicKernelProduct
      (fun i ↦ u (sigma i)) e g
      (fun i ↦ a (sigma i)) (fun i ↦ c (sigma i))
      (fun i ↦ hdecomp (sigma i)) f hf
  rw [span_range_comp_permutation_eq u sigma] at hmem
  exact hmem

/-- The permuted pivot-minor quartic block is killed by the same canonical
degree-six quotient map. -/
theorem binaryFlat33PermutedPivotMinorQuarticBlock_le_ker_canonicalRawMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5))
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    submoduleProduct
        (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
        (⊤ : Submodule ℝ (Form 2)) ≤
      LinearMap.ker
        (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e) := by
  intro f hf
  rw [LinearMap.mem_ker]
  let J := submoduleProduct
    (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
    (LinearMap.ker (flatRhoThree hflat))
  have hmem : formMul (formMul e e) f ∈ J := by
    change formMul (formMul e e) f ∈ submoduleProduct
      (Submodule.span ℝ (Set.range (admissiblePointCubics u hu)))
      (LinearMap.ker (flatRhoThree hflat))
    rw [hK]
    exact
      binaryFlat33_eSq_permutedPivotMinorQuartics_mem_factorCubicKernelProduct
        (admissiblePointCubics u hu) e g a c sigma hdecomp f hf
  change J.mkQ ((formMulLeft (b := 4) (formMul e e)) f) = 0
  apply (Submodule.Quotient.mk_eq_zero J).mpr
  simpa only [formMulLeft_apply] using hmem

/-- The concrete canonical quartic-defect map at an arbitrary pivot. -/
def binaryFlat33CanonicalPermutedPivotQuarticDefectMap
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5))
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    (Form 4 ⧸ submoduleProduct
      (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
      (⊤ : Submodule ℝ (Form 2))) →ₗ[ℝ]
      EssentialFlat33SelectedFactorKernelQuotient hu ell hflat :=
  (submoduleProduct
      (binaryFlat33PivotMinorSpaceOfPermutation a c sigma)
      (⊤ : Submodule ℝ (Form 2))).liftQ
    (binaryFlat33CanonicalPivotQuarticRawMap hu ell hflat e)
    (binaryFlat33PermutedPivotMinorQuarticBlock_le_ker_canonicalRawMap
      hu ell hflat e g a c sigma hdecomp hK)

/-- The range of the arbitrary-pivot concrete defect map has dimension at
most two. -/
theorem finrank_range_binaryFlat33CanonicalPermutedPivotQuarticDefectMap_le_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (sigma : Equiv.Perm (Fin 5)) (hc : c (sigma 4) ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    Module.finrank ℝ
        (LinearMap.range
          (binaryFlat33CanonicalPermutedPivotQuarticDefectMap
            hu ell hflat e g a c sigma hdecomp hK)) ≤ 2 := by
  exact (LinearMap.finrank_range_le
      (binaryFlat33CanonicalPermutedPivotQuarticDefectMap
        hu ell hflat e g a c sigma hdecomp hK)).trans
    (finrank_quotient_binaryFlat33PivotMinorQuarticsOfPermutation_le_two
      (admissiblePointCubics u hu) e g a c
      (by
        simpa [admissiblePointCubics, cubicSubmodule] using
          linearIndependent_uCubic hu hli)
      sigma hc hdecomp)

/-- Gcd-freeness supplies a pivot permutation for which the concrete
canonical defect map has range at most two.  This is the choice principle
actually available from the rank-three complete-intersection witnesses. -/
theorem exists_binaryFlat33CanonicalPermutedPivotQuarticDefectMap_range_le_two
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (he : e ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g)
    (hK : LinearMap.ker (flatRhoThree hflat) =
      binaryFlat33CompleteIntersectionCubicSpace e g) :
    ∃ sigma : Equiv.Perm (Fin 5),
      c (sigma 4) ≠ 0 ∧
        Module.finrank ℝ
          (LinearMap.range
            (binaryFlat33CanonicalPermutedPivotQuarticDefectMap
              hu ell hflat e g a c sigma hdecomp hK)) ≤ 2 := by
  have heVal : e.1 ≠ 0 := by
    intro hz
    apply he
    exact Subtype.ext hz
  obtain ⟨k, hk⟩ := exists_scalarCofactor_ne_zero_of_gcdFree
    hu e g a c heVal hdecomp hgcdFree
  let sigma : Equiv.Perm (Fin 5) := Equiv.swap 4 k
  have hsigma : sigma 4 = k := by
    simp [sigma]
  refine ⟨sigma, ?_, ?_⟩
  · rwa [hsigma]
  · exact
      finrank_range_binaryFlat33CanonicalPermutedPivotQuarticDefectMap_le_two
        hu hli ell hflat e g a c sigma (by rwa [hsigma]) hdecomp hK

end TernarySextic
