import TernarySextic.TernarySexticProof.EssentialFlat33RankOneRealResidueCoordinates
import TernarySextic.TernarySexticProof.EssentialFlat33SquareZeroLocalCoordinates
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedResidueRank
import TernarySextic.TernarySexticProof.FiveVectorCodimensionOneNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # From rank-one columns to the cubic head-tail normal form

This is the polynomial expansion behind the exceptional fat-point chart.
Once every factor column has a common scalar head and a tail in a binary
linear plane, the five factor cubics have the form

`g_i = alpha_i (x Q) + f_i`, with `Q` binary quadratic and every `f_i`
binary cubic.  Nonvanishing of the common direction and independence of the
three quadratic generators ensure `Q` is nonzero.
-/

/-- Column head-tail coordinates induce the corresponding factor-cubic
head-tail normal form. -/
theorem exists_factorCubic_head_tail_of_rankOne_column_decomposition
    (g : Fin 5 → Form 3)
    (quadrics : Fin 3 → Form 2)
    (a : Fin 5 → Fin 3 → Form 1)
    (W : Submodule ℝ (Form 1))
    (x : Form 1) (alpha : Fin 5 → ℝ) (q : Fin 3 → ℝ)
    (w : Fin 5 → Fin 3 → Form 1)
    (hq : q ≠ 0)
    (hquadricsLI : LinearIndependent ℝ quadrics)
    (hquadricsW : ∀ j, quadrics j ∈ binaryQuadrics W)
    (hwW : ∀ i j, w i j ∈ W)
    (ha : ∀ i, g i = ∑ j : Fin 3, formMul (quadrics j) (a i j))
    (hcolumn : ∀ i j, a i j = (alpha i * q j) • x + w i j) :
    ∃ (Q : Form 2) (f : Fin 5 → Form 3),
      Q ≠ 0 ∧ Q ∈ binaryQuadrics W ∧
      (∀ i, f i ∈ binaryCubics W) ∧
      (∀ i, g i = alpha i • formMul x Q + f i) := by
  let Q : Form 2 := ∑ j : Fin 3, q j • quadrics j
  let f : Fin 5 → Form 3 := fun i ↦
    ∑ j : Fin 3, formMul (quadrics j) (w i j)
  have hQne : Q ≠ 0 := by
    intro hQzero
    have hcoeff := Fintype.linearIndependent_iff.mp hquadricsLI q
      (by simpa only [Q] using hQzero)
    apply hq
    funext j
    exact hcoeff j
  have hQW : Q ∈ binaryQuadrics W := by
    exact Submodule.sum_mem _ fun j _hj ↦
      (binaryQuadrics W).smul_mem (q j) (hquadricsW j)
  have hfW (i : Fin 5) : f i ∈ binaryCubics W := by
    apply Submodule.sum_mem
    intro j _hj
    have hcomm : formMul (quadrics j) (w i j) =
        formMul (w i j) (quadrics j) := by
      apply Subtype.ext
      exact formMul_comm _ _
    rw [hcomm]
    exact formMul_mem_binaryCubics (hwW i j) (hquadricsW j)
  refine ⟨Q, f, hQne, hQW, hfW, ?_⟩
  intro i
  rw [ha i]
  apply Subtype.ext
  simp only [hcolumn, formMul_val, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_sum, Q, f,
    MvPolynomial.smul_eq_C_mul]
  rw [Finset.mul_sum]
  simp only [Fin.sum_univ_three, map_mul]
  ring

/-- In the real square-zero essential `(3,3)` chart, augmented residue rank
one gives the full five-factor head-tail decomposition.  It also records
that every real coefficient vector orthogonal to the head coordinates is an
augmented residue relation with zero Hilbert--Burch coordinates. -/
theorem exists_essentialFlat33_squareZero_rankOne_factorCubic_head_tail
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hsquare : ∀ r ∈ m.asIdeal, ∀ t ∈ m.asIdeal, r * t = 0)
    (x : Form 1) (hx : flatRhoOne hflat x = 1)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (LinearMap.range
            (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    ∃ (alpha : Fin 5 → ℝ) (Q : Form 2) (f : Fin 5 → Form 3),
      Q ≠ 0 ∧
      Q ∈ binaryQuadrics
        (essentialFlat33MaximalLinearSubspace hflat m) ∧
      (∀ i, f i ∈ binaryCubics
        (essentialFlat33MaximalLinearSubspace hflat m)) ∧
      (∀ i, admissiblePointCubics u hu i =
        alpha i • formMul x Q + f i) ∧
      (∀ c : Fin 5 → ℝ,
        (∑ i : Fin 5, c i * alpha i) = 0 →
          sevenColumnThreeRowRelationMap
              (essentialFlat33MaximalResidueAugmentedColumns a s m)
              (realFactorCoefficientEmbedding c) = 0) := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  have hrank' : Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (sevenColumnThreeRowRelationMap
          (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 1 := by
    simpa [essentialFlat33MaximalResidueAugmentedRelationMap] using hrank
  obtain ⟨alpha, q, w, hq, hcolumn, hwW, hrelation⟩ :=
    exists_rankOne_essentialFlat33_factorColumn_head_tail_decomposition
      a s m hreal x hx hrank'
  let W := essentialFlat33MaximalLinearSubspace hflat m
  let quadrics := degreeTwoApolarQuadrics33
    (residualFunctional B p u) h2
  have hquadricsW : ∀ j, quadrics j ∈ binaryQuadrics W := by
    intro j
    rw [binaryQuadrics_essentialFlat33MaximalLinearSubspace_eq_ker
      hflat h1 h2 m hreal hsquare]
    apply LinearMap.mem_ker.mpr
    exact (flatRhoTwo_eq_zero_iff hflat (quadrics j)).2
      (degreeTwoApolarQuadrics33_mem
        (residualFunctional B p u) h2 j)
  obtain ⟨Q, f, hQ, hQW, hfW, hnormal⟩ :=
    exists_factorCubic_head_tail_of_rankOne_column_decomposition
      (admissiblePointCubics u hu) quadrics a W x alpha q w hq
      (degreeTwoApolarQuadrics33_linearIndependent
        (residualFunctional B p u) h2)
      hquadricsW hwW ha hcolumn
  exact ⟨alpha, Q, f, hQ, hQW, hfW, hnormal, hrelation⟩

/-- The square-zero rank-one chart supplies all polynomial coefficient data
used by the basis-invariant fat-point syzygy: a nonzero transverse binary
linear form, a coefficient vector selecting `Q ell`, and a coefficient
vector selecting the head `x Q`.  The first vector is simultaneously an
augmented residue relation. -/
theorem exists_essentialFlat33_squareZero_rankOne_fatPointCoefficientData
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hsquare : ∀ r ∈ m.asIdeal, ∀ t ∈ m.asIdeal, r * t = 0)
    (x : Form 1) (hx : flatRhoOne hflat x = 1)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (LinearMap.range
            (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    ∃ (alpha : Fin 5 → ℝ) (Q : Form 2) (f : Fin 5 → Form 3)
        (ell : Form 1) (c d : Fin 5 → ℝ),
      Q ≠ 0 ∧ ell ≠ 0 ∧
      ell ∈ essentialFlat33MaximalLinearSubspace hflat m ∧
      (∀ i, admissiblePointCubics u hu i =
        alpha i • formMul x Q + f i) ∧
      (∑ i : Fin 5, c i * alpha i) = 0 ∧
      (∑ i : Fin 5, c i • f i) = formMul Q ell ∧
      (∑ i : Fin 5, d i * alpha i) = 1 ∧
      (∑ i : Fin 5, d i • f i) = 0 ∧
      c ≠ 0 ∧
      sevenColumnThreeRowRelationMap
          (essentialFlat33MaximalResidueAugmentedColumns a s m)
          (realFactorCoefficientEmbedding c) = 0 := by
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  let W := essentialFlat33MaximalLinearSubspace hflat m
  obtain ⟨alpha, Q, f, hQ, _hQW, hfW, hnormal, hrelation⟩ :=
    exists_essentialFlat33_squareZero_rankOne_factorCubic_head_tail
      hu L hflat h1 h2 a s ha m hreal hsquare x hx hrank
  have hWdim : Module.finrank ℝ W = 2 :=
    finrank_essentialFlat33MaximalLinearSubspace_eq_two
      hflat h1 h2 m hreal
  have hFdim : Module.finrank ℝ (binaryCubics W) ≤ 4 := by
    rw [finrank_binaryCubics_eq_four_of_finrank_eq_two W hWdim]
  have hg : LinearIndependent ℝ (admissiblePointCubics u hu) :=
    admissiblePointCubics_linearIndependent hu hli
  have hhead : formMul x Q ∉ binaryCubics W :=
    head_not_mem_tail_of_five_independent_decomposition
      (admissiblePointCubics u hu) (binaryCubics W) (formMul x Q)
      alpha f hg hFdim hfW hnormal
  have hWne : W ≠ ⊥ := by
    intro hbot
    rw [hbot] at hWdim
    simp at hWdim
  obtain ⟨ell, hellW, hell⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hyW : formMul Q ell ∈ binaryCubics W := by
    have hcomm : formMul Q ell = formMul ell Q := by
      apply Subtype.ext
      exact formMul_comm _ _
    rw [hcomm]
    exact formMul_mem_binaryCubics hellW _hQW
  have hyNe : formMul Q ell ≠ 0 := by
    intro hy
    have hyVal := congrArg Subtype.val hy
    simp only [formMul_val, Submodule.coe_zero] at hyVal
    rcases mul_eq_zero.mp hyVal with hQzero | hellzero
    · exact hQ (Subtype.ext hQzero)
    · exact hell (Subtype.ext hellzero)
  obtain ⟨c, hcSum, hcAlpha, hcBinary⟩ :=
    exists_five_coefficients_selecting_tail
      (admissiblePointCubics u hu) (binaryCubics W) (formMul x Q)
      alpha f hg hFdim hhead hfW hnormal (formMul Q ell) hyW
  obtain ⟨d, _hdSum, hdAlpha, hdBinary⟩ :=
    exists_five_coefficients_selecting_head
      (admissiblePointCubics u hu) (binaryCubics W) (formMul x Q)
      alpha f hg hFdim hhead hfW hnormal
  have hcNe : c ≠ 0 := by
    intro hc
    rw [hc] at hcSum
    simp at hcSum
    exact hyNe hcSum.symm
  exact ⟨alpha, Q, f, ell, c, d, hQ, hell, hellW, hnormal,
    hcAlpha, hcBinary, hdAlpha, hdBinary, hcNe, hrelation c hcAlpha⟩

/-- The exceptional real square-zero augmented-rank-one chart is
unconditional: its rank-one column coordinates, five-dimensional
independence, and four-dimensional binary tail produce the visible local
relation and the explicit honest socle-localized syzygy. -/
theorem essentialFlat33_squareZero_rankOne_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hsquare : ∀ r ∈ m.asIdeal, ∀ t ∈ m.asIdeal, r * t = 0)
    (sigmaA : FlatOperatorAlgebra hflat)
    (hsigmaA : sigmaA ≠ 0)
    (hsigmaSocle : sigmaA ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigmaA ^ 2 = 0)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
          (LinearMap.range
            (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m sigmaA ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  obtain ⟨x, hx⟩ :=
    flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2
      (1 : FlatOperatorAlgebra hflat)
  obtain ⟨sigma, hsigmaRepresentative⟩ :=
    flatRhoOne_surjective_of_hilbert_three_three hflat h1 h2 sigmaA
  obtain ⟨alpha, Q, f, ell, c, d, _hQ, _hell, hellW, hnormal,
      hcAlpha, hcBinary, hdAlpha, hdBinary, hcNe, hresidue⟩ :=
    exists_essentialFlat33_squareZero_rankOne_fatPointCoefficientData
      hu hli L hflat h1 h2 a s ha m hreal hsquare x hx hrank
  let z : Fin 7 → FlatOperatorAlgebra hflat :=
    realFactorCoefficientEmbedding c
  have hzLocal : z ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m := by
    apply (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m z).mpr
    intro j
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp
    have hj := congrFun hresidue j
    change flatMaximalResidueQuotientMk hflat m
        (essentialFlat33AugmentedFlatRelationMap hflat a s z j) = 0
    rw [essentialFlat33AugmentedFlatRelationMap_apply, map_sum]
    simpa [z, realFactorCoefficientEmbedding,
      sevenColumnThreeRowRelationMap,
      essentialFlat33MaximalResidueAugmentedColumns,
      maximalResidueFlatRhoOne, map_mul] using hj
  let zLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨z, hzLocal⟩
  have hzFactor : essentialFlat33AugmentedFactorPart z = fun i ↦
      algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) := by
    funext i
    fin_cases i <;> rfl
  have hzVisible : zLocal ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
    intro hinvis
    have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m z).mp hinvis
    apply hcNe
    funext i
    have hi := congrFun hzero.2 i
    change flatMaximalResidueQuotientMk hflat m
        (essentialFlat33AugmentedFactorPart z i) = 0 at hi
    rw [show essentialFlat33AugmentedFactorPart z i =
        algebraMap ℝ (FlatOperatorAlgebra hflat) (c i) by
      exact congrFun hzFactor i] at hi
    apply (algebraMap ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal)).injective
    change algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) (c i) =
      algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) 0
    simpa only [map_zero] using hi
  have hell : flatRhoOne hflat ell ∈ m.asIdeal := hellW
  exact essentialFlat33_rankOneFatPointInvariant_goodSocleLocalRelation
    hu L hflat h2 a s m sigmaA hsigmaA hsigmaSocle hsigmaSq
      x sigma ell Q alpha c d f hx hsigmaRepresentative hell hnormal
      hcAlpha hcBinary hdAlpha hdBinary zLocal hzVisible hzFactor

end TernarySextic
