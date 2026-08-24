import TernarySextic.TernarySexticProof.EssentialFlat33CurvilinearRankOneHonestClass
import TernarySextic.TernarySexticProof.EssentialFlat33LocalAlgebraCases
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneFactorNormalForm
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankTwoSocleClass
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeSocleLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace TernarySextic

/-! # Exhausting the local augmented-rank-one charts

The curvilinear determinant argument naturally produces the distinguished
socle generator `t²`.  The obstruction criterion, however, quantifies over
an arbitrary nonzero socle element.  The first two results below record that
the good-relation kernel is unchanged by a nonzero real rescaling and that
every socle element in a curvilinear length-three algebra is such a rescaling
of `t²`.
-/

/-- In an Artinian local ring the unique maximal ideal is the nilradical. -/
theorem maximalSpectrum_asIdeal_le_nilradical_of_isLocal_artinian
    {R : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (m : MaximalSpectrum R) :
    m.asIdeal ≤ nilradical R := by
  rw [IsLocalRing.eq_maximalIdeal m.isMaximal,
    Ring.KrullDimLE.nilradical_eq_maximalIdeal]

/-- A Hilbert--Burch matrix whose minors are a nonzero scalar multiple of
the independent apolar quadratic basis has independent rows. -/
theorem linearIndependent_of_hasHilbertBurchMinors33
    (lambda : ApolarFunctional)
    (h2 : apolarHilbertValue lambda 2 4 = 3)
    (s : Fin 2 → Fin 3 → Form 1)
    (hs : HasHilbertBurchMinors33 lambda h2 s) :
    LinearIndependent ℝ s := by
  obtain ⟨r, hr, hq⟩ := hs
  have hminor : hilbertBurchMinors s ≠ 0 := by
    intro hzero
    have hqzero : degreeTwoApolarQuadrics33 lambda h2 0 = 0 := by
      rw [hq 0, hzero]
      simp
    exact LinearIndependent.ne_zero 0
      (degreeTwoApolarQuadrics33_linearIndependent lambda h2) hqzero
  have hs0 : s 0 ≠ 0 := by
    intro hzero
    apply hminor
    funext i
    fin_cases i <;>
      simp [hilbertBurchMinors, hzero]
  have hshape : s = ![s 0, s 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hshape, LinearIndependent.pair_iff' hs0]
  intro c hc
  apply hminor
  funext i
  have hc' : c • s 0 = s 1 := hc
  have h0 := congrFun hc' 0
  have h1 := congrFun hc' 1
  have h2' := congrFun hc' 2
  simp only [Pi.smul_apply] at h0 h1 h2'
  fin_cases i
  · apply Subtype.ext
    simp only [hilbertBurchMinors, formMul_val, Submodule.coe_sub]
    rw [← h1, ← h2']
    simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    ring_nf
    simp
  · apply Subtype.ext
    simp only [hilbertBurchMinors, formMul_val, Submodule.coe_sub]
    rw [← h0, ← h2']
    simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    ring_nf
    simp
  · apply Subtype.ext
    simp only [hilbertBurchMinors, formMul_val, Submodule.coe_sub]
    rw [← h0, ← h1]
    simp only [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    ring_nf
    simp

/-- Multiplying the chosen socle element by a nonzero real scalar does not
change the good local relation kernel. -/
theorem essentialFlat33GoodSocleLocalRelationSpace_smul_eq
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat) (c : ℝ) (hc : c ≠ 0) :
    essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m (c • sigma) =
      essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma := by
  ext z
  simp only [essentialFlat33GoodSocleLocalRelationSpace,
    LinearMap.mem_ker]
  change
    essentialFlat33FinBasisFactorProductObstructionMap hu ell hflat h2
        (essentialFlat33AugmentedFactorPart
          (fun i : Fin 7 ↦ (c • sigma) * z.1 i)) = 0 ↔
      essentialFlat33FinBasisFactorProductObstructionMap hu ell hflat h2
        (essentialFlat33AugmentedFactorPart
          (fun i : Fin 7 ↦ sigma * z.1 i)) = 0
  have hvector :
      essentialFlat33AugmentedFactorPart
          (fun i : Fin 7 ↦ (c • sigma) * z.1 i) =
        c • essentialFlat33AugmentedFactorPart
          (fun i : Fin 7 ↦ sigma * z.1 i) := by
    funext i
    change (c • sigma) * z.1 (factorColumnEmbedding i) =
      c • (sigma * z.1 (factorColumnEmbedding i))
    exact Algebra.smul_mul_assoc c sigma (z.1 (factorColumnEmbedding i))
  rw [hvector, map_smul]
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_left hc
  · intro h
    rw [h, smul_zero]

/-- In a curvilinear basis `t,t²`, every element annihilating the maximal
ideal is a real multiple of `t²`. -/
theorem exists_smul_square_eq_of_mem_annihilator_curvilinear_basis
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (W : Submodule ℝ R) (t sigma : R)
    (ht : t ∈ W) (htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ W, (t ^ 2) * z = 0)
    (b : Module.Basis (Fin 2) ℝ W)
    (hb0 : (b 0 : R) = t) (hb1 : (b 1 : R) = t ^ 2)
    (hsigmaW : sigma ∈ W)
    (hsigmaSocle : ∀ z ∈ W, sigma * z = 0) :
    ∃ c : ℝ, sigma = c • (t ^ 2) := by
  obtain ⟨a, c, hsigma⟩ :=
    exists_smul_add_smul_square_eq_of_curvilinear_basis
      W t b hb0 hb1 sigma hsigmaW
  have hsigmaMul : sigma * t = 0 := hsigmaSocle t ht
  have htCube : (t ^ 2) * t = 0 := htSocle t ht
  have hcCube : (c • (t ^ 2)) * t = 0 := by
    rw [smul_mul_assoc, htCube, smul_zero]
  have haSq : a • (t ^ 2) = 0 := by
    calc
      a • (t ^ 2) = (a • t) * t := by rw [smul_mul_assoc, pow_two]
      _ = (a • t + c • (t ^ 2)) * t := by
        rw [add_mul, hcCube, add_zero]
      _ = sigma * t := by rw [← hsigma]
      _ = 0 := hsigmaMul
  have ha : a = 0 := (smul_eq_zero.mp haSq).resolve_right htSq
  refine ⟨c, ?_⟩
  rw [hsigma, ha, zero_smul, zero_add]

/-- The curvilinear augmented-rank-one theorem for an arbitrary nonzero
square-zero socle element, rather than only the normalized generator `t²`. -/
theorem essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation_of_socle
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (t : FlatOperatorAlgebra hflat) (ht : t ∈ m.asIdeal)
    (htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (b : Module.Basis (Fin 2) ℝ (maximalIdealRealSubmodule m))
    (hb0 : (b 0 : FlatOperatorAlgebra hflat) = t)
    (hb1 : (b 1 : FlatOperatorAlgebra hflat) = t ^ 2)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  have hsigmaM : sigma ∈ m.asIdeal := by
    have hsqMem : sigma * sigma ∈ m.asIdeal := by
      change sigma ^ 2 ∈ m.asIdeal
      rw [hsigmaSq]
      exact m.asIdeal.zero_mem
    exact (m.isMaximal.isPrime.mem_or_mem hsqMem).elim id id
  obtain ⟨c, hcSigma⟩ :=
    @exists_smul_square_eq_of_mem_annihilator_curvilinear_basis
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (maximalIdealRealSubmodule m) t sigma ht htSq htSocle b hb0 hb1
        hsigmaM (fun z hz ↦
          Submodule.mem_annihilator.mp hsigmaSocle z hz)
  have hc : c ≠ 0 := by
    intro hzero
    apply hsigma
    simpa [hzero] using hcSigma
  have hnormalized :=
    essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation
      hu hli ell hflat h1 h2 a s hsLI ha hs m hreal t ht htSq htSocle
        b hb0 hb1 hrank
  rw [hcSigma,
    essentialFlat33GoodSocleLocalRelationSpace_smul_eq
      hu ell hflat h2 a s m (t ^ 2) c hc]
  exact hnormalized

/-- At a genuine real length-three local component, the square-zero and
curvilinear alternatives exhaust augmented residue rank one. -/
theorem essentialFlat33_localReal_rankOne_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hcube : ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
      ∀ z ∈ m.asIdeal, (x * y) * z = 0)
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain hsquare | ⟨t, ht, htSq, htSocle, b, hb0, hb1⟩ :=
    essentialFlat33_realMaximalIdeal_squareZero_or_curvilinear
      hflat h2 m hreal hcube
  · exact essentialFlat33_squareZero_rankOne_goodSocleLocalRelation
      hu hli ell hflat h1 h2 a s ha m hreal hsquare sigma hsigma
        hsigmaSocle hsigmaSq hrank
  · exact
      essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation_of_socle
        hu hli ell hflat h1 h2 a s hsLI ha hs m hreal t ht htSq
          htSocle b hb0 hb1 sigma hsigma hsigmaSocle hsigmaSq hrank

/-- Intrinsic local-algebra form: containment of the selected maximal ideal
in the nilradical supplies the cube-zero hypothesis automatically. -/
theorem essentialFlat33_nilpotentLocal_rankOne_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (hsLI : LinearIndependent ℝ s)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (hreal : ¬ IsNonrealFlatOperatorMaximalResidue m)
    (hnil : m.asIdeal ≤ nilradical (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  have hcubeElem : ∀ x ∈ m.asIdeal, x ^ 3 = 0 := by
    intro x hx
    have htotal : Module.finrank ℝ (FlatOperatorAlgebra hflat) = 3 := by
      rw [finrank_flatOperatorAlgebra hflat, h2]
    apply @cube_eq_zero_of_isNilpotent_of_finrank_eq_three
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      (instModuleFiniteFlatOperatorAlgebra hflat) htotal x
    exact mem_nilradical.mp (hnil hx)
  have hcube : ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
      ∀ z ∈ m.asIdeal, (x * y) * z = 0 := by
    intro x hx y hy z hz
    exact
      @triple_mul_eq_zero_of_forall_mem_cube_eq_zero
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat)
        (maximalIdealRealSubmodule m) hcubeElem x y z hx hy hz
  exact essentialFlat33_localReal_rankOne_goodSocleLocalRelation
    hu hli ell hflat h1 h2 a s hsLI ha hs m hreal hcube sigma hsigma
      hsigmaSocle hsigmaSq hrank

/-- Complete pointwise augmented-rank split for a square-zero socle class.
Rank one is closed by the local fat/curvilinear classification.  In ranks
two and three the only retained inputs are the explicit one-vector honest
socle-minor and socle-cofactor landing statements. -/
theorem essentialFlat33_squareZero_good_of_augmentedRankCases
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (h1 : apolarHilbertValue (residualFunctional B p u) 1 5 = 3)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hsHB : HasHilbertBurchMinors33
      (residualFunctional B p u) h2 s)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hsigmaSq : sigma ^ 2 = 0)
    (hrankOneLocal :
      (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) →
      ∀ x ∈ m.asIdeal, ∀ y ∈ m.asIdeal,
        ∀ z ∈ m.asIdeal, (x * y) * z = 0)
    (hrankTwoClass :
      (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 2) →
      HasEssentialFlat33AugmentedRankTwoSocleMinorClassAt
        hu ell hflat a s m sigma)
    (hrankThreeClass :
      (letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 3) →
      HasEssentialFlat33AugmentedRankThreeSocleCofactorClassAt
        hu ell hflat a s m sigma) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu ell hflat h2 a s m sigma ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  have hsLI : LinearIndependent ℝ s :=
    linearIndependent_of_hasHilbertBurchMinors33
      (residualFunctional B p u) h2 s hsHB
  have hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0 := by
    intro k
    exact relation_of_hasHilbertBurchMinors33
      (residualFunctional B p u) h2 s hsHB k
  have hreal : ¬ IsNonrealFlatOperatorMaximalResidue m :=
    not_nonrealResidue_of_nonzero_squareZero_socle
      h2 m sigma hsigma hsigmaSocle hsigmaSq
  rcases finrank_essentialFlat33_maximalResidueAugmentedRange_cases
      hu hli hflat h1 h2 a s ha hsHB m with hrank | hrank | hrank
  · exact essentialFlat33_localReal_rankOne_goodSocleLocalRelation
      hu hli ell hflat h1 h2 a s hsLI ha hs m hreal
        (hrankOneLocal hrank) sigma hsigma hsigmaSocle hsigmaSq hrank
  · exact essentialFlat33_rankTwo_squareZero_good_of_socleMinorClass
      hu ell hflat h2 a s m sigma hsigma hsigmaSocle hsigmaSq hrank
        (hrankTwoClass hrank)
  · exact essentialFlat33_rankThree_squareZero_good_of_socleCofactorClass
      hu ell hflat h2 a s m sigma hsigma hsigmaSocle hsigmaSq
        (hrankThreeClass hrank)

end TernarySextic
