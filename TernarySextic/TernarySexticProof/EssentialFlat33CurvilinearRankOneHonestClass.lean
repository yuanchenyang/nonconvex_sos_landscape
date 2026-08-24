import TernarySextic.TernarySexticProof.EssentialFlat33CurvilinearLocalCoordinates
import TernarySextic.TernarySexticProof.EssentialFlat33RankOneFactorNormalForm
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedMinorSyzygies
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedRankThreeHonestClass
import TernarySextic.TernarySexticProof.EssentialFlat33AugmentedQuadraticRowCokernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace TernarySextic

/-! # The curvilinear augmented-rank-one cofactor endpoint

For a rank-one augmented residue matrix, every maximal minor vanishes in the
residue field.  In the curvilinear length-three algebra its first possibly
nonzero jet is therefore the socle jet `t^2`.  A nonzero such minor is already
an honest cubic-coefficient syzygy: insert any unused factor column as the
fourth column in the alternating cofactor relation.

The main theorem below packages this last implication without imposing a
choice of coordinates on the seven columns.  The separate local-jet statement
still needed to make the chart unconditional is precisely existence of a
nonzero augmented minor in the socle line. -/

private theorem exists_unused_factorColumn (x y z : Fin 7) :
    ∃ i : Fin 5,
      factorColumnEmbedding i ≠ x ∧
      factorColumnEmbedding i ≠ y ∧
      factorColumnEmbedding i ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> native_decide

/-! ## The seven-column first-jet calculation -/

/-- Seven independent columns with a common nonzero constant direction have
two first-jet directions transverse to that constant direction.  The
formulation includes second-jet coordinates because this is exactly the
coordinate vector of a column over `R[t]/(t^3)`. -/
theorem exists_nonzero_adjusted_firstJet_det_of_seven_coordinates
    (beta : Fin 7 → ℝ) (q : Fin 3 → ℝ)
    (gamma delta : Fin 7 → Fin 3 → ℝ)
    (hq : q ≠ 0)
    (hcoord : LinearIndependent ℝ (fun i : Fin 7 ↦
      ![beta i, gamma i 0, gamma i 1, gamma i 2,
        delta i 0, delta i 1, delta i 2])) :
    ∃ z x y : Fin 7,
      beta z ≠ 0 ∧
      threeColumnScalarDet q
        (fun j ↦ beta z * gamma x j - beta x * gamma z j)
        (fun j ↦ beta z * gamma y j - beta y * gamma z j) ≠ 0 := by
  let coord : Fin 7 → Fin 7 → ℝ := fun i ↦
    ![beta i, gamma i 0, gamma i 1, gamma i 2,
      delta i 0, delta i 1, delta i 2]
  have hspan : Submodule.span ℝ (Set.range coord) = ⊤ := by
    apply hcoord.span_eq_top_of_card_eq_finrank
    simp
  have hbeta : ∃ z, beta z ≠ 0 := by
    have he0 : ![(1 : ℝ), 0, 0, 0, 0, 0, 0] ∈
        Submodule.span ℝ (Set.range coord) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp he0
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin 7, c i * beta i = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      rw [hnone i, mul_zero]
    have hc0 := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc0
    simp [coord, hzero] at hc0
  obtain ⟨z, hbz⟩ := hbeta
  let adjusted : Fin 7 → Fin 3 → ℝ := fun i j ↦
    beta z * gamma i j - beta i * gamma z j
  have hadjustedSpan : Submodule.span ℝ (Set.range adjusted) = ⊤ := by
    apply top_unique
    intro r _hr
    let target : Fin 7 → ℝ :=
      ![0, r 0, r 1, r 2, 0, 0, 0]
    have htarget : target ∈ Submodule.span ℝ (Set.range coord) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp htarget
    have hbetaSum : ∑ i : Fin 7, c i * beta i = 0 := by
      have hc0 := congrFun hc 0
      simpa [coord, target] using hc0
    have hgammaSum : ∀ j : Fin 3,
        ∑ i : Fin 7, c i * gamma i j = r j := by
      intro j
      fin_cases j
      · have hc1 := congrFun hc 1
        simpa [coord, target] using hc1
      · have hc2 := congrFun hc 2
        simpa [coord, target] using hc2
      · have hc3 := congrFun hc 3
        simpa [coord, target] using hc3
    have hsum : ∑ i : Fin 7, (c i / beta z) • adjusted i = r := by
      funext j
      change ∑ i : Fin 7, (c i / beta z) *
        (beta z * gamma i j - beta i * gamma z j) = r j
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      have hfirst : ∑ i : Fin 7,
          c i / beta z * (beta z * gamma i j) =
          ∑ i : Fin 7, c i * gamma i j := by
        apply Finset.sum_congr rfl
        intro i _hi
        field_simp
      have hsecond : ∑ i : Fin 7,
          c i / beta z * (beta i * gamma z j) = 0 := by
        calc
          ∑ i : Fin 7, c i / beta z * (beta i * gamma z j) =
              ∑ i : Fin 7, ((c i * beta i) / beta z) * gamma z j := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
          _ = ((∑ i : Fin 7, c i * beta i) / beta z) * gamma z j := by
            rw [Finset.sum_div, Finset.sum_mul]
          _ = 0 := by rw [hbetaSum]; ring
      rw [hfirst, hsecond, sub_zero, hgammaSum]
    exact (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mpr
      ⟨fun i ↦ c i / beta z, hsum⟩
  have hqSpanNe : ℝ ∙ q ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ (ℝ ∙ q) = 3 := by
      rw [htop]
      simp
    rw [finrank_span_singleton hq] at hdim
    omega
  have hexistsOutside (S : Submodule ℝ (Fin 3 → ℝ)) (hS : S ≠ ⊤) :
      ∃ i : Fin 7, adjusted i ∉ S := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℝ (Set.range adjusted) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hall i
    rw [hadjustedSpan] at hle
    exact hS (top_unique hle)
  obtain ⟨x, hx⟩ := hexistsOutside (ℝ ∙ q) hqSpanNe
  let pair : Fin 2 → (Fin 3 → ℝ) :=
    Fin.cons (adjusted x) (fun _ : Fin 1 ↦ q)
  have hpair : LinearIndependent ℝ pair := by
    have hqLI : LinearIndependent ℝ (fun _ : Fin 1 ↦ q) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      have hc0 : c 0 • q = 0 := by
        simpa [Fin.sum_univ_one] using hc
      exact (smul_eq_zero.mp hc0).resolve_right hq
    have hx' : adjusted x ∉
        Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ q)) := by
      simpa using hx
    exact hqLI.fin_cons hx'
  have hpairDim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range pair)) = 2 := by
    simpa using finrank_span_eq_card hpair
  have hpairNe : Submodule.span ℝ (Set.range pair) ≠ ⊤ := by
    intro htop
    have hdim : Module.finrank ℝ
        (Submodule.span ℝ (Set.range pair)) = 3 := by
      rw [htop]
      simp
    omega
  obtain ⟨y, hy⟩ := hexistsOutside
    (Submodule.span ℝ (Set.range pair)) hpairNe
  have htriple : LinearIndependent ℝ ![adjusted y, adjusted x, q] := by
    have hcons := hpair.fin_cons hy
    have heq : Fin.cons (adjusted y) pair = ![adjusted y, adjusted x, q] := by
      funext i
      fin_cases i <;> rfl
    rw [← heq]
    exact hcons
  refine ⟨z, x, y, hbz, ?_⟩
  have hother := threeColumnScalarDet_ne_zero_of_linearIndependent
    (adjusted y) (adjusted x) q htriple
  intro hzero
  apply hother
  simp only [threeColumnScalarDet] at hzero ⊢
  linear_combination -hzero

/-- First- and second-jet coordinates over a curvilinear algebra force one
nonzero socle determinant.  This is the finite local-algebra calculation
behind the augmented-rank-one chart. -/
theorem exists_socle_det_of_seven_curvilinear_columns
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (t : R) (htCube : (t ^ 2) * t = 0)
    (C : Fin 7 → Fin 3 → R)
    (beta : Fin 7 → ℝ) (q : Fin 3 → ℝ)
    (gamma delta : Fin 7 → Fin 3 → ℝ)
    (hq : q ≠ 0)
    (hC : ∀ i j, C i j =
      (beta i * q j) • (1 : R) + gamma i j • t + delta i j • (t ^ 2))
    (hLI : LinearIndependent ℝ C) :
    ∃ z x y : Fin 7, ∃ c : ℝ, c ≠ 0 ∧
      threeColumnScalarDet (C z) (C x) (C y) = c • (t ^ 2) := by
  let coord : Fin 7 → Fin 7 → ℝ := fun i ↦
    ![beta i, gamma i 0, gamma i 1, gamma i 2,
      delta i 0, delta i 1, delta i 2]
  have hcoord : LinearIndependent ℝ coord := by
    rw [Fintype.linearIndependent_iff] at hLI ⊢
    intro c hc i
    apply hLI c
    funext j
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    have h4 := congrFun hc 4
    have h5 := congrFun hc 5
    have h6 := congrFun hc 6
    simp [coord] at h0 h1 h2 h3 h4 h5 h6
    change (∑ k : Fin 7, c k • C k) j = 0
    simp only [hC, Finset.sum_add_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_add, smul_smul]
    have hbq : ∑ k : Fin 7, c k * (beta k * q j) = 0 := by
      calc
        ∑ k : Fin 7, c k * (beta k * q j) =
            ∑ k : Fin 7, (c k * beta k) * q j := by
          apply Finset.sum_congr rfl
          intro k _hk
          ring
        _ = (∑ k : Fin 7, c k * beta k) * q j :=
          by rw [Finset.sum_mul]
        _ = 0 := by rw [h0, zero_mul]
    have hgamma : ∑ k : Fin 7, c k * gamma k j = 0 := by
      fin_cases j <;> assumption
    have hdelta : ∑ k : Fin 7, c k * delta k j = 0 := by
      fin_cases j <;> assumption
    have hfirstR : ∑ k : Fin 7,
        (c k * (beta k * q j)) • (1 : R) = 0 := by
      rw [← Finset.sum_smul, hbq, zero_smul]
    have hsecondR : ∑ k : Fin 7,
        (c k * gamma k j) • t = 0 := by
      rw [← Finset.sum_smul, hgamma, zero_smul]
    have hthirdR : ∑ k : Fin 7,
        (c k * delta k j) • (t ^ 2) = 0 := by
      rw [← Finset.sum_smul, hdelta, zero_smul]
    rw [hfirstR, hsecondR, hthirdR, zero_add]
    exact add_zero 0
  obtain ⟨z, x, y, hbz, hdet⟩ :=
    exists_nonzero_adjusted_firstJet_det_of_seven_coordinates
      beta q gamma delta hq hcoord
  let c : ℝ := (beta z)⁻¹ * threeColumnScalarDet q
    (fun j ↦ beta z * gamma x j - beta x * gamma z j)
    (fun j ↦ beta z * gamma y j - beta y * gamma z j)
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hbz) hdet
  refine ⟨z, x, y, c, hc, ?_⟩
  have ht3 : t ^ 3 = 0 := by
    simpa [pow_succ] using htCube
  have ht4 : t ^ 4 = 0 := by rw [pow_succ, ht3, zero_mul]
  have ht5 : t ^ 5 = 0 := by rw [pow_succ, ht4, zero_mul]
  have ht6 : t ^ 6 = 0 := by rw [pow_succ, ht5, zero_mul]
  let D : ℝ :=
    beta z * threeColumnScalarDet q (gamma x) (gamma y) -
      beta x * threeColumnScalarDet q (gamma z) (gamma y) +
      beta y * threeColumnScalarDet q (gamma z) (gamma x)
  have hDc : D = c := by
    dsimp [D, c]
    field_simp
    simp only [threeColumnScalarDet]
    ring
  rw [← hDc]
  simp only [threeColumnScalarDet, hC, D, Algebra.smul_def,
    map_mul, map_sub, map_add]
  ring_nf
  simp only [ht3, ht4, ht5, ht6, zero_mul, mul_zero, add_zero, sub_zero]

/-- Every determinant of three columns with a common rank-one constant jet
lies on the curvilinear socle line. -/
theorem curvilinear_column_det_eq_smul_square
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (t : R) (htCube : (t ^ 2) * t = 0)
    (C : Fin 7 → Fin 3 → R)
    (beta : Fin 7 → ℝ) (q : Fin 3 → ℝ)
    (gamma delta : Fin 7 → Fin 3 → ℝ)
    (hC : ∀ i j, C i j =
      (beta i * q j) • (1 : R) + gamma i j • t + delta i j • (t ^ 2))
    (x y z : Fin 7) :
    ∃ c : ℝ, threeColumnScalarDet (C x) (C y) (C z) = c • (t ^ 2) := by
  let c : ℝ :=
    beta x * threeColumnScalarDet q (gamma y) (gamma z) -
      beta y * threeColumnScalarDet q (gamma x) (gamma z) +
      beta z * threeColumnScalarDet q (gamma x) (gamma y)
  refine ⟨c, ?_⟩
  have ht3 : t ^ 3 = 0 := by simpa [pow_succ] using htCube
  have ht4 : t ^ 4 = 0 := by rw [pow_succ, ht3, zero_mul]
  have ht5 : t ^ 5 = 0 := by rw [pow_succ, ht4, zero_mul]
  have ht6 : t ^ 6 = 0 := by rw [pow_succ, ht5, zero_mul]
  simp only [threeColumnScalarDet, hC, c, Algebra.smul_def,
    map_mul, map_sub, map_add]
  ring_nf
  simp only [ht3, ht4, ht5, ht6, zero_mul, mul_zero, add_zero, sub_zero]

/-- Restricting a determinant of three honest linear columns to the flat
operator algebra is the determinant of their three restricted columns. -/
theorem flatRhoThree_linearColumnDet3_eq_threeColumnScalarDet
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (x y z : Fin 3 → Form 1) :
    flatRhoThree hflat (linearColumnDet3 x y z) =
      threeColumnScalarDet
        (fun j ↦ flatRhoOne hflat (x j))
        (fun j ↦ flatRhoOne hflat (y j))
        (fun j ↦ flatRhoOne hflat (z j)) := by
  have hterm (a b c : Form 1) :
      flatRhoThree hflat (formMul a (formMul b c)) =
        flatRhoOne hflat a *
          (flatRhoOne hflat b * flatRhoOne hflat c) := by
    have hcomm : formMul a (formMul b c) =
        formMul (formMul b c) a := by
      apply Subtype.ext
      exact formMul_comm _ _
    rw [hcomm, flatRhoThree_formMul, flatRhoTwo_formMul]
    ring
  have h012 := hterm (x 0) (y 1) (z 2)
  have h021 := hterm (x 0) (y 2) (z 1)
  have h102 := hterm (x 1) (y 0) (z 2)
  have h120 := hterm (x 1) (y 2) (z 0)
  have h201 := hterm (x 2) (y 0) (z 1)
  have h210 := hterm (x 2) (y 1) (z 0)
  simp only [linearColumnDet3, threeColumnScalarDet, map_sub, map_add]
  rw [h012, h021, h102, h120, h201, h210]
  rfl

/-- Genuine independent Hilbert--Burch columns, augmented residue rank one,
and a curvilinear basis force a nonzero augmented maximal minor on the
socle line. -/
theorem exists_nonzero_augmentedSocleMinor_of_curvilinear_rankOne
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (_htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (b : Module.Basis (Fin 2) ℝ (maximalIdealRealSubmodule m))
    (hb0 : (b 0 : FlatOperatorAlgebra hflat) = t)
    (hb1 : (b 1 : FlatOperatorAlgebra hflat) = t ^ 2)
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ∃ (x y z : Fin 7) (c : ℝ), c ≠ 0 ∧
      flatRhoThree hflat
        (linearColumnDet3
          (essentialFlat33AugmentedColumns a s x)
          (essentialFlat33AugmentedColumns a s y)
          (essentialFlat33AugmentedColumns a s z)) = c • (t ^ 2) ∧
      ∀ x' y' z' : Fin 7, ∃ c' : ℝ,
        flatRhoThree hflat
          (linearColumnDet3
            (essentialFlat33AugmentedColumns a s x')
            (essentialFlat33AugmentedColumns a s y')
            (essentialFlat33AugmentedColumns a s z')) = c' • (t ^ 2) := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  let C : Fin 7 → Fin 3 → FlatOperatorAlgebra hflat := fun i j ↦
    flatRhoOne hflat (essentialFlat33AugmentedColumns a s i j)
  have hrank' : Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
      (LinearMap.range
        (sevenColumnThreeRowRelationMap
          (essentialFlat33MaximalResidueAugmentedColumns a s m))) = 1 := by
    simpa [essentialFlat33MaximalResidueAugmentedRelationMap] using hrank
  obtain ⟨beta, q, hq, hshape, _hkernel⟩ :=
    exists_real_rankOne_essentialFlat33MaximalResidueAugmentedCoordinates
      a s m hreal hrank'
  let w : Fin 7 → Fin 3 → FlatOperatorAlgebra hflat := fun i j ↦
    C i j - (beta i * q j) • 1
  have hw : ∀ i j, w i j ∈ m.asIdeal := by
    intro i j
    apply (Submodule.Quotient.mk_eq_zero (p := m.asIdeal)).mp
    change flatMaximalResidueQuotientMk hflat m
      (C i j - (beta i * q j) • 1) = 0
    rw [map_sub]
    change essentialFlat33MaximalResidueAugmentedColumns a s m i j -
      algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (beta i * q j) = 0
    exact sub_eq_zero.mpr (hshape i j)
  have hwCoord : ∀ i j, ∃ gamma delta : ℝ,
      w i j = gamma • t + delta • (t ^ 2) := by
    intro i j
    exact
      @exists_smul_add_smul_square_eq_of_curvilinear_basis
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat)
        (maximalIdealRealSubmodule m) t b hb0 hb1 (w i j) (hw i j)
  choose gamma delta hgamma using hwCoord
  have hC : ∀ i j, C i j =
      (beta i * q j) • (1 : FlatOperatorAlgebra hflat) +
        gamma i j • t + delta i j • (t ^ 2) := by
    intro i j
    calc
      C i j = (gamma i j • t + delta i j • (t ^ 2)) +
          (beta i * q j) • 1 := by
        apply (sub_eq_iff_eq_add).mp
        simpa [w] using hgamma i j
      _ = (beta i * q j) • 1 + gamma i j • t +
          delta i j • (t ^ 2) := by abel
  have hpolyLI : LinearIndependent ℝ
      (essentialFlat33QuadraticRowColumns a s) :=
    essentialFlat33QuadraticRowColumns_linearIndependent
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      (admissiblePointCubics u hu) a s
      (admissiblePointCubics_linearIndependent hu hli) hsLI ha hs
  let E : (Fin 3 → Form 1) →ₗ[ℝ]
      (Fin 3 → FlatOperatorAlgebra hflat) :=
    (flatRhoOne hflat).compLeft (Fin 3)
  have hEinj : Function.Injective E := by
    intro x y hxy
    funext j
    apply flatRhoOne_injective_of_hilbert_three_three hflat h1 h2
    exact congrFun hxy j
  have hCLI : LinearIndependent ℝ C := by
    have himage : LinearIndependent ℝ
        (fun i ↦ E (essentialFlat33QuadraticRowColumns a s i)) :=
      hpolyLI.map' E (LinearMap.ker_eq_bot.mpr hEinj)
    change LinearIndependent ℝ
      (fun i ↦ E (essentialFlat33QuadraticRowColumns a s i))
    exact himage
  have htCube : (t ^ 2) * t = 0 := htSocle t ht
  obtain ⟨z, x, y, c, hc, hdet⟩ :=
    @exists_socle_det_of_seven_curvilinear_columns
      (FlatOperatorAlgebra hflat)
      (instCommRingFlatOperatorAlgebra hflat)
      (instAlgebraFlatOperatorAlgebra hflat)
      t htCube C beta q gamma delta hq hC hCLI
  refine ⟨z, x, y, c, hc, ?_, ?_⟩
  · rw [flatRhoThree_linearColumnDet3_eq_threeColumnScalarDet]
    exact hdet
  · intro x' y' z'
    obtain ⟨c', hc'⟩ :=
      @curvilinear_column_det_eq_smul_square
        (FlatOperatorAlgebra hflat)
        (instCommRingFlatOperatorAlgebra hflat)
        (instAlgebraFlatOperatorAlgebra hflat)
        t htCube C beta q gamma delta hC x' y' z'
    refine ⟨c', ?_⟩
    rw [flatRhoThree_linearColumnDet3_eq_threeColumnScalarDet]
    exact hc'

/-- A nonzero augmented determinant in the curvilinear socle produces a
nonzero honest cubic-syzygy class.  The socle-line equality is retained in the
conclusion so that downstream code can use the class as a selected local
class, rather than merely as an arbitrary nonzero class. -/
theorem exists_nonzero_honest_curvilinearCofactorClass_of_socleMinor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (t : FlatOperatorAlgebra hflat)
    (_ht : t ∈ m.asIdeal)
    (htSq : t ^ 2 ≠ 0)
    (_htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (x y z : Fin 7)
    (c : ℝ) (hc : c ≠ 0)
    (hminor : flatRhoThree hflat
      (linearColumnDet3
        (essentialFlat33AugmentedColumns a s x)
        (essentialFlat33AugmentedColumns a s y)
        (essentialFlat33AugmentedColumns a s z)) = c • (t ^ 2)) :
    ∃ (i : Fin 5) (d : Fin 5 → FlatOperatorAlgebra hflat),
      factorColumnEmbedding i ≠ x ∧
      factorColumnEmbedding i ≠ y ∧
      factorColumnEmbedding i ≠ z ∧
      d ≠ 0 ∧
      d ∈ flatCubicSyzygyClassSpace hflat u hu ∧
      d i = -(c • (t ^ 2)) := by
  obtain ⟨i, hix, hiy, hiz⟩ := exists_unused_factorColumn x y z
  let v := essentialFlat33AugmentedCofactorRelation a s
    (factorColumnEmbedding i) x y z
  let d := flatRhoThreeVector hflat v
  have hdi : d i = -(c • (t ^ 2)) := by
    change flatRhoThree hflat
      (essentialFlat33AugmentedCofactorRelation a s
        (factorColumnEmbedding i) x y z i) = _
    rw [essentialFlat33AugmentedCofactorRelation_apply_distinguished
      a s i x y z hix hiy hiz, map_neg, hminor]
  have hdne : d ≠ 0 := by
    intro hd
    have hi := congrFun hd i
    rw [hdi] at hi
    have hcSq : c • (t ^ 2) ≠ 0 := by
      exact (smul_ne_zero hc htSq)
    exact hcSq (neg_eq_zero.mp hi)
  refine ⟨i, d, hix, hiy, hiz, hdne, ?_, hdi⟩
  exact
    flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
      hu L hflat
      (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
      a s hs ha (factorColumnEmbedding i) x y z

/-- Coordinate-free version: it is enough to know that one augmented minor
is a nonzero real multiple of the chosen curvilinear socle generator. -/
theorem exists_nonzero_honest_curvilinearCofactorClass_of_exists_socleMinor
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (t : FlatOperatorAlgebra hflat)
    (ht : t ∈ m.asIdeal)
    (htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (hjet : ∃ (x y z : Fin 7) (c : ℝ), c ≠ 0 ∧
      flatRhoThree hflat
        (linearColumnDet3
          (essentialFlat33AugmentedColumns a s x)
          (essentialFlat33AugmentedColumns a s y)
          (essentialFlat33AugmentedColumns a s z)) = c • (t ^ 2)) :
    ∃ d : Fin 5 → FlatOperatorAlgebra hflat,
      d ≠ 0 ∧ d ∈ flatCubicSyzygyClassSpace hflat u hu := by
  obtain ⟨x, y, z, c, hc, hminor⟩ := hjet
  obtain ⟨_i, d, _hix, _hiy, _hiz, hdne, hdclass, _hdi⟩ :=
    exists_nonzero_honest_curvilinearCofactorClass_of_socleMinor
      hu L hflat h2 a s ha hs m t ht htSq htSocle x y z c hc hminor
  exact ⟨d, hdne, hdclass⟩

/-! ## From a socle cofactor vector to the selected local relation -/

/-- A nonzero element annihilating a maximal ideal has no annihilator
outside that maximal ideal. -/
theorem mem_maximalIdeal_of_mul_eq_zero_of_nonzero_mem_annihilator
    {R : Type*} [CommRing R]
    (m : MaximalSpectrum R) (sigma r : R)
    (hsigma : sigma ≠ 0)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (hmul : sigma * r = 0) :
    r ∈ m.asIdeal := by
  by_contra hr
  letI : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have hrq : Ideal.Quotient.mk m.asIdeal r ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk m.asIdeal r)⁻¹)
  have hdiff : v * r - 1 ∈ m.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv,
      inv_mul_cancel₀ hrq, map_one, sub_self]
  have hsDiff : sigma * (v * r - 1) = 0 :=
    Submodule.mem_annihilator.mp hsigmaSocle _ hdiff
  apply hsigma
  calc
    sigma = -(sigma * (v * r - 1)) + v * (sigma * r) := by ring
    _ = 0 := by rw [hsDiff, hmul]; ring

/-- If every augmented three-column determinant lies on a fixed real line,
then so does every coordinate of every four-column cofactor vector. -/
theorem exists_real_socleCoordinates_augmentedCofactorFlatVector
    {lambda : ApolarFunctional} {L : Form 1}
    (hflat : IsFlatLefschetzForm lambda L)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (sigma : FlatOperatorAlgebra hflat)
    (hall : ∀ x y z : Fin 7, ∃ c : ℝ,
      flatRhoThree hflat
        (linearColumnDet3
          (essentialFlat33AugmentedColumns a s x)
          (essentialFlat33AugmentedColumns a s y)
          (essentialFlat33AugmentedColumns a s z)) = c • sigma)
    (w x y z : Fin 7) :
    ∃ r : Fin 7 → ℝ,
      essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z =
        fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (r i) * sigma := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  let line : Submodule ℝ (FlatOperatorAlgebra hflat) := ℝ ∙ sigma
  have hdet (i j k : Fin 7) :
      flatRhoThree hflat
          (linearColumnDet3
            (essentialFlat33AugmentedColumns a s i)
            (essentialFlat33AugmentedColumns a s j)
            (essentialFlat33AugmentedColumns a s k)) ∈ line := by
    obtain ⟨c, hc⟩ := hall i j k
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self sigma)
  have hsingle (i k : Fin 7) (f : Form 3)
      (hf : flatRhoThree hflat f ∈ line) :
      flatRhoThree hflat ((Pi.single i f : Fin 7 → Form 3) k) ∈ line := by
    classical
    by_cases hki : k = i
    · subst k
      simpa using hf
    · simp [Pi.single_eq_of_ne hki]
  have hcoord (k : Fin 7) :
      essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z k ∈
        line := by
    change flatRhoThree hflat
      (sevenColumnThreeRowCofactorRelation
        (essentialFlat33AugmentedColumns a s) w x y z k) ∈ line
    simp only [sevenColumnThreeRowCofactorRelation, Pi.add_apply,
      map_add]
    apply line.add_mem
    · apply line.add_mem
      · apply line.add_mem
        · apply hsingle
          simpa only [map_neg] using line.neg_mem (hdet x y z)
        · apply hsingle
          exact hdet w y z
      · apply hsingle
        simpa only [map_neg] using line.neg_mem (hdet w x z)
    · apply hsingle
      exact hdet w x y
  choose r hr using fun k ↦ Submodule.mem_span_singleton.mp (hcoord k)
  refine ⟨r, ?_⟩
  funext k
  have hk := hr k
  change flatRhoThree hflat
      (sevenColumnThreeRowCofactorRelation
        (essentialFlat33AugmentedColumns a s) w x y z k) = _
  calc
    flatRhoThree hflat
        (sevenColumnThreeRowCofactorRelation
          (essentialFlat33AugmentedColumns a s) w x y z k) =
      r k • sigma := hk.symm
    _ = algebraMap ℝ (FlatOperatorAlgebra hflat) (r k) * sigma :=
      Algebra.smul_def _ _

/-- Exact pointwise sufficiency statement for the curvilinear rank-one
chart.  It asks that the full seven-coordinate restriction of one augmented
cofactor relation be a real constant vector times the chosen socle element,
with one nonzero factor coordinate.  Under that premise the divided constant
vector is automatically a visible local augmented relation, and the cofactor
identity supplies its honest socle-localized factor class. -/
theorem essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation_of_cofactorSocleCoordinates
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
    (h2 : apolarHilbertValue (residualFunctional B p u) 2 4 = 3)
    (a : Fin 5 → Fin 3 → Form 1)
    (s : Fin 2 → Fin 3 → Form 1)
    (ha : ∀ i, admissiblePointCubics u hu i =
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (a i j))
    (hs : ∀ k : Fin 2,
      ∑ j : Fin 3, formMul
        (degreeTwoApolarQuadrics33
          (residualFunctional B p u) h2 j) (s k j) = 0)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (t : FlatOperatorAlgebra hflat) (ht : t ∈ m.asIdeal)
    (htSq : t ^ 2 ≠ 0)
    (htSocle : ∀ z ∈ m.asIdeal, (t ^ 2) * z = 0)
    (w x y z : Fin 7) (r : Fin 7 → ℝ)
    (hr : essentialFlat33AugmentedCofactorFlatVector
        hflat a s w x y z =
      fun i ↦ algebraMap ℝ (FlatOperatorAlgebra hflat) (r i) * (t ^ 2))
    (i₀ : Fin 5) (hri₀ : r (factorColumnEmbedding i₀) ≠ 0) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m (t ^ 2) ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  letI : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  let zc : Fin 7 → FlatOperatorAlgebra hflat := fun i ↦
    algebraMap ℝ (FlatOperatorAlgebra hflat) (r i)
  have hsigmaSocle : t ^ 2 ∈ m.asIdeal.annihilator := by
    apply Submodule.mem_annihilator.mpr
    exact htSocle
  have hscaled : (t ^ 2) • zc =
      essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z := by
    rw [hr]
    funext i
    change (t ^ 2) * algebraMap ℝ (FlatOperatorAlgebra hflat) (r i) =
      algebraMap ℝ (FlatOperatorAlgebra hflat) (r i) * (t ^ 2)
    ring
  have hzRow : ∀ j : Fin 3,
      essentialFlat33AugmentedFlatRelationMap hflat a s zc j ∈
        m.asIdeal := by
    have hk := essentialFlat33AugmentedCofactorFlatVector_mem_kernel
      hflat a s w x y z
    rw [LinearMap.mem_ker] at hk
    rw [← hscaled, map_smul] at hk
    intro j
    apply mem_maximalIdeal_of_mul_eq_zero_of_nonzero_mem_annihilator
      m (t ^ 2) _ htSq hsigmaSocle
    exact congrFun hk j
  have hzMem : zc ∈
      essentialFlat33LocalAugmentedRelationSpace hflat a s m := by
    exact (mem_essentialFlat33LocalAugmentedRelationSpace_iff
      hflat a s m zc).mpr hzRow
  let zLocal : essentialFlat33LocalAugmentedRelationSpace hflat a s m :=
    ⟨zc, hzMem⟩
  have hzVisible : zLocal ∉
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
    intro hinvis
    have hzero := (mem_invisibleLocalAugmentedRelationSpace_iff
      hflat a s m zc).mp hinvis
    have hi := congrFun hzero.2 i₀
    change flatMaximalResidueQuotientMk hflat m
      (algebraMap ℝ (FlatOperatorAlgebra hflat)
        (r (factorColumnEmbedding i₀))) = 0 at hi
    letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      Ideal.Quotient.field m.asIdeal
    letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      flatOperatorMaximalResidueAlgebra m
    apply hri₀
    apply (algebraMap ℝ
      (FlatOperatorAlgebra hflat ⧸ m.asIdeal)).injective
    simpa only [map_zero] using hi
  have hzClass : essentialFlat33AugmentedFactorPart
      (fun j ↦ (t ^ 2) * zLocal.1 j) ∈
        flatCubicSyzygyClassSpace hflat u hu := by
    have hclass :=
      flatRhoThreeVector_essentialFlat33AugmentedCofactorRelation_mem_classSpace
        hu L hflat
        (degreeTwoApolarQuadrics33 (residualFunctional B p u) h2)
        a s hs ha w x y z
    have hfactor := essentialFlat33AugmentedFactorPart_cofactorFlatVector
      hflat a s w x y z
    rw [← hfactor] at hclass
    have heq : (fun j ↦ (t ^ 2) * zLocal.1 j) =
        essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hscaled
    rw [heq]
    exact hclass
  exact essentialFlat33_curvilinear_good_of_one_honest_class
    hu L hflat h2 a s m t ht htSq htSocle zLocal hzVisible hzClass

/-- The genuine augmented-residue-rank-one curvilinear chart is
unconditional.  Seven-column independence forces a nonzero second-jet
minor; all minors lie on the `t²` line.  Dividing the corresponding full
cofactor vector by `t²` gives the visible local relation used by the real
socle endpoint. -/
theorem essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (hli : LinearIndependent ℝ u)
    (L : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) L)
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
    (hrank :
      letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        Ideal.Quotient.field m.asIdeal
      Module.finrank (FlatOperatorAlgebra hflat ⧸ m.asIdeal)
        (LinearMap.range
          (essentialFlat33MaximalResidueAugmentedRelationMap a s m)) = 1) :
    ¬ essentialFlat33GoodSocleLocalRelationSpace
        hu L hflat h2 a s m (t ^ 2) ≤
      essentialFlat33InvisibleLocalRelationPart hflat a s m := by
  obtain ⟨x, y, z, c, hc, hminor, hall⟩ :=
    exists_nonzero_augmentedSocleMinor_of_curvilinear_rankOne
      hu hli L hflat h1 h2 a s hsLI ha hs m hreal t ht htSq htSocle
        b hb0 hb1 hrank
  obtain ⟨i₀, hi₀x, hi₀y, hi₀z⟩ := exists_unused_factorColumn x y z
  let w : Fin 7 := factorColumnEmbedding i₀
  obtain ⟨r, hr⟩ :=
    exists_real_socleCoordinates_augmentedCofactorFlatVector
      hflat a s (t ^ 2) hall w x y z
  have hri₀ : r (factorColumnEmbedding i₀) ≠ 0 := by
    intro hzero
    have hk := congrFun hr (factorColumnEmbedding i₀)
    have hfactor := congrFun
      (essentialFlat33AugmentedFactorPart_cofactorFlatVector
        hflat a s w x y z) i₀
    change essentialFlat33AugmentedCofactorFlatVector hflat a s w x y z
        (factorColumnEmbedding i₀) =
      flatRhoThree hflat
        (essentialFlat33AugmentedCofactorRelation a s w x y z i₀) at hfactor
    rw [hfactor] at hk
    change flatRhoThree hflat
        (essentialFlat33AugmentedCofactorRelation a s w x y z i₀) =
      algebraMap ℝ (FlatOperatorAlgebra hflat)
          (r (factorColumnEmbedding i₀)) * (t ^ 2) at hk
    rw [show w = factorColumnEmbedding i₀ by rfl,
      essentialFlat33AugmentedCofactorRelation_apply_distinguished
        a s i₀ x y z hi₀x hi₀y hi₀z,
      map_neg, hminor, hzero, map_zero] at hk
    have hzmul : (0 : FlatOperatorAlgebra hflat) * (t ^ 2) = 0 :=
      zero_mul _
    have hk0 : -(c • (t ^ 2)) = 0 := hk.trans hzmul
    exact (smul_ne_zero hc htSq) (neg_eq_zero.mp hk0)
  exact
    essentialFlat33_curvilinear_rankOne_goodSocleLocalRelation_of_cofactorSocleCoordinates
      hu L hflat h2 a s ha hs m t ht htSq htSocle w x y z r hr i₀ hri₀

end TernarySextic
