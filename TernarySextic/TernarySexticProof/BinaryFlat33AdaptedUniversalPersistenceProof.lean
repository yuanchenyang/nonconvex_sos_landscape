import TernarySextic.TernarySexticProof.BinaryFlat33AdaptedPivotGlobalPersistence
import TernarySextic.TernarySexticProof.BinaryFlatCubicMinorSyzygies

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace TernarySextic

/-! # Toward binary adapted universal persistence

The first genuinely global simplification is that multiplication of a
maximal-socle class only sees the residue of the multiplier.  For the flat
operator algebra, every maximal residue scalar is represented by a linear
form.  Consequently every exact quadratic-coefficient factor syzygy becomes
universal after multiplication by a maximal-socle scalar, without requiring
global surjectivity of `flatRhoOne`.
-/

/-- Every scalar in a maximal residue of the flat operator algebra is
represented by a degree-one form.  This local statement is compatible with
the global failure of surjectivity of `flatRhoOne` in the binary `(3,3)`
branch. -/
theorem maximalResidueFlatRhoOne_surjective
    {lambda : ApolarFunctional} {ell : Form 1}
    {hflat : IsFlatLefschetzForm lambda ell}
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat)) :
    Function.Surjective (maximalResidueFlatRhoOne m) := by
  letI commRingR : CommRing (FlatOperatorAlgebra hflat) :=
    instCommRingFlatOperatorAlgebra hflat
  letI moduleR : Module ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFlatOperatorAlgebra hflat
  letI algebraR : Algebra ℝ (FlatOperatorAlgebra hflat) :=
    instAlgebraFlatOperatorAlgebra hflat
  letI : Field (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  letI : Algebra ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    flatOperatorMaximalResidueAlgebra m
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat) :=
    instModuleFiniteFlatOperatorAlgebra hflat
  letI : Module.Finite ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
    inferInstance
  let rho : Form 1 →ₗ[ℝ] (FlatOperatorAlgebra hflat ⧸ m.asIdeal) := {
    toFun := maximalResidueFlatRhoOne m
    map_add' := by
      intro x y
      change Submodule.Quotient.mk (flatRhoOne hflat (x + y)) = _
      rw [map_add]
      rfl
    map_smul' := by
      intro r x
      change Submodule.Quotient.mk (flatRhoOne hflat (r • x)) = _
      rw [map_smul]
      rfl }
  have hrho : ∀ x, rho x = maximalResidueFlatRhoOne m x := by
    intro x
    rfl
  rcases finiteRealField_finrank_eq_one_or_two
      (K := FlatOperatorAlgebra hflat ⧸ m.asIdeal) with hK | hK
  · have hscalar := algebraMap_surjective_of_finrank_eq_one hK
    intro y
    obtain ⟨r, rfl⟩ := hscalar y
    refine ⟨r • ell, ?_⟩
    rw [← hrho]
    change Submodule.Quotient.mk (flatRhoOne hflat (r • ell)) = _
    rw [map_smul, flatRhoOne_ell]
    rfl
  · by_contra hsurj
    have hrangeNeTop : LinearMap.range rho ≠ ⊤ := by
      intro htop
      exact hsurj (LinearMap.range_eq_top.mp htop)
    have hrangeLt : Module.finrank ℝ (LinearMap.range rho) < 2 := by
      simpa only [hK] using (LinearMap.range rho).finrank_lt hrangeNeTop
    let scalarRange : Submodule ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
      LinearMap.range
        (Algebra.linearMap ℝ
          (FlatOperatorAlgebra hflat ⧸ m.asIdeal))
    have hscalarDim : Module.finrank ℝ scalarRange = 1 := by
      change Module.finrank ℝ (LinearMap.range
        (Algebra.linearMap ℝ
          (FlatOperatorAlgebra hflat ⧸ m.asIdeal))) = 1
      rw [LinearMap.finrank_range_of_inj]
      · simp
      · exact (algebraMap ℝ
          (FlatOperatorAlgebra hflat ⧸ m.asIdeal)).injective
    have hscalarLe : scalarRange ≤ LinearMap.range rho := by
      rintro y ⟨r, rfl⟩
      refine ⟨r • ell, ?_⟩
      change Submodule.Quotient.mk (flatRhoOne hflat (r • ell)) = _
      rw [map_smul, flatRhoOne_ell]
      rfl
    have hrangeDim : Module.finrank ℝ (LinearMap.range rho) = 1 := by
      have hle := Submodule.finrank_mono hscalarLe
      rw [hscalarDim] at hle
      omega
    have hrangeEqScalar : LinearMap.range rho = scalarRange := by
      exact Submodule.eq_of_le_of_finrank_eq hscalarLe
        (by rw [hrangeDim, hscalarDim]) |>.symm
    have hgeneratorScalar : ∀ x : Form 1,
        ∃ r : ℝ, maximalResidueFlatRhoOne m x =
          algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal) r := by
      intro x
      have hx : rho x ∈ LinearMap.range rho := ⟨x, rfl⟩
      rw [hrangeEqScalar] at hx
      obtain ⟨r, hr⟩ := hx
      exact ⟨r, by simpa only [hrho] using hr.symm⟩
    have hallScalarMod : ∀ r : FlatOperatorAlgebra hflat,
        ∃ s : ℝ, r - algebraMap ℝ (FlatOperatorAlgebra hflat) s ∈
          m.asIdeal := by
      intro r
      refine Algebra.adjoin_induction
        (s := Set.range (flatMultiplicationOperator hflat))
        (p := fun z hz ↦ ∃ s : ℝ,
          (⟨z, hz⟩ : FlatOperatorAlgebra hflat) -
              algebraMap ℝ (FlatOperatorAlgebra hflat) s ∈ m.asIdeal)
        ?_ ?_ ?_ ?_ r.2
      · intro z hz
        obtain ⟨x, rfl⟩ := hz
        obtain ⟨s, hs⟩ := hgeneratorScalar x
        refine ⟨s, ?_⟩
        apply (Submodule.Quotient.eq m.asIdeal).mp
        exact hs
      · intro s
        refine ⟨s, ?_⟩
        have hscalar :
            (⟨algebraMap ℝ (Module.End ℝ (ApolarPieceTwo lambda)) s,
                (Algebra.adjoin ℝ
                  (Set.range (flatMultiplicationOperator hflat))).algebraMap_mem s⟩ :
              FlatOperatorAlgebra hflat) =
              algebraMap ℝ (FlatOperatorAlgebra hflat) s := by
          apply Subtype.ext
          rfl
        rw [hscalar, sub_self]
        exact m.asIdeal.zero_mem
      · intro x y hx hy ihx ihy
        obtain ⟨a, ha⟩ := ihx
        obtain ⟨b, hb⟩ := ihy
        refine ⟨a + b, ?_⟩
        have hxy : x + y ∈ Algebra.adjoin ℝ
            (Set.range (flatMultiplicationOperator hflat)) :=
          (Algebra.adjoin ℝ
            (Set.range (flatMultiplicationOperator hflat))).add_mem hx hy
        have hid :
            (⟨x + y, hxy⟩ : FlatOperatorAlgebra hflat) -
                algebraMap ℝ (FlatOperatorAlgebra hflat) (a + b) =
              ((⟨x, hx⟩ : FlatOperatorAlgebra hflat) -
                  algebraMap ℝ (FlatOperatorAlgebra hflat) a) +
                ((⟨y, hy⟩ : FlatOperatorAlgebra hflat) -
                  algebraMap ℝ (FlatOperatorAlgebra hflat) b) := by
          have hsum :
              (⟨x + y, hxy⟩ : FlatOperatorAlgebra hflat) =
                (⟨x, hx⟩ : FlatOperatorAlgebra hflat) +
                  (⟨y, hy⟩ : FlatOperatorAlgebra hflat) := by
            rfl
          rw [hsum]
          rw [map_add]
          abel
        rw [hid]
        exact m.asIdeal.add_mem ha hb
      · intro x y hx hy ihx ihy
        obtain ⟨a, ha⟩ := ihx
        obtain ⟨b, hb⟩ := ihy
        refine ⟨a * b, ?_⟩
        have hxy : x * y ∈ Algebra.adjoin ℝ
            (Set.range (flatMultiplicationOperator hflat)) :=
          (Algebra.adjoin ℝ
            (Set.range (flatMultiplicationOperator hflat))).mul_mem hx hy
        have hleft := m.asIdeal.mul_mem_left
          (⟨x, hx⟩ : FlatOperatorAlgebra hflat) hb
        have hright := m.asIdeal.mul_mem_right
          (algebraMap ℝ (FlatOperatorAlgebra hflat) b) ha
        have hprod :
            (⟨x * y, hxy⟩ : FlatOperatorAlgebra hflat) =
              (⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                (⟨y, hy⟩ : FlatOperatorAlgebra hflat) := by
          rfl
        have hid :
            (⟨x * y, hxy⟩ : FlatOperatorAlgebra hflat) -
                algebraMap ℝ (FlatOperatorAlgebra hflat) (a * b) =
              (⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                  ((⟨y, hy⟩ : FlatOperatorAlgebra hflat) -
                    algebraMap ℝ (FlatOperatorAlgebra hflat) b) +
                ((⟨x, hx⟩ : FlatOperatorAlgebra hflat) -
                    algebraMap ℝ (FlatOperatorAlgebra hflat) a) *
                  algebraMap ℝ (FlatOperatorAlgebra hflat) b := by
          rw [hprod, map_mul]
          calc
            (⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                  (⟨y, hy⟩ : FlatOperatorAlgebra hflat) -
                algebraMap ℝ (FlatOperatorAlgebra hflat) a *
                  algebraMap ℝ (FlatOperatorAlgebra hflat) b =
                ((⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                    (⟨y, hy⟩ : FlatOperatorAlgebra hflat) -
                  (⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                    algebraMap ℝ (FlatOperatorAlgebra hflat) b) +
                ((⟨x, hx⟩ : FlatOperatorAlgebra hflat) *
                    algebraMap ℝ (FlatOperatorAlgebra hflat) b -
                  algebraMap ℝ (FlatOperatorAlgebra hflat) a *
                    algebraMap ℝ (FlatOperatorAlgebra hflat) b) := by
              abel
            _ = _ := by
              apply Subtype.ext
              change
                x * y - x *
                    (algebraMap ℝ (FlatOperatorAlgebra hflat) b).1 +
                    (x * (algebraMap ℝ
                        (FlatOperatorAlgebra hflat) b).1 -
                      (algebraMap ℝ
                        (FlatOperatorAlgebra hflat) a).1 *
                        (algebraMap ℝ
                          (FlatOperatorAlgebra hflat) b).1) =
                  x * (y -
                    (algebraMap ℝ (FlatOperatorAlgebra hflat) b).1) +
                    (x - (algebraMap ℝ
                      (FlatOperatorAlgebra hflat) a).1) *
                      (algebraMap ℝ
                        (FlatOperatorAlgebra hflat) b).1
              rw [mul_sub, sub_mul]
        rw [hid]
        exact m.asIdeal.add_mem hleft hright
    have hscalarSurj : Function.Surjective
        (algebraMap ℝ (FlatOperatorAlgebra hflat ⧸ m.asIdeal)) := by
      intro y
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m.asIdeal y
      obtain ⟨s, hs⟩ := hallScalarMod r
      refine ⟨s, ?_⟩
      apply Eq.symm
      exact (Submodule.Quotient.eq m.asIdeal).mpr hs
    have hdimOne : Module.finrank ℝ
        (FlatOperatorAlgebra hflat ⧸ m.asIdeal) = 1 := by
      let E : ℝ ≃ₗ[ℝ] (FlatOperatorAlgebra hflat ⧸ m.asIdeal) :=
        LinearEquiv.ofBijective
          (Algebra.linearMap ℝ
            (FlatOperatorAlgebra hflat ⧸ m.asIdeal))
          ⟨(algebraMap ℝ
            (FlatOperatorAlgebra hflat ⧸ m.asIdeal)).injective,
            hscalarSurj⟩
      have hdim := LinearEquiv.finrank_eq E
      simpa using hdim.symm
    omega

/-- For a vector supported by a maximal-socle scalar, it suffices to lift
its products by degree-one flat classes.  Surjectivity at the residue then
reduces every algebra multiplier to one of those degree-one classes; the
difference is killed by the socle scalar. -/
theorem leftMulVector_mem_universal_of_maximalSocle_and_linearLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
    (sigma : FlatOperatorAlgebra hflat)
    (hsigmaSocle : sigma ∈ m.asIdeal.annihilator)
    (z : Fin 5 → FlatOperatorAlgebra hflat)
    (hlinear : ∀ x : Form 1,
      ∃ v : Fin 5 → Form 3,
        v ∈ LinearMap.ker
            (indexedFormMulMap (b := 3) (admissiblePointCubics u hu)) ∧
          flatRhoThreeVector hflat v = fun i ↦
            flatRhoOne hflat x * leftMulVector sigma z i) :
    leftMulVector sigma z ∈
      universalFlatCubicSyzygySubmodule hflat u hu := by
  intro r
  obtain ⟨x, hx⟩ := maximalResidueFlatRhoOne_surjective m
    (flatMaximalResidueQuotientMk hflat m r)
  have hdiff : r - flatRhoOne hflat x ∈ m.asIdeal := by
    apply (Submodule.Quotient.eq m.asIdeal).mp
    exact hx.symm
  have hsigmaDiff : sigma * (r - flatRhoOne hflat x) = 0 := by
    simpa only [smul_eq_mul] using
      (Submodule.mem_annihilator.mp hsigmaSocle _ hdiff)
  obtain ⟨v, hvKernel, hvRho⟩ := hlinear x
  refine ⟨v, hvKernel, ?_⟩
  rw [hvRho]
  funext i
  change flatRhoOne hflat x * (sigma * z i) = r * (sigma * z i)
  have hrsigma : r * sigma = flatRhoOne hflat x * sigma := by
    have hzero : (r - flatRhoOne hflat x) * sigma = 0 := by
      simpa [mul_comm] using hsigmaDiff
    calc
      r * sigma =
          ((r - flatRhoOne hflat x) + flatRhoOne hflat x) * sigma := by
            exact congrArg (fun t : FlatOperatorAlgebra hflat ↦ t * sigma)
              (sub_add_cancel r (flatRhoOne hflat x)).symm
      _ = (r - flatRhoOne hflat x) * sigma +
          flatRhoOne hflat x * sigma := add_mul _ _ _
      _ = flatRhoOne hflat x * sigma := by
        rw [hzero]
        exact zero_add _
  calc
    flatRhoOne hflat x * (sigma * z i) =
        (flatRhoOne hflat x * sigma) * z i :=
      (mul_assoc _ _ _).symm
    _ = (r * sigma) * z i := by rw [hrsigma]
    _ = r * (sigma * z i) := mul_assoc _ _ _

/-- Pointwise version: a visible local cofactor relation with honest
degree-one-multiple lifts is already the minimal adapted universal class. -/
theorem binaryFlat33_adaptedUniversalClass_of_linearLifts
    {B : DotForm} {p : Poly} {u : RankFiveVec}
    (hu : IsAdmissiblePoint u) (ell : Form 1)
    (hflat : IsFlatLefschetzForm (residualFunctional B p u) ell)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (hlinear : ∀ (m : MaximalSpectrum (FlatOperatorAlgebra hflat))
      (sigma : FlatOperatorAlgebra hflat),
      sigma ≠ 0 → sigma ∈ m.asIdeal.annihilator →
        ∃ z : Fin 5 → FlatOperatorAlgebra hflat,
          IsBinaryFlat33VisibleLocalCofactorRelation hflat a c m z ∧
            ∀ x : Form 1,
              ∃ v : Fin 5 → Form 3,
                v ∈ LinearMap.ker
                    (indexedFormMulMap (b := 3)
                      (admissiblePointCubics u hu)) ∧
                  flatRhoThreeVector hflat v = fun i ↦
                    flatRhoOne hflat x * leftMulVector sigma z i) :
    HasBinaryFlat33SocleAdaptedUniversalClass hu ell hflat a c := by
  intro m sigma hsigma hsigmaSocle
  obtain ⟨z, hzVisible, hzLinear⟩ :=
    hlinear m sigma hsigma hsigmaSocle
  refine ⟨z, hzVisible, ?_⟩
  exact leftMulVector_mem_universal_of_maximalSocle_and_linearLifts
    hu ell hflat m sigma hsigmaSocle z hzLinear

/-! ## Scalar-CI coprimality -/

/-- In a gcd-free scalar-CI presentation the complementary cubic is not a
multiple of the linear CI generator.  This is the first division hypothesis
needed by any explicit `(e,g)` saturation proof. -/
theorem binaryFlat33_complementaryCubic_not_formMul_of_gcdFree
    {u : RankFiveVec} (hu : IsAdmissiblePoint u)
    (hgcdFree : ¬ FactorCubicsHaveCommonLinearFactor u)
    (e : Form 1) (g : Form 3)
    (a : Fin 5 → Form 2) (c : Fin 5 → ℝ)
    (he : e ≠ 0)
    (hdecomp : ∀ i : Fin 5,
      admissiblePointCubics u hu i = formMul e (a i) + c i • g) :
    ∀ q : Form 2, g ≠ formMul e q := by
  intro q hg
  apply hgcdFree
  refine ⟨e, fun i ↦ a i + c i • q, ?_, ?_⟩
  · intro heVal
    apply he
    exact Subtype.ext heVal
  · intro i
    have hi := congrArg Subtype.val (hdecomp i)
    rw [hg] at hi
    have hi' : u i = e.1 * (a i).1 +
        MvPolynomial.C (c i) * (e.1 * q.1) := by
      simpa [admissiblePointCubics, formMul,
        MvPolynomial.smul_eq_C_mul] using hi
    calc
      u i = e.1 * (a i).1 +
          MvPolynomial.C (c i) * (e.1 * q.1) := hi'
      _ = (formMul e (a i + c i • q)).1 := by
        simp [formMul, MvPolynomial.smul_eq_C_mul]
        ring

end TernarySextic
