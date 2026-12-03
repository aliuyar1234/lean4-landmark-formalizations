import OMAStatements.S_arxiv_2501_11976
import Mathlib

/- ========== Common.lean ========== -/

namespace BizzarriRev

open OMA.S_arxiv_2501_11976

/-- Rotation algebra hom sending U to x^2 + y^2 and V to z. -/
noncomputable def rho : Polys ℝ 2 →ₐ[ℝ] Polys ℝ 3 :=
  MvPolynomial.aeval
    ![(MvPolynomial.X (0 : Fin 3)) ^ 2 + (MvPolynomial.X (1 : Fin 3)) ^ 2,
      MvPolynomial.X (2 : Fin 3)]

lemma rho_apply (F : Polys ℝ 2) : rho F = surfaceEquation F := rfl

lemma rho_X0 :
    rho (MvPolynomial.X (0 : Fin 2)) =
      (MvPolynomial.X (0 : Fin 3)) ^ 2 + (MvPolynomial.X (1 : Fin 3)) ^ 2 := by
  simp [rho]

lemma rho_X1 :
    rho (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (2 : Fin 3) := by
  simp [rho]

lemma eval_rho (x : Fin 3 → ℝ) (F : Polys ℝ 2) :
    MvPolynomial.eval x (rho F) =
      MvPolynomial.eval ![x 0 ^ 2 + x 1 ^ 2, x 2] F := by
  have h1 : MvPolynomial.aeval x (rho F) =
      MvPolynomial.aeval ![x 0 ^ 2 + x 1 ^ 2, x 2] F := by
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [rho]
  simpa [MvPolynomial.aeval_def] using h1

/-- Profile evaluation algebra hom sending U to h(t) and V to b(t). -/
noncomputable def profileMap (h b : Polynomial ℝ) : Polys ℝ 2 →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![h, b]

lemma profileMap_X0 (h b : Polynomial ℝ) :
    profileMap h b (MvPolynomial.X (0 : Fin 2)) = h := by
  simp [profileMap]

lemma profileMap_X1 (h b : Polynomial ℝ) :
    profileMap h b (MvPolynomial.X (1 : Fin 2)) = b := by
  simp [profileMap]

lemma eval_profileMap (h b : Polynomial ℝ) (q : Polys ℝ 2) (t : ℝ) :
    (profileMap h b q).eval t = MvPolynomial.eval ![h.eval t, b.eval t] q := by
  have h1 : Polynomial.aeval t (profileMap h b q) =
      MvPolynomial.aeval ![h.eval t, b.eval t] q := by
    rw [profileMap, ← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  simpa [Polynomial.aeval_def, MvPolynomial.aeval_def] using h1

/-- Equivalence between univariate polynomials and 1-variable MvPolynomials over R. -/
noncomputable def polyEquivFin1 : Polynomial ℝ ≃ₐ[ℝ] Polys ℝ 1 :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (MvPolynomial.aeval ![Polynomial.X])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp)
    (by
      apply Polynomial.algHom_ext
      simp)

lemma polyEquivFin1_apply (g : Polynomial ℝ) :
    polyEquivFin1 g = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) g := rfl

lemma polyEquivFin1_symm_X0 :
    polyEquivFin1.symm (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
  simp [polyEquivFin1]

lemma polyEquivFin1_symm_comp_profile (h b : Polynomial ℝ) (q : Polys ℝ 2) :
    polyEquivFin1.symm
      (MvPolynomial.aeval
        ![Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) h,
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) b] q) =
      profileMap h b q := by
  change (polyEquivFin1.symm.toAlgHom.comp
    (MvPolynomial.aeval
      ![Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) h,
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) b])) q = profileMap h b q
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [profileMap, ← polyEquivFin1_apply]
  · simp [profileMap, ← polyEquivFin1_apply]

/-- Translate ProperParametrizes on Polys R 1 into profileMap kernel and inverse witness. -/
lemma extract_profile_data {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hprop : ProperParametrizes F
      ![Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) h,
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) b]) :
    (∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q) ∧
      ∃ N D : Polys ℝ 2,
        profileMap h b D ≠ 0 ∧
        profileMap h b N = Polynomial.X * profileMap h b D := by
  refine ⟨?_, ?_⟩
  · intro q
    have hq := hprop.1 q
    rw [← hq, ← polyEquivFin1_symm_comp_profile h b q]
    exact polyEquivFin1.symm.map_eq_zero_iff
  · rcases hprop.2 0 with ⟨N, D, hD, hN⟩
    refine ⟨N, D, ?_, ?_⟩
    · intro h0
      apply hD
      rw [← polyEquivFin1_symm_comp_profile h b D] at h0
      exact polyEquivFin1.symm.map_eq_zero_iff.mp h0
    · have h1 := congrArg polyEquivFin1.symm hN
      rw [polyEquivFin1_symm_comp_profile, map_mul, polyEquivFin1_symm_X0,
        polyEquivFin1_symm_comp_profile] at h1
      exact h1

/-- Homogenized evaluation of a univariate polynomial at N / D of degree bound m. -/
noncomputable def homogEval (g : Polynomial ℝ) (N D : Polys ℝ 2) (m : ℕ) : Polys ℝ 2 :=
  ∑ k ∈ Finset.range (m + 1), MvPolynomial.C (g.coeff k) * N ^ k * D ^ (m - k)

lemma profileMap_homogEval {h b : Polynomial ℝ} {N D : Polys ℝ 2}
    (hND : profileMap h b N = Polynomial.X * profileMap h b D)
    (g : Polynomial ℝ) {m : ℕ} (hm : g.natDegree ≤ m) :
    profileMap h b (homogEval g N D m) = g * (profileMap h b D) ^ m := by
  rw [homogEval, map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      profileMap h b (MvPolynomial.C (g.coeff k) * N ^ k * D ^ (m - k)) =
        (Polynomial.C (g.coeff k) * Polynomial.X ^ k) * (profileMap h b D) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hND, mul_pow]
    have hC : profileMap h b (MvPolynomial.C (g.coeff k)) = Polynomial.C (g.coeff k) := by
      simp [profileMap]
    rw [hC]
    have hpow : (profileMap h b D) ^ k * (profileMap h b D) ^ (m - k) = (profileMap h b D) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    calc
      Polynomial.C (g.coeff k) * (Polynomial.X ^ k * (profileMap h b D) ^ k) *
          (profileMap h b D) ^ (m - k)
          = Polynomial.C (g.coeff k) * Polynomial.X ^ k *
              ((profileMap h b D) ^ k * (profileMap h b D) ^ (m - k)) := by ring
      _ = (Polynomial.C (g.coeff k) * Polynomial.X ^ k) * (profileMap h b D) ^ m := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  exact (Polynomial.as_sum_range_C_mul_X_pow' g (n := m + 1) (Nat.lt_succ_of_le hm)).symm

lemma dvd_homogEval_h {F : Polys ℝ 2} {h b : Polynomial ℝ} {N D : Polys ℝ 2}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hND : profileMap h b N = Polynomial.X * profileMap h b D)
    {m : ℕ} (hm : h.natDegree ≤ m) :
    F ∣ homogEval h N D m - MvPolynomial.X 0 * D ^ m := by
  rw [← hker, map_sub, map_mul, map_pow, profileMap_X0, profileMap_homogEval hND h hm, sub_self]

lemma dvd_homogEval_b {F : Polys ℝ 2} {h b : Polynomial ℝ} {N D : Polys ℝ 2}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hND : profileMap h b N = Polynomial.X * profileMap h b D)
    {m : ℕ} (hm : b.natDegree ≤ m) :
    F ∣ homogEval b N D m - MvPolynomial.X 1 * D ^ m := by
  rw [← hker, map_sub, map_mul, map_pow, profileMap_X1, profileMap_homogEval hND b hm, sub_self]

lemma map_homogEval_field {L : Type*} [Field L] [Algebra ℝ L]
    (ev : Polys ℝ 2 →ₐ[ℝ] L) (g : Polynomial ℝ) {m : ℕ} (hm : g.natDegree ≤ m)
    {N D : Polys ℝ 2} (hD : ev D ≠ 0) :
    ev (homogEval g N D m) = Polynomial.aeval (ev N / ev D) g * (ev D) ^ m := by
  rw [homogEval, map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ev (MvPolynomial.C (g.coeff k) * N ^ k * D ^ (m - k)) =
        (algebraMap ℝ L (g.coeff k) * (ev N / ev D) ^ k) * (ev D) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    have hdiv : (ev N / ev D) ^ k * (ev D) ^ m = (ev N) ^ k * (ev D) ^ (m - k) := by
      rw [div_pow]
      have hpow : (ev D) ^ m = (ev D) ^ k * (ev D) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hD)]
    calc
      algebraMap ℝ L (g.coeff k) * ev N ^ k * ev D ^ (m - k)
          = algebraMap ℝ L (g.coeff k) * (ev N ^ k * ev D ^ (m - k)) := by ring
      _ = algebraMap ℝ L (g.coeff k) * ((ev N / ev D) ^ k * ev D ^ m) := by rw [← hdiv]
      _ = (algebraMap ℝ L (g.coeff k) * (ev N / ev D) ^ k) * ev D ^ m := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' g (n := m + 1) (Nat.lt_succ_of_le hm)]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [Polynomial.aeval_C, Polynomial.aeval_X]

/-- View Polys R 3 as Polynomial (Polys R 2) with z = X 2 as the outer variable. -/
def cycle3 : Fin 3 ≃ Fin 3 where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

noncomputable def toPolyZ : Polys ℝ 3 ≃ₐ[ℝ] Polynomial (Polys ℝ 2) :=
  (MvPolynomial.renameEquiv ℝ cycle3).trans (MvPolynomial.finSuccEquiv ℝ 2)

lemma toPolyZ_X0 : toPolyZ (MvPolynomial.X (0 : Fin 3)) = Polynomial.C (MvPolynomial.X 0) := by
  simp [toPolyZ, cycle3]
  exact MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := 0)

lemma toPolyZ_X1 : toPolyZ (MvPolynomial.X (1 : Fin 3)) = Polynomial.C (MvPolynomial.X 1) := by
  simp [toPolyZ, cycle3]
  exact MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 2) (j := 1)

lemma toPolyZ_X2 : toPolyZ (MvPolynomial.X (2 : Fin 3)) = Polynomial.X := by
  simp [toPolyZ, cycle3]
  exact MvPolynomial.finSuccEquiv_X_zero (R := ℝ) (n := 2)

/-- Normal form ring A[y][x]/(x^2 + y^2 - U) as a QuadraticAlgebra over A[y]. -/
abbrev RotBase := Polynomial (Polys ℝ 2)

noncomputable def rotParam : RotBase :=
  Polynomial.C (MvPolynomial.X (0 : Fin 2)) - Polynomial.X ^ 2

abbrev RotAlg := QuadraticAlgebra RotBase rotParam 0

noncomputable def baseToB : RotBase →+* Polys ℝ 3 :=
  Polynomial.eval₂RingHom rho.toRingHom (MvPolynomial.X (1 : Fin 3))

lemma baseToB_C (F : Polys ℝ 2) : baseToB (Polynomial.C F) = rho F := by
  simp [baseToB]

lemma baseToB_X : baseToB Polynomial.X = MvPolynomial.X (1 : Fin 3) := by
  simp [baseToB]

lemma baseToB_rotParam : baseToB rotParam = (MvPolynomial.X (0 : Fin 3)) ^ 2 := by
  rw [rotParam, map_sub, baseToB_C, map_pow, baseToB_X, rho_X0]
  ring

noncomputable def rotFrom : RotAlg →+* Polys ℝ 3 where
  toFun q := baseToB q.re + MvPolynomial.X (0 : Fin 3) * baseToB q.im
  map_one' := by
    change baseToB 1 + MvPolynomial.X (0 : Fin 3) * baseToB 0 = 1
    simp
  map_mul' p q := by
    change baseToB (p.re * q.re + rotParam * p.im * q.im) +
        MvPolynomial.X (0 : Fin 3) * baseToB (p.re * q.im + p.im * q.re + 0 * p.im * q.im) =
      (baseToB p.re + MvPolynomial.X (0 : Fin 3) * baseToB p.im) *
        (baseToB q.re + MvPolynomial.X (0 : Fin 3) * baseToB q.im)
    simp only [zero_mul, add_zero, map_add, map_mul, baseToB_rotParam]
    ring
  map_zero' := by
    change baseToB 0 + MvPolynomial.X (0 : Fin 3) * baseToB 0 = 0
    simp
  map_add' p q := by
    change baseToB (p.re + q.re) + MvPolynomial.X (0 : Fin 3) * baseToB (p.im + q.im) =
      (baseToB p.re + MvPolynomial.X (0 : Fin 3) * baseToB p.im) +
        (baseToB q.re + MvPolynomial.X (0 : Fin 3) * baseToB q.im)
    simp only [map_add]
    ring

noncomputable def rotAlgC : RotBase →+* RotAlg :=
  algebraMap RotBase RotAlg

lemma rotAlgC_re (f : RotBase) : (rotAlgC f).re = f := rfl

lemma rotAlgC_im (f : RotBase) : (rotAlgC f).im = 0 := rfl

lemma omega_re_eq : (QuadraticAlgebra.omega : RotAlg).re = 0 := rfl

lemma omega_im_eq : (QuadraticAlgebra.omega : RotAlg).im = 1 := rfl

noncomputable def rotTo : Polys ℝ 3 →+* RotAlg :=
  MvPolynomial.eval₂Hom
    (rotAlgC.comp (Polynomial.C.comp MvPolynomial.C))
    ![QuadraticAlgebra.omega,
      rotAlgC Polynomial.X,
      rotAlgC (Polynomial.C (MvPolynomial.X (1 : Fin 2)))]

lemma rotTo_C (r : ℝ) :
    rotTo (MvPolynomial.C r) = rotAlgC (Polynomial.C (MvPolynomial.C r)) := by
  simp [rotTo]

lemma rotTo_X0 : rotTo (MvPolynomial.X (0 : Fin 3)) = QuadraticAlgebra.omega := by
  simp [rotTo]

lemma rotTo_X1 : rotTo (MvPolynomial.X (1 : Fin 3)) = rotAlgC Polynomial.X := by
  simp [rotTo]

lemma rotTo_X2 :
    rotTo (MvPolynomial.X (2 : Fin 3)) =
      rotAlgC (Polynomial.C (MvPolynomial.X (1 : Fin 2))) := by
  simp [rotTo]

lemma rotTo_rho (F : Polys ℝ 2) : rotTo (rho F) = rotAlgC (Polynomial.C F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      exact rotTo_C r
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq, ← map_add, ← map_add]
  | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i
      · change rotAlgC (Polynomial.C p) * rotTo (rho (MvPolynomial.X (0 : Fin 2))) =
          rotAlgC (Polynomial.C (p * MvPolynomial.X (0 : Fin 2)))
        rw [rho_X0, map_add, map_pow, map_pow, rotTo_X0, rotTo_X1]
        have homega : (QuadraticAlgebra.omega : RotAlg) ^ 2 = rotAlgC rotParam := by
          rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add]
          apply QuadraticAlgebra.ext
          · change rotParam * 1 + 0 * 0 = rotParam
            ring
          · change rotParam * 0 + 0 * 1 = 0
            ring
        rw [homega, ← map_pow, ← map_add]
        have hparam : rotParam + Polynomial.X ^ 2 = Polynomial.C (MvPolynomial.X (0 : Fin 2)) := by
          simp [rotParam]
        rw [hparam, ← map_mul, ← map_mul]
      · change rotAlgC (Polynomial.C p) * rotTo (rho (MvPolynomial.X (1 : Fin 2))) =
          rotAlgC (Polynomial.C (p * MvPolynomial.X (1 : Fin 2)))
        rw [rho_X1, rotTo_X2, ← map_mul, ← map_mul]

lemma rotTo_baseToB (f : RotBase) : rotTo (baseToB f) = rotAlgC f := by
  induction f using Polynomial.induction_on with
  | C F => rw [baseToB_C, rotTo_rho]
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add]
  | monomial n F _ =>
      rw [map_mul, map_pow, baseToB_C, baseToB_X,
        map_mul, map_pow, rotTo_rho, rotTo_X1, ← map_pow, ← map_mul]

lemma rotFrom_apply (q : RotAlg) :
    rotFrom q = baseToB q.re + MvPolynomial.X (0 : Fin 3) * baseToB q.im := rfl

lemma rotFrom_rotTo (p : Polys ℝ 3) : rotFrom (rotTo p) = p := by
  change (rotFrom.comp rotTo) p = (RingHom.id (Polys ℝ 3)) p
  congr 1
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change rotFrom (rotTo (MvPolynomial.C r)) = MvPolynomial.C r
    rw [rotTo_C, rotFrom_apply, rotAlgC_re, rotAlgC_im, baseToB_C, map_zero, mul_zero, add_zero]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  · intro i
    fin_cases i
    · change rotFrom (rotTo (MvPolynomial.X (0 : Fin 3))) = MvPolynomial.X 0
      rw [rotTo_X0, rotFrom_apply, omega_re_eq, omega_im_eq, map_zero, map_one, zero_add, mul_one]
    · change rotFrom (rotTo (MvPolynomial.X (1 : Fin 3))) = MvPolynomial.X 1
      rw [rotTo_X1, rotFrom_apply, rotAlgC_re, rotAlgC_im, baseToB_X, map_zero, mul_zero, add_zero]
    · change rotFrom (rotTo (MvPolynomial.X (2 : Fin 3))) = MvPolynomial.X 2
      rw [rotTo_X2, rotFrom_apply, rotAlgC_re, rotAlgC_im, baseToB_C, rho_X1, map_zero, mul_zero,
        add_zero]

lemma rotTo_rotFrom (q : RotAlg) : rotTo (rotFrom q) = q := by
  rw [rotFrom_apply, map_add, map_mul, rotTo_baseToB, rotTo_X0, rotTo_baseToB]
  have hre : (rotAlgC q.re + QuadraticAlgebra.omega * rotAlgC q.im).re = q.re := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      rotAlgC_re, rotAlgC_im, omega_re_eq, omega_im_eq, mul_zero, zero_mul, add_zero]
  have him : (rotAlgC q.re + QuadraticAlgebra.omega * rotAlgC q.im).im = q.im := by
    simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      rotAlgC_re, rotAlgC_im, omega_re_eq, omega_im_eq, mul_zero, zero_mul, one_mul,
      zero_add, add_zero]
  exact QuadraticAlgebra.ext hre him

noncomputable def rotEquiv : Polys ℝ 3 ≃+* RotAlg where
  toFun := rotTo
  invFun := rotFrom
  left_inv := rotFrom_rotTo
  right_inv := rotTo_rotFrom
  map_mul' := rotTo.map_mul
  map_add' := rotTo.map_add

lemma rotEquiv_apply (q : Polys ℝ 3) : rotEquiv q = rotTo q := rfl

lemma rotEquiv_symm_apply (q : RotAlg) :
    rotEquiv.symm q = baseToB q.re + MvPolynomial.X (0 : Fin 3) * baseToB q.im := rfl

lemma rotEquiv_rho (F : Polys ℝ 2) :
    rotEquiv (rho F) = rotAlgC (Polynomial.C F) :=
  rotTo_rho F

lemma eval_baseToB (x y z : ℝ) (f : RotBase) :
    MvPolynomial.eval ![x, y, z] (baseToB f) =
      (f.map (MvPolynomial.eval ![x ^ 2 + y ^ 2, z])).eval y := by
  induction f using Polynomial.induction_on with
  | C F =>
      rw [baseToB_C, eval_rho, Polynomial.map_C, Polynomial.eval_C]
      simp
  | add p q hp hq =>
      simp [hp, hq]
  | monomial n F _ =>
      simp [baseToB_C, baseToB_X, eval_rho]

lemma eval_eq_rotEquiv (x y z : ℝ) (q : Polys ℝ 3) :
    MvPolynomial.eval ![x, y, z] q =
      ((rotEquiv q).re.map (MvPolynomial.eval ![x ^ 2 + y ^ 2, z])).eval y +
        x * ((rotEquiv q).im.map (MvPolynomial.eval ![x ^ 2 + y ^ 2, z])).eval y := by
  have hq : q = rotEquiv.symm (rotEquiv q) := (rotEquiv.symm_apply_apply q).symm
  conv_lhs => rw [hq]
  rw [rotEquiv_symm_apply, map_add, map_mul, eval_baseToB, eval_baseToB]
  simp

lemma surfaceEquation_dvd_iff_rotEquiv (F : Polys ℝ 2) (q : Polys ℝ 3) :
    surfaceEquation F ∣ q ↔
      (∀ j : ℕ, F ∣ (rotEquiv q).re.coeff j) ∧ (∀ j : ℕ, F ∣ (rotEquiv q).im.coeff j) := by
  rw [← rho_apply]
  have hdvd : rho F ∣ q ↔ rotEquiv (rho F) ∣ rotEquiv q :=
    (map_dvd_iff rotEquiv).symm
  rw [hdvd, rotEquiv_rho]
  constructor
  · rintro ⟨w, hw⟩
    have hre : (rotEquiv q).re = Polynomial.C F * w.re := by
      simpa [rotAlgC] using congrArg QuadraticAlgebra.re hw
    have him : (rotEquiv q).im = Polynomial.C F * w.im := by
      simpa [rotAlgC] using congrArg QuadraticAlgebra.im hw
    constructor <;> intro j
    · rw [hre, Polynomial.coeff_C_mul]
      exact dvd_mul_right F _
    · rw [him, Polynomial.coeff_C_mul]
      exact dvd_mul_right F _
  · rintro ⟨hre, him⟩
    have hre' : Polynomial.C F ∣ (rotEquiv q).re := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      exact hre
    have him' : Polynomial.C F ∣ (rotEquiv q).im := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      exact him
    rcases hre' with ⟨u, hu⟩
    rcases him' with ⟨v, hv⟩
    refine ⟨⟨u, v⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simpa [rotAlgC] using hu
    · simpa [rotAlgC] using hv

lemma surfaceEquation_dvd_rho_iff (F D : Polys ℝ 2) :
    surfaceEquation F ∣ rho D ↔ F ∣ D := by
  rw [surfaceEquation_dvd_iff_rotEquiv, rotEquiv_rho]
  constructor
  · rintro ⟨hre, _⟩
    simpa [rotAlgC] using hre 0
  · intro hFD
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst hj
        rw [rotAlgC_re, Polynomial.coeff_C_zero]
        exact hFD
      · rw [rotAlgC_re, Polynomial.coeff_C, if_neg hj]
        exact dvd_zero F
    · intro j
      rw [rotAlgC_im, Polynomial.coeff_zero]
      exact dvd_zero F

lemma rho_injective : Function.Injective rho := by
  intro p q hpq
  have h1 := congrArg rotEquiv hpq
  rw [rotEquiv_rho, rotEquiv_rho] at h1
  have h2 := congrArg (fun w : RotAlg => w.re.coeff 0) h1
  simpa [rotAlgC] using h2

end BizzarriRev

/- ========== Part1_BasicAlgebra.lean ========== -/

namespace BizzarriRev.Part1

open OMA.S_arxiv_2501_11976 BizzarriRev
open MvPolynomial

private theorem prime_of_kernel {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (φ : A →+* B) {p : A} (hp : p ≠ 0) (hk : ∀ q, φ q = 0 ↔ p ∣ q) : Prime p := by
  refine ⟨hp, ?_, ?_⟩
  · intro hu
    exact one_ne_zero (α := B) (by simpa using (hk 1).2 (isUnit_iff_dvd_one.mp hu))
  · intro a b hab
    rw [← hk, map_mul, mul_eq_zero] at hab
    exact hab.imp (hk a).1 (hk b).1

theorem profile_prime {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q) :
    Prime F := by
  apply prime_of_kernel (profileMap h b).toRingHom _ hker
  intro hF
  have ha : AlgebraicIndependent ℝ (![h, b] : Fin 2 → Polynomial ℝ) := by
    apply algebraicIndependent_iff.mpr
    intro q hq
    simpa [hF] using (hker q).1 hq
  have hd := ha.cardinalMk_le_trdeg
  rw [Polynomial.trdeg_of_isDomain] at hd
  norm_num at hd

private theorem descend_dvd (f g : Polys ℝ 3)
    (hd : MvPolynomial.map (algebraMap ℝ ℂ) f ∣ MvPolynomial.map (algebraMap ℝ ℂ) g) :
    f ∣ g := by
  classical
  obtain ⟨w, hw⟩ := hd
  refine ⟨AddMonoidAlgebra.map Complex.reAddGroupHom w, ?_⟩
  ext d
  have he := congrArg (fun p : Polys ℂ 3 => (coeff d p).re) hw
  have hc (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl
  simpa [coeff_mul, coeff_map, Complex.mul_re, hc] using he

theorem surface_prime {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) :
    Prime (surfaceEquation F) := by
  have hs : surfaceEquation F ≠ 0 := by
    intro hh
    exact (profile_prime hker).ne_zero (rho_injective (hh.trans (map_zero rho).symm))
  let μ := MvPolynomial.map (σ := Fin 3) (algebraMap ℝ ℂ)
  obtain ⟨P, hP⟩ := hC
  have hi : Function.Injective μ := MvPolynomial.map_injective _ Complex.ofReal_injective
  have hp := prime_of_kernel (MvPolynomial.aeval (R := ℂ) P).toRingHom (p := μ (surfaceEquation F))
    (fun hh => hs (hi (hh.trans (map_zero μ).symm))) hP
  refine ⟨hs, fun hu => hp.not_isUnit (hu.map μ), ?_⟩
  intro a b hab
  have hd := map_dvd μ hab
  rw [map_mul] at hd
  exact (hp.dvd_or_dvd hd).imp (descend_dvd _ _) (descend_dvd _ _)

private theorem radius_dvd_both {F : Polys ℝ 2} {h b : Polynomial ℝ} {c : ℝ}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hc : h = Polynomial.C c) :
    Associated F ((X 0 : Polys ℝ 2) - C c) := by
  have hd : F ∣ (X 0 : Polys ℝ 2) - C c := (hker _).1 (by simp [profileMap, hc])
  refine (profile_prime hker).irreducible.associated_of_dvd ?_ hd
  let e := finSuccEquiv ℝ 1
  apply (MulEquiv.irreducible_iff e.toMulEquiv).mp
  change Irreducible (e (_ - _))
  rw [map_sub]
  change Irreducible (finSuccEquiv ℝ 1 (X 0) - e (algebraMap ℝ _ c))
  rw [finSuccEquiv_X_zero, AlgEquiv.commutes]
  exact Polynomial.irreducible_X_sub_C _

private theorem factor_constant (L M : Polys ℂ 2) (c : ℂ)
    (he : L ^ 2 + M ^ 2 = C c) :
    ∃ k w : ℂ, L + C k * M = C w := by
  have hi : (C Complex.I : Polys ℂ 2) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hprod : (L + C Complex.I * M) * (L + C (-Complex.I) * M) = C c := by
    rw [map_neg, ← he]
    linear_combination -M ^ 2 * hi
  by_cases hc : c = 0
  · rw [hc, map_zero, mul_eq_zero] at hprod
    rcases hprod with hl | hr
    · exact ⟨_, 0, hl.trans (map_zero C).symm⟩
    · exact ⟨_, 0, hr.trans (map_zero C).symm⟩
  · have hu : IsUnit ((L + C Complex.I * M) * (L + C (-Complex.I) * M)) :=
      hprod ▸ (isUnit_iff_ne_zero.mpr hc).map C
    obtain ⟨w, _, hw⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_mul_isUnit_left hu)
    exact ⟨_, w, hw⟩

theorem h_pos_natDegree {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) :
    1 ≤ h.natDegree := by
  by_contra! hsmall
  let c := h.coeff 0
  have hass := radius_dvd_both hker (Polynomial.eq_C_of_natDegree_eq_zero (by omega))
  let μ := MvPolynomial.map (σ := Fin 3) (algebraMap ℝ ℂ)
  let Q : Polys ℂ 3 := X 0 ^ 2 + X 1 ^ 2 - C (c : ℂ)
  have heq : μ (rho ((X 0 : Polys ℝ 2) - C c)) = Q := by
    simp [μ, Q, rho]
  have ha : Associated (μ (surfaceEquation F)) Q := by
    rw [← heq, ← rho_apply]
    exact (hass.map rho.toRingHom).map μ
  obtain ⟨P, hP⟩ := hC
  have hPQ : aeval P Q = 0 := (hP Q).2 ha.dvd
  have he : P 0 ^ 2 + P 1 ^ 2 = C (c : ℂ) := by
    simpa [Q, sub_eq_zero] using hPQ
  obtain ⟨k, w, hw⟩ := factor_constant _ _ _ he
  let D : Polys ℂ 3 := X 0 + C k * X 1 - C w
  have hd : Q ∣ D := ha.symm.dvd.trans ((hP D).1 (by simpa [D, sub_eq_zero] using hw))
  let ev := MvPolynomial.aeval (R := ℂ) (![Polynomial.X, 0, 0] : Fin 3 → Polynomial ℂ)
  have hdiv := map_dvd ev hd
  have hd' : Polynomial.X ^ 2 - Polynomial.C (c : ℂ) ∣ Polynomial.X - Polynomial.C w := by
    simpa [ev, Q, D] using hdiv
  have hn := Polynomial.natDegree_le_of_dvd hd' (Polynomial.X_sub_C_ne_zero w)
  simp at hn

private theorem radius_slice (F : Polys ℝ 2) :
    toPolyZ (rho (Polynomial.aeval (X (0 : Fin 2) : Polys ℝ 2)
      (profileMap Polynomial.X 0 F))) = Polynomial.C ((toPolyZ (rho F)).eval 0) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have ht (s : ℝ) : toPolyZ (C s) = Polynomial.C (C s) := toPolyZ.commutes s
    simp [profileMap, rho, ht]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    apply congrArg (fun t => Polynomial.C ((toPolyZ (rho p)).eval 0) * t)
    fin_cases i
    · simp [profileMap_X0, rho_X0, toPolyZ_X0, toPolyZ_X1]
    · simp [profileMap_X1, rho_X1, toPolyZ_X2]

theorem surface_pos_z_natDegree {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hker : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hC : ∃ P : Fin 3 → Polys ℂ 2,
      Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) :
    1 ≤ (toPolyZ (surfaceEquation F)).natDegree := by
  have hh := h_pos_natDegree hker hC
  by_contra! hsmall
  let f := profileMap Polynomial.X 0 F
  have he : F = Polynomial.aeval (X (0 : Fin 2) : Polys ℝ 2) f := by
    apply rho_injective
    apply toPolyZ.injective
    rw [show f = profileMap Polynomial.X 0 F from rfl, radius_slice, ← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_natDegree_eq_zero (by change (toPolyZ (surfaceEquation F)).natDegree = 0; omega)
  have hz := (hker F).2 (dvd_refl F)
  conv at hz => arg 1; rw [he]
  change ((profileMap h b).comp (Polynomial.aeval (X (0 : Fin 2) : Polys ℝ 2))) f = 0 at hz
  rw [← Polynomial.aeval_algHom, profileMap_X0, ← Polynomial.comp_eq_aeval] at hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with hf | ⟨_, hc⟩
  · exact (profile_prime hker).ne_zero (by simpa [hf] using he)
  · have := congrArg Polynomial.natDegree hc
    simp at this
    omega

end BizzarriRev.Part1

/- ========== Part2_Forward.lean ========== -/

namespace BizzarriRev.Part2

open OMA.S_arxiv_2501_11976 BizzarriRev MvPolynomial

private lemma eval_subst {m n : ℕ} (w : Fin m → ℝ) (P : Fin n → Polys ℝ m)
    (q : Polys ℝ n) :
    eval w (aeval P q) = eval (fun i => eval w (P i)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, eval_X, aeval_X, hp]

private lemma exists_good_deriv {S : Polys ℝ 3} (h : Irreducible S) :
    ∃ i, ¬ S ∣ pderiv i S := by
  classical
  have hn : S ≠ C (S.coeff 0) := by
    intro he
    have hc : S.coeff 0 ≠ 0 := by
      intro hz
      exact h.ne_zero (by simpa [hz] using he)
    exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)
  obtain ⟨d, hd, hc⟩ : ∃ d ≠ 0, S.coeff d ≠ 0 := by
    by_contra! hh
    apply hn
    ext d
    by_cases hd : d = 0 <;> simp [coeff_C, hd, Ne.symm, hh]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! he
    exact hd (Finsupp.ext he)
  have he := Finsupp.sub_add_single_one_cancel hi
  have hnz : pderiv i S ≠ 0 := by
    intro hz
    have ha := coeff_pderiv (i := i) S (d - Finsupp.single i 1)
    rw [hz, coeff_zero, he] at ha
    exact (mul_ne_zero hc (by positivity)) ha.symm
  have hdle := degreeOf_le_iff.mp (le_refl (S.degreeOf i)) d (mem_support_iff.mpr hc)
  have hl : (pderiv i S).degreeOf i < S.degreeOf i := by
    apply (degreeOf_lt_iff (by omega)).2
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hg := degreeOf_le_iff.mp (le_refl (S.degreeOf i)) _
      (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    simpa using hg
  refine ⟨i, ?_⟩
  rintro ⟨g, hg⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp_all
  rw [hg, degreeOf_mul_eq h.ne_zero hg0] at hl
  omega

theorem forward_hasRealSurfacePoint {F : Polys ℝ 2}
    (hS_irr : Irreducible (surfaceEquation F))
    {P : Fin 3 → Polys ℝ 2}
    (hP : ProperParametrizes (surfaceEquation F) P) :
    HasRealSurfacePoint (surfaceEquation F) := by
  obtain ⟨i, hi⟩ := exists_good_deriv hS_irr
  have hn := mt (hP.1 _).mp hi
  obtain ⟨w, hw⟩ : ∃ w, eval w (aeval P (pderiv i (surfaceEquation F))) ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext fun w => by simpa only [map_zero] using hz w)
  refine ⟨_, ?_, i, (eval_subst w P _ ▸ hw)⟩
  rw [← eval_subst, (hP.1 _).2 (dvd_refl _), map_zero]

private lemma inverse_chart {S : Polys ℝ 3} {P : Fin 3 → Polys ℝ 2}
    (hp : ProperParametrizes S P) :
    ∃ e : Polys ℝ 3, ¬ S ∣ e ∧ ∀ s : Fin 3 → ℝ, eval s S = 0 → eval s e ≠ 0 →
      ∃ w : Fin 2 → ℝ, ∀ k, eval w (P k) = s k := by
  classical
  choose n d hd hn using hp.2
  let e := d 0 * d 1
  let m : Fin 2 → Polys ℝ 3 := ![n 0 * d 1, n 1 * d 0]
  have hE : aeval P e ≠ 0 := by simpa [e] using mul_ne_zero (hd 0) (hd 1)
  have hM (i) : aeval P (m i) = X i * aeval P e := by
    fin_cases i
    · change aeval P (n 0 * d 1) = X 0 * aeval P (d 0 * d 1)
      rw [map_mul, map_mul, hn]; ring
    · change aeval P (n 1 * d 0) = X 1 * aeval P (d 0 * d 1)
      rw [map_mul, map_mul, hn]; ring
  refine ⟨e, mt (hp.1 _).2 hE, ?_⟩
  intro s hs hes
  let w := fun i => eval s (m i) / eval s e
  have clear (f : Polys ℝ 2) : ∃ l : ℕ, ∃ g : Polys ℝ 3,
      aeval P g = f * aeval P e ^ l ∧ eval s g = eval w f * eval s e ^ l := by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, C c, by simp, by simp⟩
    | add f₁ f₂ h₁ h₂ =>
      obtain ⟨l, g, hg, gs⟩ := h₁
      obtain ⟨j, v, hv, vs⟩ := h₂
      exact ⟨l+j, g * e^j + v * e^l, by simp only [map_add, map_mul, map_pow, hg, hv, pow_add]; ring,
        by simp [gs, vs, pow_add]; ring⟩
    | mul_X f i hf =>
      obtain ⟨l, g, hg, gs⟩ := hf
      refine ⟨l+1, g * m i, by simp only [map_mul, hg, hM, pow_succ]; ring, ?_⟩
      simp [gs, w, pow_succ]
      field_simp
  refine ⟨w, fun k => ?_⟩
  obtain ⟨l, g, hg, gs⟩ := clear (P k)
  have hh : S ∣ g - X k * e^l := (hp.1 _).1 (by rw [map_sub, map_mul, map_pow, aeval_X, hg, sub_self])
  have hz := map_dvd (eval s) hh
  rw [hs, zero_dvd_iff, map_sub, map_mul, map_pow, eval_X, gs, sub_eq_zero] at hz
  exact mul_right_cancel₀ (pow_ne_zero _ hes) hz


private lemma recover_parameter {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hk : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    {N D : Polys ℝ 2} (hd : profileMap h b D ≠ 0)
    (hn : profileMap h b N = Polynomial.X * profileMap h b D)
    (hh : 1 ≤ h.natDegree) {P : Fin 3 → Polys ℝ 2}
    (hp : ProperParametrizes (surfaceEquation F) P) :
    ∃ T : Polys ℝ 2, T * aeval P (rho D) = aeval P (rho N) ∧
      Polynomial.aeval T h = P 0 ^ 2 + P 1 ^ 2 := by
  let R := Polys ℝ 2
  let K := FractionRing R
  let f : R →ₐ[ℝ] K := IsScalarTower.toAlgHom ℝ R K
  let g := (aeval P).comp rho
  let ev := f.comp g
  have inj : Function.Injective f := IsFractionRing.injective R K
  have hD : ev D ≠ 0 := by
    change f (aeval P (rho D)) ≠ 0
    rw [show (0 : K) = f 0 from (map_zero f).symm]
    apply inj.ne
    exact mt (fun hz => (hk D).2 ((surfaceEquation_dvd_rho_iff _ _).1 ((hp.1 _).1 hz))) hd
  let z := ev N / ev D
  let u := P 0 ^ 2 + P 1 ^ 2
  have hu : ev (X 0) = f u := by simp [ev, g, rho_X0, u]
  have hF : ev F = 0 := by
    change f (aeval P (surfaceEquation F)) = 0
    rw [(hp.1 _).2 (dvd_refl _), map_zero]
  have hv := map_dvd ev (dvd_homogEval_h hk hn (le_refl _))
  rw [hF, zero_dvd_iff, map_sub, map_mul, map_pow, sub_eq_zero,
    map_homogEval_field ev h (le_refl _) hD, hu] at hv
  have hz : Polynomial.aeval z h = f u := mul_right_cancel₀ (pow_ne_zero _ hD) hv
  have h0 : h ≠ 0 := by rintro rfl; simp at hh
  let v := h * Polynomial.C h.leadingCoeff⁻¹
  have hm : v.Monic := Polynomial.monic_mul_leadingCoeff_inv h0
  have hdeg : 0 < v.natDegree := by
    simpa [v, Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h0))] using (show 0 < h.natDegree by omega)
  let A := algebraMap ℝ R
  have hvdeg : 0 < (v.map A).degree := Polynomial.natDegree_pos_iff_degree_pos.1
    (by simpa [(hm.natDegree_map A)] using hdeg)
  have heval : Polynomial.aeval z (v.map A) = Polynomial.aeval z v :=
    (Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ R K).symm v z).symm
  have hint : IsIntegral R z := by
    refine ⟨v.map A - Polynomial.C (u * A h.leadingCoeff⁻¹),
      (hm.map A).sub_of_left (Polynomial.degree_C_le.trans_lt hvdeg), ?_⟩
    change Polynomial.aeval z (v.map A - Polynomial.C (u * A h.leadingCoeff⁻¹)) = 0
    rw [map_sub, heval, Polynomial.aeval_C]
    change Polynomial.aeval z (h * Polynomial.C _) - f (u * A _) = 0
    rw [map_mul, Polynomial.aeval_C, hz, map_mul, f.commutes, sub_self]
  obtain ⟨T, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  change f T = z at ht
  refine ⟨T, inj ?_, inj ?_⟩
  · rw [map_mul, ht]
    exact div_mul_cancel₀ _ hD
  · rw [← Polynomial.aeval_algHom_apply, ht, hz]


private lemma circle_detect {u z : ℝ} (hu : 0 < u) (e : Polys ℝ 3)
    (he : ∀ x y : ℝ, x ^ 2 + y ^ 2 = u → eval ![x,y,z] e = 0) :
    ((rotEquiv e).re.map (eval ![u,z])) = 0 ∧
    ((rotEquiv e).im.map (eval ![u,z])) = 0 := by
  let r := Real.sqrt u
  have hr : 0 < r := Real.sqrt_pos.2 hu
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu.le
  have hi := Set.Ioo_infinite (show -r < r by linarith)
  have both (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      ((rotEquiv e).re.map (eval ![u,z])).eval y = 0 ∧
      ((rotEquiv e).im.map (eval ![u,z])).eval y = 0 := by
    have hh := mul_pos (show 0 < r + y by linarith [hy.1]) (sub_pos.mpr hy.2)
    have hpos : 0 < u - y^2 := by nlinarith
    let x := Real.sqrt (u-y^2)
    have hx : 0 < x := Real.sqrt_pos.2 hpos
    have hs : x ^ 2 = u-y^2 := Real.sq_sqrt hpos.le
    have h₁ : x^2 + y^2 = u := by linarith
    have h₂ : (-x)^2 + y^2 = u := by nlinarith
    have ha := he x y h₁
    have hb := he (-x) y h₂
    rw [eval_eq_rotEquiv, h₁] at ha
    rw [eval_eq_rotEquiv, h₂] at hb
    constructor
    · linarith
    · exact (mul_eq_zero.mp (show x * _ = 0 by linarith [ha, hb])).resolve_left hx.ne'
  exact ⟨Polynomial.eq_zero_of_infinite_isRoot _ (hi.mono fun y hy => (both y hy).1),
    Polynomial.eq_zero_of_infinite_isRoot _ (hi.mono fun y hy => (both y hy).2)⟩

private lemma circle_patch {F : Polys ℝ 2} {h b : Polynomial ℝ}
    (hk : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    {e : Polys ℝ 3} (he : ¬ surfaceEquation F ∣ e) :
    ∃ c : Polynomial ℝ, c ≠ 0 ∧ ∀ t, 0 < h.eval t → c.eval t ≠ 0 →
      ∃ x y : ℝ, x^2 + y^2 = h.eval t ∧ eval ![x,y,b.eval t] e ≠ 0 := by
  classical
  rw [surfaceEquation_dvd_iff_rotEquiv] at he
  have aux (q : RotBase) (hq : q = (rotEquiv e).re ∨ q = (rotEquiv e).im)
      (j : ℕ) (hj : ¬ F ∣ q.coeff j) :
      ∃ c : Polynomial ℝ, c ≠ 0 ∧ ∀ t, 0 < h.eval t → c.eval t ≠ 0 →
        ∃ x y : ℝ, x^2 + y^2 = h.eval t ∧ eval ![x,y,b.eval t] e ≠ 0 := by
    refine ⟨profileMap h b (q.coeff j), mt (hk _).1 hj, ?_⟩
    intro t ht hc
    by_contra! hz
    have hh := circle_detect ht e hz
    have hq0 : q.map (eval ![h.eval t,b.eval t]) = 0 := hq.elim
      (fun heq => heq ▸ hh.1) (fun heq => heq ▸ hh.2)
    apply hc
    rw [eval_profileMap, ← Polynomial.coeff_map, hq0, Polynomial.coeff_zero]
  by_cases hre : ∀ j, F ∣ (rotEquiv e).re.coeff j
  · have him : ¬ ∀ j, F ∣ (rotEquiv e).im.coeff j := fun hj => he ⟨hre,hj⟩
    obtain ⟨j,hj⟩ := Classical.not_forall.mp him
    exact aux _ (Or.inr rfl) j hj
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp hre
    exact aux _ (Or.inl rfl) j hj

private lemma attain_profile {F N D T : Polys ℝ 2} {h b : Polynomial ℝ}
    {P : Fin 3 → Polys ℝ 2} (hp : ProperParametrizes (surfaceEquation F) P)
    (hk : ∀ q : Polys ℝ 2, profileMap h b q = 0 ↔ F ∣ q)
    (hd : profileMap h b D ≠ 0) (hn : profileMap h b N = Polynomial.X * profileMap h b D)
    (ht : T * aeval P (rho D) = aeval P (rho N)) :
    ∃ c : Polynomial ℝ, c ≠ 0 ∧ ∀ t, 0 < h.eval t → c.eval t ≠ 0 →
      ∃ w, eval w T = t := by
  obtain ⟨e, he, inverse⟩ := inverse_chart hp
  obtain ⟨c,hc,patch⟩ := circle_patch hk he
  refine ⟨c * profileMap h b D, mul_ne_zero hc hd, ?_⟩
  intro t hpos hgood
  rw [Polynomial.eval_mul] at hgood
  obtain ⟨x,y,hxy,hexy⟩ := patch t hpos (left_ne_zero_of_mul hgood)
  let s := ![x,y,b.eval t]
  have hev (q : Polys ℝ 2) : eval s (rho q) = (profileMap h b q).eval t := by
    rw [eval_rho, eval_profileMap]
    simp [s, hxy]
  have hs : eval s (surfaceEquation F) = 0 := by
    rw [← rho_apply, hev, (hk _).2 (dvd_refl _), Polynomial.eval_zero]
  obtain ⟨w, hw⟩ := inverse s hs hexy
  refine ⟨w, mul_right_cancel₀ (right_ne_zero_of_mul hgood) ?_⟩
  have hh := congrArg (eval w) ht
  simp only [map_mul, eval_subst, funext hw, hev, hn, Polynomial.eval_mul,
    Polynomial.eval_X] at hh
  exact hh


private lemma good_in_interval {c : Polynomial ℝ} (hc : c ≠ 0) {l u : ℝ} (hl : l < u) :
    ∃ t ∈ Set.Ioo l u, c.eval t ≠ 0 := by
  by_contra! hz
  exact hc (c.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hl).mono hz))

open Filter Topology

private lemma signs_near {p a c : Polynomial ℝ} (hsq : Squarefree p)
    (ha : a ≠ 0) (hc : c ≠ 0) {r : ℝ} (hr : p.eval r = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ t, |t-r| < ε ∧ 0 < (p*a^2).eval t ∧ c.eval t ≠ 0) ∧
    (∃ t, |t-r| < ε ∧ (p*a^2).eval t < 0) := by
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqr : q.eval r ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    apply (Polynomial.irreducible_X_sub_C r).not_isUnit
    apply hsq
    exact ⟨v, by rw [hq, hv, mul_assoc]⟩
  have hsign : ∀ᶠ t in 𝓝 r, 0 < q.eval t * q.eval r :=
    (q.continuous.continuousAt.mul continuousAt_const).eventually (lt_mem_nhds
      (show 0 < q.eval r * q.eval r by nlinarith [sq_pos_of_ne_zero hqr]))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 hsign
  let v := min ε δ
  have hv : 0 < v := lt_min hε hδ
  obtain ⟨l,hl,hcl⟩ := good_in_interval (mul_ne_zero ha hc) (show r-v < r by linarith)
  obtain ⟨u,hu,hcu⟩ := good_in_interval (mul_ne_zero ha hc) (show r < r+v by linarith)
  have hlv : |l-r| < v := abs_lt.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have huv : |u-r| < v := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have ql := hd (show l ∈ Metric.ball r δ from
    (Metric.mem_ball).2 (by simpa [Real.dist_eq] using hlv.trans_le (min_le_right ε δ)))
  have qu := hd (show u ∈ Metric.ball r δ from
    (Metric.mem_ball).2 (by simpa [Real.dist_eq] using huv.trans_le (min_le_right ε δ)))
  change 0 < q.eval l * q.eval r at ql
  change 0 < q.eval u * q.eval r at qu
  rw [Polynomial.eval_mul] at hcl hcu
  have al := sq_pos_of_ne_zero (left_ne_zero_of_mul hcl)
  have au := sq_pos_of_ne_zero (left_ne_zero_of_mul hcu)
  have hlε := hlv.trans_le (min_le_left ε δ)
  have huε := huv.trans_le (min_le_left ε δ)
  simp only [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rcases lt_or_gt_of_ne hqr with hneg | hpos
  · have ql' : q.eval l < 0 := neg_of_mul_pos_left ql hneg.le
    have qu' : q.eval u < 0 := neg_of_mul_pos_left qu hneg.le
    exact ⟨⟨l,hlε,mul_pos (mul_pos_of_neg_of_neg (sub_neg.2 hl.2) ql') al,
        right_ne_zero_of_mul hcl⟩,
      ⟨u,huε,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hu.1) qu') au⟩⟩
  · have ql' : 0 < q.eval l := pos_of_mul_pos_left ql hpos.le
    have qu' : 0 < q.eval u := pos_of_mul_pos_left qu hpos.le
    exact ⟨⟨u,huε,mul_pos (mul_pos (sub_pos.2 hu.1) qu') au, right_ne_zero_of_mul hcu⟩,
      ⟨l,hlε,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hl.2) ql') al⟩⟩

private lemma bounded_constant (T : Polys ℝ 2) {l u : ℝ}
    (hb : ∀ w, l ≤ eval w T ∧ eval w T ≤ u) (w : Fin 2 → ℝ) :
    eval w T = eval (0 : Fin 2 → ℝ) T := by
  let g : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (w i) * Polynomial.X
  let q := aeval g T
  have hv (t : ℝ) : q.eval t = eval (fun i => w i * t) T := by
    have hh := MvPolynomial.comp_aeval_apply g (Polynomial.aeval t) T
    simpa [q, g, MvPolynomial.aeval_def, Polynomial.aeval_def] using hh
  have hdeg : q.degree ≤ 0 := by
    by_contra! hp
    obtain ⟨t, ht⟩ := ((q.abs_tendsto_atTop hp).eventually_gt_atTop (max (-l) u)).exists
    rw [hv] at ht
    have hh := hb (fun i => w i * t)
    exact ht.not_ge (abs_le.mpr ⟨by linarith [le_max_left (-l) u], hh.2.trans (le_max_right _ _)⟩)
  have hc : q.eval 1 = q.eval 0 := by rw [Polynomial.eq_C_of_degree_le_zero hdeg]; simp
  rw [hv, hv] at hc
  have h₁ : (fun i => w i * 1) = w := by funext i; exact mul_one _
  have h₀ : (fun i => w i * 0) = (0 : Fin 2 → ℝ) := by funext i; exact mul_zero _
  rwa [h₁, h₀] at hc

private lemma root_unique {T : Polys ℝ 2} {p a c : Polynomial ℝ}
    (hs : Squarefree p) (ha : a ≠ 0) (hc : c ≠ 0)
    (hpos : ∀ w, 0 ≤ (p*a^2).eval (eval w T))
    (hatt : ∀ t, 0 < (p*a^2).eval t → c.eval t ≠ 0 → ∃ w, eval w T = t)
    {x y : ℝ} (hx : p.eval x = 0) (hy : p.eval y = 0) (hxy : x < y) : False := by
  let E := Set.range (fun w => eval w T)
  let J := closure E
  have hj : IsPreconnected J := (isPreconnected_range T.continuous_eval).closure
  have hjpos : J ⊆ {t | 0 ≤ (p*a^2).eval t} :=
    closure_minimal (by rintro _ ⟨w,rfl⟩; exact hpos w)
      (isClosed_le continuous_const (p*a^2).continuous)
  have root_mem {r : ℝ} (hr : p.eval r = 0) : r ∈ J := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨t,ht,htp,htc⟩ := (signs_near hs ha hc hr hε).1
    exact ⟨t,hatt t htp htc,by simpa [Real.dist_eq, abs_sub_comm] using ht⟩
  have no_mid {l r u : ℝ} (hl : l ∈ J) (hu : u ∈ J) (hr : p.eval r = 0)
      (hlr : l < r) (hru : r < u) : False := by
    obtain ⟨t,ht,hneg⟩ := (signs_near hs ha hc hr
      (lt_min (sub_pos.mpr hlr) (sub_pos.mpr hru))).2
    have h₁ := (abs_lt.mp (ht.trans_le (min_le_left _ _))).1
    have h₂ := (abs_lt.mp (ht.trans_le (min_le_right _ _))).2
    exact hneg.not_ge (hjpos (hj.Icc_subset hl hu ⟨by linarith, by linarith⟩))
  have hb (w : Fin 2 → ℝ) : x ≤ eval w T ∧ eval w T ≤ y := by
    have hw : eval w T ∈ J := subset_closure (Set.mem_range_self w)
    exact ⟨le_of_not_gt (fun h => no_mid hw (root_mem hy) hx h hxy),
      le_of_not_gt (fun h => no_mid (root_mem hx) hw hy hxy h)⟩
  have hsingle : J ⊆ {eval (0 : Fin 2 → ℝ) T} :=
    closure_minimal (by rintro _ ⟨w,rfl⟩; exact bounded_constant T hb w) isClosed_singleton
  exact hxy.ne ((hsingle (root_mem hx)).trans (hsingle (root_mem hy)).symm)

theorem forward_at_most_one_root {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hp_sq : Squarefree p)
    (hker : ∀ q : Polys ℝ 2, profileMap (p * a ^ 2) b q = 0 ↔ F ∣ q)
    (hinv : ∃ N D : Polys ℝ 2,
      profileMap (p * a ^ 2) b D ≠ 0 ∧
      profileMap (p * a ^ 2) b N = Polynomial.X * profileMap (p * a ^ 2) b D)
    (hh_deg : 1 ≤ (p * a ^ 2).natDegree)
    {P : Fin 3 → Polys ℝ 2}
    (hP : ProperParametrizes (surfaceEquation F) P) :
    ∀ x y : ℝ, p.eval x = 0 → p.eval y = 0 → x = y := by
  obtain ⟨N,D,hd,hn⟩ := hinv
  obtain ⟨T,ht,he⟩ := recover_parameter hker hd hn hh_deg hP
  obtain ⟨c,hc,hatt⟩ := attain_profile hP hker hd hn ht
  have ha : a ≠ 0 := by rintro rfl; simp at hh_deg
  have hpos (w : Fin 2 → ℝ) : 0 ≤ (p * a ^ 2).eval (eval w T) := by
    have h₁ := Polynomial.aeval_algHom_apply (MvPolynomial.aeval w) T (p*a^2)
    rw [he, map_add, map_pow, map_pow] at h₁
    change (p * a ^ 2).eval (eval w T) = _ at h₁
    rw [h₁]
    positivity
  intro x y hx hy
  rcases lt_trichotomy x y with h | h | h
  · exact (root_unique hp_sq ha hc hpos hatt hx hy h).elim
  · exact h
  · exact (root_unique hp_sq ha hc hpos hatt hy hx h).elim

end BizzarriRev.Part2


/- ========== Part3_SmoothAndSOS.lean ========== -/

namespace BizzarriRev.Part3

open OMA.S_arxiv_2501_11976 BizzarriRev
open Polynomial

private noncomputable def nested :
    Polys ℝ 2 ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans (mapAlgEquiv polyEquivFin1.symm)

private lemma nested_zero : nested (MvPolynomial.X (0 : Fin 2)) = X := by
  simp [nested, MvPolynomial.finSuccEquiv_X_zero]

private lemma nested_one : nested (MvPolynomial.X (1 : Fin 2)) = C X := by
  change (mapAlgEquiv polyEquivFin1.symm)
    (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [polyEquivFin1_symm_X0]

private lemma eval_nested (x : Fin 2 → ℝ) (P : Polys ℝ 2) :
    eval₂ (evalRingHom (x 1)) (x 0) (nested P) = MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    change eval₂ _ _ (C (C c)) = _
    simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [nested_zero, nested_one, hp]

private lemma elim_constant {F D : Polynomial (Polynomial ℝ)}
    (hi : Irreducible F) (hn : ¬ F ∣ D) :
    ∃ (g : Polynomial ℝ) (A B : Polynomial (Polynomial ℝ)),
      g ≠ 0 ∧ C g = A * F + B * D := by
  classical
  by_cases hd : F.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd
    refine ⟨F.coeff 0, 1, 0, ?_, by simpa using he.symm⟩
    exact fun h => hi.ne_zero (by simpa [h] using he)
  let K := FractionRing (Polynomial ℝ)
  let φ := algebraMap (Polynomial ℝ) K
  have hp := hi.isPrimitive hd
  have hir : Irreducible (F.map φ) := (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  obtain ⟨a, b, hab⟩ := hir.coprime_iff_not_dvd.mpr
    (fun h => hn (hp.dvd_of_fraction_map_dvd_fraction_map (q := D) h))
  let M := nonZeroDivisors (Polynomial ℝ)
  obtain ⟨c, hc, hca⟩ := IsLocalization.integerNormalization_spec M a
  obtain ⟨d, hd', hdb⟩ := IsLocalization.integerNormalization_spec M b
  refine ⟨c*d, C d * IsLocalization.integerNormalization M a,
    C c * IsLocalization.integerNormalization M b,
    mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd'), ?_⟩
  apply map_injective φ (IsFractionRing.injective _ _) _
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hca hdb
  change a * F.map φ + b * D.map φ = 1 at hab
  change (IsLocalization.integerNormalization M a).map φ = C (φ c) * a at hca
  change (IsLocalization.integerNormalization M b).map φ = C (φ d) * b at hdb
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hca, hdb, map_mul]
  linear_combination -(C (φ c) * C (φ d)) * hab

private lemma exists_univar_in_ideal {F D : Polys ℝ 2}
    (hi : Irreducible F) (hn : ¬ F ∣ D) :
    ∃ g : Polynomial ℝ, g ≠ 0 ∧ ∀ x : Fin 2 → ℝ,
      MvPolynomial.eval x F = 0 → MvPolynomial.eval x D = 0 → g.eval (x 1) = 0 := by
  obtain ⟨g,A,B,hg,h⟩ := elim_constant (F := nested F) (D := nested D)
    ((MulEquiv.irreducible_iff nested.toMulEquiv).mpr hi)
    (fun hd => hn ((map_dvd_iff nested).mp hd))
  refine ⟨g,hg,?_⟩
  intro x hf hd
  have he := congrArg (eval₂ (evalRingHom (x 1)) (x 0)) h
  simpa [eval_nested, hf, hd] using he

theorem finite_common_zeros {F D : Polys ℝ 2}
    (hF : Irreducible F) (hndvd : ¬ F ∣ D) :
    Set.Finite {x : Fin 2 → ℝ | MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x D = 0} := by
  classical
  let s := Equiv.swap (0 : Fin 2) 1
  let e := MvPolynomial.renameEquiv ℝ s
  obtain ⟨g,hg,h1⟩ := exists_univar_in_ideal hF hndvd
  obtain ⟨k,hk,h0⟩ := exists_univar_in_ideal (F := e F) (D := e D)
    ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF)
    (fun hd => hndvd ((map_dvd_iff e).mp hd))
  apply (((finite_setOfPred_isRoot hk).prod (finite_setOfPred_isRoot hg)).image
    (fun t : ℝ × ℝ => ![t.1,t.2])).subset
  rintro x ⟨hf,hd⟩
  refine ⟨(x 0,x 1), ⟨?_, h1 x hf hd⟩, ?_⟩
  · have hs (P : Polys ℝ 2) : MvPolynomial.eval (x ∘ s) (e P) = MvPolynomial.eval x P := by
      change MvPolynomial.eval (x ∘ s) (MvPolynomial.rename s P) = _
      rw [MvPolynomial.eval_rename]
      have hss : (x ∘ s) ∘ s = x := by funext i; simp [s]
      rw [hss]
    have := h0 (x ∘ s) ((hs F).trans hf) ((hs D).trans hd)
    simpa [s, IsRoot] using this
  · funext i
    fin_cases i <;> rfl

open Filter Set Topology

private lemma rho_diff (i : Fin 3) (j : Fin 2) (c : Polys ℝ 3)
    (h : ∀ k : Fin 2, MvPolynomial.pderiv i (rho (MvPolynomial.X k)) =
      c * rho (MvPolynomial.pderiv j (MvPolynomial.X k))) (F : Polys ℝ 2) :
    MvPolynomial.pderiv i (rho F) = c * rho (MvPolynomial.pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, h]
    ring

private lemma smooth_profile {F : Polys ℝ 2} (hs : HasRealSurfacePoint (surfaceEquation F)) :
    ∃ u v : ℝ, 0 ≤ u ∧ MvPolynomial.eval ![u,v] F = 0 ∧
      (MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 1 F) ≠ 0 ∨
       0 < u ∧ MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 0 F) ≠ 0) := by
  obtain ⟨x,hx,i,hi⟩ := hs
  change MvPolynomial.eval x (rho F) = 0 at hx
  change MvPolynomial.eval x (MvPolynomial.pderiv i (rho F)) ≠ 0 at hi
  refine ⟨_,_,add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)), (eval_rho x F).symm.trans hx, ?_⟩
  fin_cases i
  · have hr0 := rho_diff 0 0 (2 * MvPolynomial.X 0) (by
      intro k
      fin_cases k <;> simp +decide [rho_X0, rho_X1, MvPolynomial.pderiv_X]) F
    change MvPolynomial.eval x (MvPolynomial.pderiv 0 (rho F)) ≠ 0 at hi
    rw [hr0] at hi
    simp only [map_mul, map_ofNat, MvPolynomial.eval_X, eval_rho] at hi
    right
    refine ⟨?_, fun h => hi (by rw [h, mul_zero])⟩
    have hn : x 0 ≠ 0 := fun h => hi (by rw [h, mul_zero, zero_mul])
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (x 1)]
  · have hr1 := rho_diff 1 0 (2 * MvPolynomial.X 1) (by
      intro k
      fin_cases k <;> simp +decide [rho_X0, rho_X1, MvPolynomial.pderiv_X]) F
    change MvPolynomial.eval x (MvPolynomial.pderiv 1 (rho F)) ≠ 0 at hi
    rw [hr1] at hi
    simp only [map_mul, map_ofNat, MvPolynomial.eval_X, eval_rho] at hi
    right
    refine ⟨?_, fun h => hi (by rw [h, mul_zero])⟩
    have hn : x 1 ≠ 0 := fun h => hi (by rw [h, mul_zero, zero_mul])
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (x 0)]
  · have hr2 := rho_diff 2 1 (1) (by
      intro k
      fin_cases k <;> simp +decide [rho_X0, rho_X1, MvPolynomial.pderiv_X]) F
    change MvPolynomial.eval x (MvPolynomial.pderiv 2 (rho F)) ≠ 0 at hi
    rw [hr2] at hi
    left
    simpa [eval_rho] using hi

private lemma slice_deriv (γ : ℝ → Fin 2 → ℝ) (t : ℝ) (j : Fin 2)
    (h : ∀ k : Fin 2, HasDerivAt (fun s => γ s k)
      (MvPolynomial.eval (γ t) (MvPolynomial.pderiv j (MvPolynomial.X k : Polys ℝ 2))) t)
    (F : Polys ℝ 2) :
    HasDerivAt (fun s => MvPolynomial.eval (γ s) F)
      (MvPolynomial.eval (γ t) (MvPolynomial.pderiv j F)) t := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const t c)
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p k hp =>
    simpa only [Pi.mul_def, MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
      using hp.mul (h k)

private lemma curve_deriv0 (F : Polys ℝ 2) (u v : ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval ![t,v] F)
      (MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 0 F)) u := by
  apply slice_deriv (fun t => ![t,v]) _ 0
  intro k
  fin_cases k <;> simp [MvPolynomial.pderiv_X, hasDerivAt_id', hasDerivAt_const]

private lemma curve_deriv1 (F : Polys ℝ 2) (u v : ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval ![u,t] F)
      (MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 1 F)) v := by
  apply slice_deriv (fun t => ![u,t]) _ 1
  intro k
  fin_cases k <;> simp [MvPolynomial.pderiv_X, hasDerivAt_id', hasDerivAt_const]

private lemma regular_slice {f : ℝ → ℝ → ℝ} {s t L d : ℝ}
    (h₁ : ∀ b, Continuous (fun a => f a b)) (h₂ : ∀ a, Continuous (f a))
    (hf : f s t = 0) (hd : HasDerivAt (f s) d t) (hn : d ≠ 0) (hL : L < t)
    {bad : Set ℝ} (hb : bad.Finite) :
    ∃ a b, s < a ∧ a ∉ bad ∧ L < b ∧ f a b = 0 := by
  have neg : ∃ b, L < b ∧ f s b < 0 := by
    by_contra! h
    apply hn
    rw [← hd.deriv]
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [lt_mem_nhds hL] with b hLb
    simpa [hf] using h b hLb
  have pos : ∃ b, L < b ∧ 0 < f s b := by
    by_contra! h
    apply hn
    rw [← hd.deriv]
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [lt_mem_nhds hL] with b hLb
    simpa [hf] using h b hLb
  obtain ⟨b₁,hb₁,hn₁⟩ := neg
  obtain ⟨b₂,hb₂,hp₂⟩ := pos
  have hA : ∀ᶠ a in 𝓝[>] s, f a b₁ < 0 := mem_nhdsWithin_of_mem_nhds
    ((h₁ b₁).continuousAt.eventually_lt continuousAt_const hn₁)
  have hB : ∀ᶠ a in 𝓝[>] s, 0 < f a b₂ := mem_nhdsWithin_of_mem_nhds
    (continuousAt_const.eventually_lt (h₁ b₂).continuousAt hp₂)
  have hC : ∀ᶠ a in 𝓝[>] s, a ∉ bad :=
    ((nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun _ hx => ne_of_gt hx)).trans
      (nhdsNE_le_cofinite s)) hb.compl_mem_cofinite
  have hgood : ∀ᶠ a in 𝓝[>] s, s < a ∧ a ∉ bad ∧ f a b₁ < 0 ∧ 0 < f a b₂ := by
    filter_upwards [self_mem_nhdsWithin, hC, hA, hB] with a ha hc ha₁ ha₂
    exact ⟨ha,hc,ha₁,ha₂⟩
  obtain ⟨a,ha,ha',ha₁,ha₂⟩ := hgood.exists
  obtain ⟨b, hb', hz⟩ := intermediate_value_uIcc ((h₂ a).continuousOn (s := uIcc b₁ b₂))
    (show (0 : ℝ) ∈ uIcc (f a b₁) (f a b₂) from
      ⟨(min_le_left _ _).trans ha₁.le, ha₂.le.trans (le_max_right _ _)⟩)
  exact ⟨a,b,ha,ha',lt_of_lt_of_le (lt_min hb₁ hb₂) hb'.1,hz⟩

theorem exists_pos_of_hasRealSurfacePoint {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hF_irr : Irreducible F)
    (hker : ∀ q : Polys ℝ 2, profileMap (p * a ^ 2) b q = 0 ↔ F ∣ q)
    (hinv : ∃ N D : Polys ℝ 2,
      profileMap (p * a ^ 2) b D ≠ 0 ∧
      profileMap (p * a ^ 2) b N = Polynomial.X * profileMap (p * a ^ 2) b D)
    (hsmooth : HasRealSurfacePoint (surfaceEquation F)) :
    ∃ t : ℝ, 0 < p.eval t := by
  obtain ⟨N,D,hD,hND⟩ := hinv
  let bad := {x : Fin 2 → ℝ | MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x D = 0}
  have hb : bad.Finite := finite_common_zeros hF_irr (fun h => hD ((hker D).mpr h))
  obtain ⟨u,v,hu,hz,hd⟩ := smooth_profile hsmooth
  let f := fun u v : ℝ => MvPolynomial.eval ![u,v] F
  have h₁ (v : ℝ) : Continuous (fun u => f u v) :=
    continuous_iff_continuousAt.mpr fun u => (curve_deriv0 F u v).continuousAt
  have h₂ (u : ℝ) : Continuous (f u) :=
    continuous_iff_continuousAt.mpr fun v => (curve_deriv1 F u v).continuousAt
  have good : ∃ x : Fin 2 → ℝ, 0 < x 0 ∧ MvPolynomial.eval x F = 0 ∧ MvPolynomial.eval x D ≠ 0 := by
    rcases hd with hd | ⟨hu',hd⟩
    · obtain ⟨u',v',hu',hout,_,hz'⟩ := regular_slice (f := f) h₁ h₂ hz (curve_deriv1 F u v)
        hd (show v-1 < v by linarith) (hb.image (fun x => x 0))
      exact ⟨![u',v'], hu.trans_lt hu',hz',fun h => hout ⟨![u',v'],⟨hz',h⟩,rfl⟩⟩
    · obtain ⟨v',u',_,hout,hpos,hz'⟩ := regular_slice (f := fun v u => f u v)
        h₂ h₁ hz (curve_deriv0 F u v) hd hu' (hb.image (fun x => x 1))
      exact ⟨![u',v'], hpos,hz',fun h => hout ⟨![u',v'],⟨hz',h⟩,rfl⟩⟩
  obtain ⟨x,hpos,hF,hDx⟩ := good
  let ev : Polys ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval x
  have heF : ev F = 0 := by simpa [ev, MvPolynomial.aeval_def] using hF
  have heD : ev D ≠ 0 := by simpa [ev, MvPolynomial.aeval_def] using hDx
  obtain ⟨q,hq⟩ := dvd_homogEval_h hker hND (le_refl _)
  have he := congrArg ev hq
  rw [map_sub, map_mul, map_pow, map_mul, heF, zero_mul,
    map_homogEval_field ev _ (le_refl _) heD, sub_eq_zero] at he
  have he' := mul_right_cancel₀ (pow_ne_zero _ heD) he
  have hh : p.eval (ev N / ev D) * (a.eval (ev N / ev D)) ^ 2 = x 0 := by
    simpa [ev, Polynomial.aeval_def] using he'
  exact ⟨_,pos_of_mul_pos_left (hh.symm ▸ hpos) (sq_nonneg _)⟩

private lemma quad_degree (α β : ℝ) :
    (((X - C α) ^ 2 + C (β ^ 2)) : Polynomial ℝ).natDegree = 2 := by
  norm_num only [natDegree_add_C, natDegree_pow, natDegree_X_sub_C]

theorem exists_quad_factor_of_no_real_root (f : Polynomial ℝ)
    (hdeg : 1 ≤ f.natDegree) (hno : ∀ t : ℝ, f.eval t ≠ 0) :
    ∃ (α β : ℝ) (k : Polynomial ℝ), 0 < β ∧
      f = ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) * k := by
  let fc := f.map (algebraMap ℝ ℂ)
  have hc : fc.natDegree = f.natDegree := natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root fc (fun he =>
    (by omega : fc.natDegree ≠ 0) (natDegree_eq_of_degree_eq_some he))
  have hz' : aeval z f = 0 := by
    simpa [fc, IsRoot, eval_map, aeval_def] using hz
  have him : z.im ≠ 0 := by
    intro he
    have he' : algebraMap ℝ ℂ z.re = z := Complex.ext rfl (by simpa using he.symm)
    rw [← he', aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
    exact hno _ ((algebraMap ℝ ℂ).injective (hz'.trans (map_zero _).symm))
  let Q : Polynomial ℝ := (X - C z.re) ^ 2 + C (|z.im| ^ 2)
  have hQ : Irreducible Q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · change ((X - C z.re) ^ 2 + C (|z.im| ^ 2)).natDegree ∈ Finset.Icc 1 3
      rw [quad_degree]
      decide
    · intro t
      change ((Q.eval t) ≠ 0)
      simp only [Q, eval_add, eval_pow, eval_sub, eval_X, eval_C, sq_abs]
      nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero him]
  have hQz : aeval z Q = 0 := by
    simp only [Q, map_add, map_pow, map_sub, aeval_X, aeval_C, sq_abs]
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im]
  have hdvd : Q ∣ f := by
    by_contra hn
    obtain ⟨a, b, hab⟩ := hQ.coprime_iff_not_dvd.mpr hn
    have he := congrArg (aeval z : Polynomial ℝ →ₐ[ℝ] ℂ) hab
    simp [hz', hQz] at he
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨z.re, |z.im|, k, abs_pos.mpr him, hk⟩

theorem exists_sum_sq_of_pos (g : Polynomial ℝ)
    (hpos : ∀ t : ℝ, 0 < g.eval t) :
    ∃ A B : Polynomial ℝ, g = A ^ 2 + B ^ 2 := by
  by_cases hn : g.natDegree = 0
  · have hg := eq_C_of_natDegree_eq_zero hn
    have hp : 0 < g.coeff 0 := by simpa only [coeff_zero_eq_eval_zero] using hpos 0
    refine ⟨C (Real.sqrt (g.coeff 0)), 0, ?_⟩
    simpa [← map_pow, Real.sq_sqrt hp.le] using hg
  obtain ⟨α, β, k, hb, hk⟩ := exists_quad_factor_of_no_real_root g (by omega)
    (fun t => (hpos t).ne')
  have hkpos (t : ℝ) : 0 < k.eval t := by
    have hp := hpos t
    rw [hk] at hp
    simp only [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  have hk0 : k ≠ 0 := fun h => by simpa [h] using hkpos 0
  have hq0 : (X - C α) ^ 2 + C (β ^ 2) ≠ 0 := fun h => by
    have he := quad_degree α β
    rw [h, natDegree_zero] at he
    omega
  have hlt : k.natDegree < g.natDegree := by
    rw [hk, natDegree_mul hq0 hk0, quad_degree]
    omega
  obtain ⟨A, B, hAB⟩ := exists_sum_sq_of_pos k hkpos
  refine ⟨(X - C α) * A - C β * B, (X - C α) * B + C β * A, ?_⟩
  rw [hk, hAB, map_pow]
  ring
termination_by g.natDegree

end BizzarriRev.Part3

/- ========== Part4_ReverseConstruct.lean ========== -/

namespace BizzarriRev.Part4

open OMA.S_arxiv_2501_11976 BizzarriRev

private abbrev R := Polys ℝ 2
private abbrev B := Polys ℝ 3
private noncomputable abbrev U : R := MvPolynomial.X 0
private noncomputable abbrev V : R := MvPolynomial.X 1
private noncomputable abbrev C (r : ℝ) : R := MvPolynomial.C r
private noncomputable abbrev ev (w : R) (g : Polynomial ℝ) : R := Polynomial.aeval w g

private def RatIn (P : Fin 3 → R) (f : R) : Prop :=
  ∃ n d : B, MvPolynomial.aeval P d ≠ 0 ∧ MvPolynomial.aeval P n = f * MvPolynomial.aeval P d

private theorem rcst {P : Fin 3 → R} (c : ℝ) : RatIn P (C c) :=
  ⟨MvPolynomial.C c, 1, by simp, by simp [C]⟩

private theorem rcoord {P : Fin 3 → R} (i : Fin 3) : RatIn P (P i) :=
  ⟨MvPolynomial.X i, 1, by simp, by simp⟩

private theorem radd {P : Fin 3 → R} {x y : R} (hx : RatIn P x) (hy : RatIn P y) :
    RatIn P (x + y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  exact ⟨a*d+c*b,b*d,by simpa only [map_mul] using mul_ne_zero hb hd,by simp only [map_add,map_mul,ha,hc]; ring⟩

private theorem rsub {P : Fin 3 → R} {x y : R} (hx : RatIn P x) (hy : RatIn P y) :
    RatIn P (x - y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  exact ⟨a*d-c*b,b*d,by simpa only [map_mul] using mul_ne_zero hb hd,by simp only [map_sub,map_mul,ha,hc]; ring⟩

private theorem rmul {P : Fin 3 → R} {x y : R} (hx : RatIn P x) (hy : RatIn P y) :
    RatIn P (x*y) := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  exact ⟨a*c,b*d,by simpa only [map_mul] using mul_ne_zero hb hd,by simp only [map_mul,ha,hc]; ring⟩

private theorem rdiv {P : Fin 3 → R} {x y z : R} (hx : RatIn P x) (hy : RatIn P y)
    (hn : y ≠ 0) (he : z*y = x) : RatIn P z := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨c,d,hd,hc⟩ := hy
  exact ⟨a*d,b*c,by simpa only [map_mul,hc] using mul_ne_zero hb (mul_ne_zero hn hd),
    by simp only [map_mul,ha,hc,← he]; ring⟩

private theorem rpoly {P : Fin 3 → R} {x : R} (hx : RatIn P x) (g : Polynomial ℝ) :
    RatIn P (ev x g) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simpa only [ev,map_add] using radd hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ev, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    apply rmul (rcst c)
    induction n with
    | zero => simpa [C] using (rcst (P := P) 1)
    | succ n ih => simpa [pow_succ] using rmul ih hx

/-- Restrict the source first to a line, then to a point on it where the second
inverse denominator survives. The two inverse numerators distinguish the three
successive kernels. A larger kernel than the surface ideal would therefore give
four strict prime inclusions in a polynomial ring of dimension three. -/
private theorem kernel_from_inverse {S : B} {P : Fin 3 → R} (hnz : S ≠ 0)
    (hi : (Ideal.span ({S} : Set B)).IsPrime) (hS : MvPolynomial.aeval P S = 0) (hu : RatIn P U) (hv : RatIn P V) :
    Parametrizes S P := by
  classical
  let f : B →ₐ[ℝ] R := MvPolynomial.aeval P
  obtain ⟨n,d,hd,hn⟩ := hu
  obtain ⟨m,e,he,hm⟩ := hv
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℝ, MvPolynomial.eval w (f e) ≠ 0 := by
    by_contra! h
    exact he (MvPolynomial.funext fun w => by simpa only [map_zero] using h w)
  let l : R →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval ![Polynomial.C (w 0), Polynomial.X]
  let g := l.comp f
  let k := (Polynomial.aeval (w 1)).comp g
  have hline : (Polynomial.aeval (w 1)).comp l = MvPolynomial.aeval w := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [l]
  have hel : l (f e) ≠ 0 := by
    intro hz
    apply hw
    change MvPolynomial.aeval w (f e) = 0
    rw [← hline, AlgHom.comp_apply, hz, map_zero]
  let I := Ideal.span ({S} : Set B)
  let J := RingHom.ker f.toRingHom
  let K := RingHom.ker g.toRingHom
  let L := RingHom.ker k.toRingHom
  have : I.IsPrime := hi
  have : J.IsPrime := RingHom.ker_isPrime _
  have : K.IsPrime := RingHom.ker_isPrime _
  have : L.IsPrime := RingHom.ker_isPrime _
  have hIJ : I ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr hS
  have hJK : J < K := by
    refine lt_of_le_of_ne (fun q hq => show l (f q) = 0 by rw [show f q = 0 from hq,map_zero]) ?_
    intro eq
    let a := n - MvPolynomial.C (w 0) * d
    have ha : f a = (U - C (w 0)) * f d := by
      change MvPolynomial.aeval P (n - MvPolynomial.C (w 0) * d) = _
      rw [map_sub,map_mul,hn,MvPolynomial.aeval_C,sub_mul]
      rfl
    have haK : a ∈ K := by
      change l (f a) = 0
      simp [ha,l,U,C]
    have hz : f a = 0 := show a ∈ J from eq.symm ▸ haK
    have hUC : U - C (w 0) ≠ 0 := by
      intro hz
      have hh := congrArg (MvPolynomial.eval ![w 0 + 1, (0 : ℝ)]) hz
      simp [U,C] at hh
    exact mul_ne_zero hUC hd (ha ▸ hz)
  have hKL : K < L := by
    refine lt_of_le_of_ne (fun q hq => show Polynomial.aeval (w 1) (g q) = 0 by
      rw [show g q = 0 from hq,map_zero]) ?_
    intro eq
    let a := m - MvPolynomial.C (w 1) * e
    have ha : g a = (Polynomial.X - Polynomial.C (w 1)) * l (f e) := by
      change l (f a) = _
      change l (MvPolynomial.aeval P (m - MvPolynomial.C (w 1) * e)) = _
      rw [map_sub,map_mul,hm,MvPolynomial.aeval_C,map_sub,map_mul,map_mul]
      simp [l,V,f,sub_mul]
    have haL : a ∈ L := by
      change Polynomial.aeval (w 1) (g a) = 0
      simp [ha]
    have hz : g a = 0 := show a ∈ K from eq.symm ▸ haL
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hel (ha ▸ hz)
  have hij : I = J := by
    by_contra hnij
    have h0 : (⊥ : Ideal B) < I := bot_lt_iff_ne_bot.mpr (by
      simpa [I,Ideal.span_singleton_eq_bot] using hnz)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime h0
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hIJ hnij)
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hJK
    have h4 := Ideal.height_add_one_le_of_lt_of_isPrime hKL
    have h5 : 4 ≤ L.height := calc
      4 = (((0 : ℕ∞) + 1 + 1) + 1) + 1 := by norm_num
      _ ≤ ((I.height + 1) + 1) + 1 := by
        gcongr
        exact (add_le_add_left (show 0 ≤ (⊥ : Ideal B).height from bot_le) 1).trans h1
      _ ≤ (J.height + 1) + 1 := by gcongr
      _ ≤ K.height + 1 := by gcongr
      _ ≤ L.height := h4
    have h6 := L.height_le_ringKrullDim_of_isPrime
    have h7 : ringKrullDim B = 3 := by simp [B,Polys,ringKrullDim_eq_zero_of_field]
    rw [h7] at h6
    exact (by norm_num : ¬ (4 : WithBot ℕ∞) ≤ 3) ((WithBot.coe_le_coe.mpr h5).trans h6)
  intro q
  change q ∈ J ↔ S ∣ q
  rw [← hij, Ideal.mem_span_singleton]


private noncomputable def axis : R →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, 0]

private def Varies (w : R) : Prop := 0 < (axis w).natDegree

private theorem ev_ne {w : R} (hw : Varies w) {g : Polynomial ℝ} (hg : g ≠ 0) :
    ev w g ≠ 0 := by
  intro h
  have hh : g.comp (axis w) = 0 := by
    rw [Polynomial.comp_eq_aeval, Polynomial.aeval_algHom, AlgHom.comp_apply]
    exact (congrArg axis h).trans (map_zero axis)
  obtain hz | ⟨_,hc⟩ := Polynomial.comp_eq_zero_iff.mp hh
  · exact hg hz
  · change 0 < (axis w).natDegree at hw
    exact (Nat.ne_of_gt hw) ((congrArg Polynomial.natDegree hc).trans (Polynomial.natDegree_C _))

private noncomputable def aff (r s : ℝ) : Polynomial ℝ :=
  Polynomial.C r + Polynomial.C s * Polynomial.X

private theorem av (r : ℝ) {s : ℝ} (hs : s ≠ 0) {w : R} (hw : Varies w) :
    Varies (ev w (aff r s)) := by
  simpa [Varies,ev,aff,axis,Polynomial.natDegree_C_mul hs] using hw

private theorem affine_rat {P : Fin 3 → R} {w : R} (r : ℝ) {s : ℝ} (hs : s ≠ 0)
    (ht : RatIn P (ev w (aff r s))) : RatIn P w := by
  apply rdiv (rsub ht (rcst r)) (rcst s) (MvPolynomial.C_ne_zero.mpr hs)
  simp only [ev,aff,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X]
  change w * C s = C r + C s * w - C r
  ring

/-- Base coordinates with a prescribed squared radius and a rational inverse. -/
private structure Chart (n : Polynomial ℝ) where
  w : R
  x : R
  y : R
  varies : Varies w
  norm : x^2 + y^2 = ev w n
  recover : ∀ P : Fin 3 → R, RatIn P w → RatIn P x → RatIn P y → RatIn P U ∧ RatIn P V

private structure Profile (F : Polys ℝ 2) (h b : Polynomial ℝ) : Prop where
  vanishes : profileMap h b F = 0
  inv : ∃ N D : R, profileMap h b D ≠ 0 ∧ profileMap h b N = Polynomial.X * profileMap h b D
  surface_ne : surfaceEquation F ≠ 0
  surface_prime : (Ideal.span ({surfaceEquation F} : Set B)).IsPrime
  nz : h ≠ 0

/-- An affine change of the profile parameter and multiplication of the planar
coordinate pair by the pair of polynomials m and k give the surface tuple.
The profile inverse recovers the parameter. Conjugate multiplication then
recovers the base coordinates. -/
private theorem chart_proper {F : R} {h b n : Polynomial ℝ} (data : Profile F h b)
    (ch : Chart n) (r s : ℝ) (hs : s ≠ 0) (m k : Polynomial ℝ)
    (hid : h.comp (aff r s) = (m^2 + k^2)*n) :
    ∃ P : Fin 3 → R, ProperParametrizes (surfaceEquation F) P := by
  let T := ev ch.w (aff r s)
  let A := ev ch.w m
  let B' := ev ch.w k
  let X := A*ch.x-B'*ch.y
  let Y := A*ch.y+B'*ch.x
  let P : Fin 3 → R := ![X,Y,ev T b]
  have ht := av r hs ch.varies
  have hnorm : X^2 + Y^2 = ev T h := by
    calc
      _ = (A^2+B'^2)*(ch.x^2+ch.y^2) := by dsimp [X,Y]; ring
      _ = _ := by
        rw [ch.norm]
        change _ = Polynomial.aeval (Polynomial.aeval ch.w (aff r s)) h
        rw [← Polynomial.aeval_comp,hid,map_mul,map_add,map_pow,map_pow]
  have hab : A^2+B'^2 ≠ 0 := by
    intro hz
    apply ev_ne ht data.nz
    rw [← hnorm]
    calc
      _ = (A^2+B'^2)*(ch.x^2+ch.y^2) := by dsimp [X,Y]; ring
      _ = 0 := by rw [hz,zero_mul]
  have hmaps : (MvPolynomial.aeval P).comp rho = (Polynomial.aeval T).comp (profileMap h b) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa [rho,profileMap,P] using hnorm
    · simp [rho,profileMap,P,ev]
  have heval (q : R) : MvPolynomial.aeval P (rho q) = ev T (profileMap h b q) :=
    DFunLike.congr_fun hmaps q
  obtain ⟨N,D,hD,hN⟩ := data.inv
  have tr : RatIn P T := ⟨rho N,rho D,by rw [heval]; exact ev_ne ht hD,
    by rw [heval,heval,hN]; simp [ev]⟩
  have wr := affine_rat r hs tr
  have ar := rpoly wr m
  have br := rpoly wr k
  have nr : RatIn P (A^2+B'^2) := by simpa [sq] using radd (rmul ar ar) (rmul br br)
  have xr : RatIn P X := rcoord (P := P) 0
  have yr : RatIn P Y := rcoord (P := P) 1
  have x0r : RatIn P ch.x := by
    apply rdiv (radd (rmul ar xr) (rmul br yr)) nr hab
    change ch.x * _ = A * X + B' * Y
    dsimp [X,Y]
    ring
  have y0r : RatIn P ch.y := by
    apply rdiv (rsub (rmul ar yr) (rmul br xr)) nr hab
    change ch.y * _ = A * Y - B' * X
    dsimp [X,Y]
    ring
  obtain ⟨ur,vr⟩ := ch.recover P wr x0r y0r
  refine ⟨P,kernel_from_inverse data.surface_ne data.surface_prime ?_ ur vr,?_⟩
  · rw [← rho_apply,heval,data.vanishes]
    exact map_zero _
  · intro i
    fin_cases i
    · exact ur
    · exact vr

private noncomputable def roundChart : Chart Polynomial.X where
  w := U^2+V^2
  x := U
  y := V
  varies := by simp [Varies,axis,U,V]
  norm := by simp [ev]
  recover := fun _ _ hu hv => ⟨hu,hv⟩

private noncomputable def flatChart : Chart (Polynomial.X^2) where
  w := U*(1+V^2)
  x := U*(1-V^2)
  y := 2*U*V
  varies := by simp [Varies,axis,U,V]
  norm := by simp [ev]; ring
  recover := by
    intro P hw hx hy
    have hu : U ≠ 0 := MvPolynomial.X_ne_zero _
    have hd : U*(1+V^2)+U*(1-V^2) = 2*U := by ring
    have hv : RatIn P V := rdiv hy (radd hw hx)
      (by rw [hd]; exact mul_ne_zero (by norm_num) hu) (by ring)
    have h1 : RatIn P 1 := by simpa [C] using rcst (P := P) 1
    have hden : 1+V^2 ≠ 0 := by
      intro hz
      have hh := congrArg axis hz
      simp [axis,V] at hh
    exact ⟨rdiv hw (by simpa [sq] using radd h1 (rmul hv hv)) hden rfl,hv⟩

private noncomputable def hypChart : Chart (Polynomial.X^2+1) where
  w := U*(U*V+1)+V
  x := V-U*(U*V+1)
  y := 2*U*V+1
  varies := by simp [Varies,axis,U,V]
  norm := by simp [ev]; ring
  recover := by
    intro P hw hx hy
    have hsum : U*(U*V+1)+V+(V-U*(U*V+1)) = 2*V := by ring
    have h1 : RatIn P 1 := by simpa [C] using rcst (P := P) 1
    have h2 : RatIn P 2 := by simpa only [C,map_ofNat] using rcst (P := P) 2
    have hd := radd hw hx
    rw [hsum] at hd
    exact ⟨rdiv (rsub hy h1) hd (mul_ne_zero (by norm_num) (MvPolynomial.X_ne_zero _)) (by ring),
      rdiv hd h2 (by norm_num) (by ring)⟩


private theorem pos_everywhere {q : Polynomial ℝ} (hn : ∀ t : ℝ, q.eval t ≠ 0)
    (hp : ∃ t : ℝ, 0 < q.eval t) (w : ℝ) : 0 < q.eval w := by
  obtain ⟨t,ht⟩ := hp
  by_contra! h
  obtain ⟨z,hz⟩ := intermediate_value_univ w t q.continuous (show (0 : ℝ) ∈
    Set.Icc (q.eval w) (q.eval t) from ⟨h,ht.le⟩)
  exact hn z hz

private theorem quad_aff (r s : ℝ) :
    (((Polynomial.X - Polynomial.C r)^2 + Polynomial.C (s^2)).comp (aff r s)) =
      Polynomial.C s ^ 2 * (Polynomial.X^2+1) := by
  simp only [Polynomial.add_comp,Polynomial.pow_comp,Polynomial.sub_comp,Polynomial.X_comp,
    Polynomial.C_comp,aff,map_pow]
  ring

theorem reverse_exists_proper {F : Polys ℝ 2} {p a b : Polynomial ℝ}
    (hp_sq : Squarefree p)
    (hker : ∀ q : Polys ℝ 2, profileMap (p * a ^ 2) b q = 0 ↔ F ∣ q)
    (hinv : ∃ N D : Polys ℝ 2,
      profileMap (p * a ^ 2) b D ≠ 0 ∧
      profileMap (p * a ^ 2) b N = Polynomial.X * profileMap (p * a ^ 2) b D)
    (hS_irr : Irreducible (surfaceEquation F))
    (hS_zdeg : 1 ≤ (toPolyZ (surfaceEquation F)).natDegree)
    (hh_deg : 1 ≤ (p * a ^ 2).natDegree)
    (hpos : ∃ t : ℝ, 0 < p.eval t)
    (huniq : ∀ x y : ℝ, p.eval x = 0 → p.eval y = 0 → x = y)
    (hquad : ∀ f : Polynomial ℝ, 1 ≤ f.natDegree → (∀ t : ℝ, f.eval t ≠ 0) →
      ∃ (α β : ℝ) (k : Polynomial ℝ), 0 < β ∧
        f = ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) * k)
    (hsos : ∀ g : Polynomial ℝ, (∀ t : ℝ, 0 < g.eval t) →
      ∃ A B : Polynomial ℝ, g = A ^ 2 + B ^ 2) :
    ∃ P : Fin 3 → Polys ℝ 2, ProperParametrizes (surfaceEquation F) P := by
  classical
  have hS : surfaceEquation F ≠ 0 := by
    intro hz
    simp [hz] at hS_zdeg
  have data : Profile F (p*a^2) b :=
    ⟨(hker F).mpr dvd_rfl,hinv,hS,(Ideal.span_singleton_prime hS).mpr hS_irr.prime,
      by intro hz; simp [hz] at hh_deg⟩
  by_cases hr : ∃ r : ℝ, p.eval r = 0
  · obtain ⟨r,hr⟩ := hr
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hqn : ∀ t : ℝ, q.eval t ≠ 0 := by
      intro t ht
      have hpt : p.eval t = 0 := by simp [hq,ht]
      have htr := huniq t r hpt hr
      subst t
      have hrel := IsRelPrime.of_squarefree_mul (hq ▸ hp_sq)
      exact Polynomial.not_isUnit_X_sub_C r (hrel dvd_rfl (Polynomial.dvd_iff_isRoot.mpr ht))
    obtain ⟨s,hs,hsg⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ t : ℝ, 0 < s * q.eval t := by
      by_cases hp : ∃ t : ℝ, 0 < q.eval t
      · exact ⟨1,one_ne_zero,fun t => by simpa using pos_everywhere hqn hp t⟩
      · push Not at hp
        exact ⟨-1,by norm_num,fun t => by simpa using lt_of_le_of_ne (hp t) (hqn t)⟩
    obtain ⟨A,B',hAB⟩ := hsos (Polynomial.C s * q.comp (aff r s)) (fun w => by
      simpa [Polynomial.eval_comp] using hsg ((aff r s).eval w))
    apply chart_proper data roundChart r s hs (A * a.comp (aff r s)) (B' * a.comp (aff r s))
    rw [hq,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.mul_comp,Polynomial.sub_comp,
      Polynomial.X_comp,Polynomial.C_comp]
    have hlin : aff r s - Polynomial.C r = Polynomial.C s * Polynomial.X := by simp [aff]
    rw [hlin]
    linear_combination Polynomial.X * a.comp (aff r s)^2 * hAB
  · push Not at hr
    have pp := pos_everywhere hr hpos
    by_cases hpc : p.natDegree = 0
    · obtain ⟨c,hc⟩ : ∃ c : ℝ, p = Polynomial.C c :=
        ⟨_,Polynomial.eq_C_of_natDegree_eq_zero hpc⟩
      have cpos : 0 < c := by simpa [hc] using pp 0
      let d : Polynomial ℝ := Polynomial.C (Real.sqrt c)
      have hd : d^2 = Polynomial.C c := by calc
        _ = Polynomial.C ((Real.sqrt c)^2) := (map_pow _ _ _).symm
        _ = _ := by rw [Real.sq_sqrt cpos.le]
      have ha : 1 ≤ a.natDegree := by
        by_contra! h
        have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega : a.natDegree ≤ 0))
        rw [hc,h0,← Polynomial.C_pow,← Polynomial.C_mul,Polynomial.natDegree_C] at hh_deg
        omega
      by_cases har : ∃ r : ℝ, a.eval r = 0
      · obtain ⟨r,hr'⟩ := har
        obtain ⟨k,hk⟩ := Polynomial.dvd_iff_isRoot.mpr hr'
        apply chart_proper data flatChart r 1 one_ne_zero (d * k.comp (aff r 1)) 0
        rw [hc,hk,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.mul_comp,
          Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,← hd]
        simp [aff]
        ring
      · push Not at har
        obtain ⟨r,s,k,hs,hk⟩ := hquad a ha har
        let l := d * Polynomial.C s ^ 2 * k.comp (aff r s)
        apply chart_proper data hypChart r s hs.ne' (l*Polynomial.X) l
        rw [hc,hk,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.mul_comp,
          quad_aff,← hd]
        dsimp [l]
        ring
    · obtain ⟨r,s,k,hs,hk⟩ := hquad p (by omega) hr
      have kp (t : ℝ) : 0 < k.eval t := by
        have h := pp t
        rw [hk,Polynomial.eval_mul] at h
        exact pos_of_mul_pos_right h (by simp; positivity)
      obtain ⟨A,B',hAB⟩ := hsos (k.comp (aff r s)) (fun w => by simpa [Polynomial.eval_comp] using kp ((aff r s).eval w))
      let l := Polynomial.C s * a.comp (aff r s)
      apply chart_proper data hypChart r s hs.ne' (l*A) (l*B')
      rw [hk,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.mul_comp,quad_aff,hAB]
      dsimp [l]
      ring

end BizzarriRev.Part4

/- ========== Final Assembly ========== -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11976.main := by
  intro F p a b hp_sq hprop hC
  obtain ⟨hker, hinv⟩ := BizzarriRev.extract_profile_data hprop
  have hF_prime := BizzarriRev.Part1.profile_prime hker
  have hS_prime := BizzarriRev.Part1.surface_prime hker hC
  have hh_deg := BizzarriRev.Part1.h_pos_natDegree hker hC
  have hS_zdeg := BizzarriRev.Part1.surface_pos_z_natDegree hker hC
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨BizzarriRev.Part2.forward_hasRealSurfacePoint hS_prime.irreducible hP,
      BizzarriRev.Part2.forward_at_most_one_root hp_sq hker hinv hh_deg hP⟩
  · rintro ⟨hsmooth, huniq⟩
    have hpos := BizzarriRev.Part3.exists_pos_of_hasRealSurfacePoint
      hF_prime.irreducible hker hinv hsmooth
    exact BizzarriRev.Part4.reverse_exists_proper hp_sq hker hinv
      hS_prime.irreducible hS_zdeg hh_deg hpos huniq
      BizzarriRev.Part3.exists_quad_factor_of_no_real_root
      BizzarriRev.Part3.exists_sum_sq_of_pos
