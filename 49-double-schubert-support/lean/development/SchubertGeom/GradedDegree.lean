import Mathlib

namespace OMA.S_arxiv_2608_17378.GradedDegree

open Polynomial

noncomputable section

abbrev QF := RatFunc ℚ
abbrev poly := algebraMap (Polynomial ℚ) QF
abbrev q : QF := RatFunc.X

/-- A presentation with denominator invertible at one, recording its value. -/
def Regular (F : QF) (a : ℚ) : Prop :=
  ∃ A B : Polynomial ℚ, B.eval 1 ≠ 0 ∧ F * poly B = poly A ∧ A.eval 1 = a * B.eval 1

/-- Includes poles of smaller order, which contribute zero. -/
def Leading (d : ℕ) (F : QF) (a : ℚ) : Prop := Regular ((1 - q) ^ d * F) a

theorem Regular.unique {F : QF} {a b : ℚ} (h : Regular F a) (k : Regular F b) : a = b := by
  obtain ⟨A, B, hB, hAB, ea⟩ := h
  obtain ⟨C, D, hD, hCD, ec⟩ := k
  have he : A * D = C * B := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_mul, ← hAB, ← hCD]
    ring
  have ev := congrArg (Polynomial.eval (1 : ℚ)) he
  simp only [eval_mul, ea, ec] at ev
  exact mul_right_cancel₀ (mul_ne_zero hB hD) (by linear_combination ev : a * (B.eval 1 * D.eval 1) = _)

theorem Regular.ofPoly (A : Polynomial ℚ) : Regular (poly A) (A.eval 1) :=
  ⟨A, 1, by simp, by simp, by simp⟩

theorem Regular.add {F G : QF} {a b : ℚ} (h : Regular F a) (k : Regular G b) :
    Regular (F + G) (a + b) := by
  obtain ⟨A, B, hB, e, v⟩ := h
  obtain ⟨C, D, hD, f, w⟩ := k
  refine ⟨A * D + C * B, B * D, by simpa using mul_ne_zero hB hD, ?_, ?_⟩
  · simp only [map_mul, map_add, ← e, ← f]; ring
  · simp only [eval_add, eval_mul, v, w]; ring

theorem Regular.neg {F : QF} {a : ℚ} (h : Regular F a) : Regular (-F) (-a) := by
  obtain ⟨A, B, hB, e, v⟩ := h
  exact ⟨-A, B, hB, by simp [e], by simp [v]⟩

theorem Regular.mul {F G : QF} {a b : ℚ} (h : Regular F a) (k : Regular G b) :
    Regular (F * G) (a * b) := by
  obtain ⟨A, B, hB, e, v⟩ := h
  obtain ⟨C, D, hD, f, w⟩ := k
  refine ⟨A * C, B * D, by simpa using mul_ne_zero hB hD, ?_, ?_⟩
  · simp only [map_mul, ← e, ← f]; ring
  · simp only [eval_mul, v, w]; ring

theorem Regular.inv {F : QF} {a : ℚ} (h : Regular F a) (ha : a ≠ 0) : Regular F⁻¹ a⁻¹ := by
  obtain ⟨A, B, hB, e, v⟩ := h
  have hA : A.eval 1 ≠ 0 := v ▸ mul_ne_zero ha hB
  have nz : poly A ≠ 0 := RatFunc.algebraMap_ne_zero (fun hz => hA (by simp [hz]))
  have hF : F ≠ 0 := fun h => nz (by simp [h] at e; exact e.symm)
  exact ⟨B, A, hA, by rw [← e, inv_mul_cancel_left₀ hF], by rw [v, inv_mul_cancel_left₀ ha]⟩

theorem Leading.unique {d : ℕ} {F : QF} {a b : ℚ} (h : Leading d F a)
    (k : Leading d F b) : a = b := Regular.unique h k

theorem Leading.sub {d : ℕ} {F G : QF} {a b : ℚ} (h : Leading d F a) (k : Leading d G b) :
    Leading d (F - G) (a - b) := by
  simpa only [Leading, sub_eq_add_neg, mul_add, mul_neg] using Regular.add h (Regular.neg k)

theorem Leading.mul {d e : ℕ} {F G : QF} {a b : ℚ} (h : Leading d F a) (k : Leading e G b) :
    Leading (d + e) (F * G) (a * b) := by
  simpa only [Leading, pow_add, mul_mul_mul_comm] using Regular.mul h k

theorem Leading.weaken {d : ℕ} {F : QF} {a : ℚ} (h : Leading d F a) :
    Leading (d + 1) F 0 := by
  have k : Regular (1 - q) 0 := by
    have t := Regular.ofPoly ((1 : Polynomial ℚ) - X)
    rw [map_sub, map_one, RatFunc.algebraMap_X, eval_sub, eval_one, eval_X, sub_self] at t
    exact t
  simpa only [Leading, pow_succ, mul_assoc, mul_left_comm, mul_comm, zero_mul, mul_zero] using k.mul h

theorem q_regular : Regular q 1 := by simpa using Regular.ofPoly X

theorem q_pow_regular (n : ℕ) : Regular (q ^ n) 1 := by
  simpa using Regular.ofPoly (X ^ n)

theorem q_zpow_regular (n : ℤ) : Regular (q ^ n) 1 := by
  cases n with
  | ofNat n => simpa using q_pow_regular n
  | negSucc n => simpa using (q_pow_regular (n+1)).inv one_ne_zero

theorem one_sub_q_ne : 1 - q ≠ 0 := by
  intro h
  have he : poly (1 - X) = 0 := by simpa using h
  have hz : (1 - X : Polynomial ℚ) = 0 := (RatFunc.algebraMap_injective ℚ) (by simpa using he)
  simpa using congrArg (Polynomial.eval (0 : ℚ)) hz

/-- The factor left after removing the simple zero of a grading shift. -/
theorem shift_factor_nat (n : ℕ) : Regular ((1 - q ^ n) / (1 - q)) (n : ℚ) := by
  rw [← geom_sum_mul_neg q n, mul_div_cancel_right₀ _ one_sub_q_ne]
  simpa [Polynomial.eval_finsetSum] using
    Regular.ofPoly (∑ i ∈ Finset.range n, (X : Polynomial ℚ) ^ i)

theorem shift_factor (n : ℤ) : Regular ((1 - q ^ n) / (1 - q)) (n : ℚ) := by
  cases n with
  | ofNat n => simpa using shift_factor_nat n
  | negSucc n =>
    have h := (shift_factor_nat (n+1)).neg.mul ((q_pow_regular (n+1)).inv one_ne_zero)
    have hq : q ^ (n+1) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    rw [zpow_negSucc]
    convert h using 1
    · field_simp [hq, one_sub_q_ne]
      ring
    · push_cast
      ring

/-- Signed difference after cancelling the common projective slice. -/
theorem divisor_difference {d : ℕ} {F T A B : QF} {a : ℚ} (f g : ℤ)
    (h : Leading (d + 1) F a) (hf : A = T - q ^ f * F) (hg : B = T - q ^ g * F) :
    Leading d (A - B) (((f : ℚ) - g) * a) := by
  have k := Regular.add (shift_factor f) (shift_factor g).neg
  have eqn : (1 - q) ^ d * (A - B) =
      (((1 - q ^ f) / (1 - q)) + -((1 - q ^ g) / (1 - q))) * ((1 - q) ^ (d+1) * F) := by
    rw [hf, hg, pow_succ]
    field_simp [one_sub_q_ne]
    ring
  unfold Leading
  rw [eqn]
  simpa only [sub_eq_add_neg] using k.mul h

theorem weighted_variable {n : ℕ} (hn : 0 < n) :
    Leading 1 ((1 - q ^ n)⁻¹) (n : ℚ)⁻¹ := by
  have h := (shift_factor_nat n).inv (by exact_mod_cast hn.ne')
  simpa [Leading, div_eq_mul_inv, mul_comm] using h

/-- Coordinate-subspace case, including a zero-dimensional point. -/
theorem weighted_free (ws : List ℕ) (hw : ∀ n ∈ ws, 0 < n) :
    Leading ws.length (ws.map fun n => (1 - q ^ n)⁻¹).prod
      (ws.map fun n : ℕ => (n : ℚ)⁻¹).prod := by
  induction ws with
  | nil => simpa [Leading] using Regular.ofPoly (1 : Polynomial ℚ)
  | cons n ns ih =>
    simpa [Nat.add_comm] using
      (weighted_variable (hw n (by simp))).mul (ih (fun k hk => hw k (by simp [hk])))

theorem Leading.add {d : ℕ} {F G : QF} {a b : ℚ} (h : Leading d F a) (k : Leading d G b) :
    Leading d (F + G) (a + b) := by
  simpa only [Leading, mul_add] using Regular.add h k

theorem Leading.zero (d : ℕ) : Leading d 0 0 := by
  simpa [Leading] using Regular.ofPoly (0 : Polynomial ℚ)

theorem Leading.sum {ι : Type*} (s : Finset ι) {d : ℕ} {F : ι → QF} {a : ι → ℚ}
    (h : ∀ i ∈ s, Leading d (F i) (a i)) : Leading d (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Leading.zero d
  | insert x s hx ih =>
    simpa [hx] using
      (h x (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem Leading.shift {d : ℕ} {F : QF} {a : ℚ} (h : Leading d F a) (j : ℤ) :
    Leading d (q ^ j * F) a := by
  simpa only [Leading, mul_left_comm, one_mul] using (q_zpow_regular j).mul h

/-- Polynomial numerator over the weighted polynomial-ring denominator.
The witness is the numerator with all factors vanishing at one removed. -/
theorem weighted_fraction {P : Polynomial ℚ} (hP : P ≠ 0) (ws : List ℕ)
    (hw : ∀ n ∈ ws, 0 < n) (hk : P.rootMultiplicity 1 ≤ ws.length) :
    ∃ c : ℚ, c ≠ 0 ∧ Leading (ws.length - P.rootMultiplicity 1)
      (poly P * (ws.map fun n => (1 - q ^ n)⁻¹).prod) c := by
  obtain ⟨A, hA, nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  have ea : A.eval 1 ≠ 0 := fun h => nd (Polynomial.dvd_iff_isRoot.mpr h)
  let k := P.rootMultiplicity 1
  let B : Polynomial ℚ := (-1) ^ k * A
  have eb : B.eval 1 ≠ 0 := by simpa [B] using ea
  have fac : poly P = (1 - q) ^ k * poly B := by
    conv_lhs => rw [hA]
    simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X,
      B, map_neg, ← mul_assoc, ← mul_pow]
    ring
  have e : (1 - q) ^ (ws.length - k) *
      (poly P * (ws.map fun n => (1 - q ^ n)⁻¹).prod) =
      poly B * ((1 - q) ^ ws.length * (ws.map fun n => (1 - q ^ n)⁻¹).prod) := by
    rw [fac]
    calc
      _ = poly B * ((1 - q) ^ ((ws.length - k) + k) * (ws.map fun n => (1 - q ^ n)⁻¹).prod) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel hk]
  have pos : 0 < (ws.map fun n : ℕ => (n : ℚ)⁻¹).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (show x ∈ ws.map (fun n : ℕ => (n : ℚ)⁻¹) from hx)
    exact inv_pos.mpr (by exact_mod_cast hw n hn)
  refine ⟨_, mul_ne_zero eb pos.ne', ?_⟩
  unfold Leading
  rw [e]
  exact (Regular.ofPoly B).mul (weighted_free ws hw)

/-- Embed rational functions and ordinary power series into the same field.
This is expansion at zero, distinct from extracting a pole at one. -/
abbrev Series := PowerSeries ℚ
abbrev SeriesField := FractionRing Series
abbrev seriesMap := algebraMap Series SeriesField

noncomputable def expansion : QF →+* SeriesField :=
  IsFractionRing.lift (g := seriesMap.comp Polynomial.coeToPowerSeries.ringHom)
    ((IsFractionRing.injective Series SeriesField).comp (Polynomial.coe_injective ℚ))

theorem expansion_X : expansion q = seriesMap PowerSeries.X := by
  change expansion (RatFunc.X : QF) = _
  rw [← RatFunc.algebraMap_X]
  unfold expansion
  rw [IsFractionRing.lift_algebraMap]
  simp

def Represents (S : Series) (F : QF) : Prop := expansion F = seriesMap S

def eventuallyNegative (H : Series) : Prop :=
  ∃ (c : ℚ) (N : ℕ), c < 0 ∧ ∀ n ≥ N, H.coeff n ≤ c

theorem negative_difference {H : Series}
    (h : eventuallyNegative ((1 - PowerSeries.X) * H)) : eventuallyNegative H := by
  obtain ⟨c, N, hc, h⟩ := h
  have step (n : ℕ) (hn : N ≤ n) : H.coeff (n+1) ≤ H.coeff n + c := by
    have d := h (n+1) (by omega)
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at d
    linarith
  have bound (j : ℕ) : H.coeff (N+j) ≤ H.coeff N + (j : ℚ) * c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have q := step (N+j) (by omega)
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((H.coeff N + 1) / (-c))
  have small := (div_lt_iff₀ (neg_pos.mpr hc)).mp hj
  refine ⟨-1,N+j,by decide,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb := bound (j+k)
  rw [← Nat.add_assoc] at hb
  push_cast at hb
  have negprod : (k : ℚ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le
  linarith [show ((j : ℚ) + k) * c = j*c + k*c by ring]

theorem negative_iterated_difference {H : Series} (d : ℕ)
    (h : eventuallyNegative ((1 - PowerSeries.X) ^ d * H)) : eventuallyNegative H := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    apply negative_difference
    simpa [pow_succ', mul_assoc] using h

theorem coeff_partial_sum (H : Series) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (((1 - PowerSeries.X) * H).coeff i) = H.coeff n := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    ring

theorem coeff_sum_at_one (P : Polynomial ℚ) (m : ℕ) (hm : P.natDegree ≤ m) :
    ∑ i ∈ Finset.range (m+1), P.coeff i = P.eval 1 := by
  conv_rhs => rw [P.as_sum_range]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega)

theorem normalized_nonnegative {H : Series} (h : ∀ n, 0 ≤ H.coeff n) {P : Polynomial ℚ} (d : ℕ)
    (eq : (1 - PowerSeries.X) ^ d * H = (P : Series)) : 0 ≤ P.eval 1 := by
  cases d with
  | zero =>
    have e : H = (P : Series) := by simpa using eq
    rw [← coeff_sum_at_one P _ le_rfl]
    apply Finset.sum_nonneg
    intro i _
    simpa [e] using h i
  | succ d =>
    by_contra! neg
    have negH : eventuallyNegative ((1 - PowerSeries.X) ^ d * H) := by
      refine ⟨P.eval 1,P.natDegree,neg,?_⟩
      intro n hn
      rw [← coeff_partial_sum, ← mul_assoc, ← pow_succ', eq]
      simpa using (coeff_sum_at_one P n hn).le
    obtain ⟨c,N,hc,b⟩ := negative_iterated_difference d negH
    exact hc.not_ge ((h N).trans (b N le_rfl))



open Polynomial

def weightUnit (n : ℕ) : Polynomial ℚ := ∑ i ∈ Finset.range n, X ^ i

def weightDen (ws : List ℕ) : Polynomial ℚ :=
  (ws.map fun n => 1 - X ^ n).prod

def unitProduct (ws : List ℕ) : Polynomial ℚ := (ws.map weightUnit).prod

theorem weighted_den_factor (ws : List ℕ) :
    weightDen ws = (1 - X) ^ ws.length * unitProduct ws := by
  induction ws with
  | nil => simp [weightDen, unitProduct]
  | cons n ws ih =>
    change (1 - X ^ n) * weightDen ws = (1 - X) ^ (ws.length + 1) * (weightUnit n * unitProduct ws)
    rw [← geom_sum_mul_neg X n, ih, pow_succ]
    unfold weightUnit
    ring

theorem unitProduct_nonnegative (ws : List ℕ) (H : Series) (h : ∀ i, 0 ≤ H.coeff i) :
    ∀ i, 0 ≤ (((unitProduct ws : Polynomial ℚ) : Series) * H).coeff i := by
  induction ws with
  | nil => simpa [unitProduct] using h
  | cons n ws ih =>
    intro i
    change 0 ≤ (((weightUnit n * unitProduct ws : Polynomial ℚ) : Series) * H).coeff i
    rw [Polynomial.coe_mul, mul_assoc]
    have es : ((weightUnit n : Polynomial ℚ) : Series) = ∑ j ∈ Finset.range n, PowerSeries.X ^ j := by
      change Polynomial.coeToPowerSeries.ringHom (∑ j ∈ Finset.range n, (X : Polynomial ℚ) ^ j) = _
      rw [map_sum]
      simp
    simp only [es,
      Finset.sum_mul, map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [PowerSeries.coeff_X_pow_mul']
    split <;> simp_all

/-- An actual nonnegative series with a weighted polynomial denominator has
positive normalized numerator at its pole. -/
theorem weighted_numerator_positive (ws : List ℕ) {H : Series} (hn : ∀ n, 0 ≤ H.coeff n)
    (d k : ℕ) (dim : d + k = ws.length) {B : Polynomial ℚ} (nz : B.eval 1 ≠ 0)
    (present : (weightDen ws : Series) * H = (((1-X)^k * B : Polynomial ℚ) : Series)) :
    0 < B.eval 1 := by
  refine lt_of_le_of_ne (normalized_nonnegative (unitProduct_nonnegative ws H hn) d ?_) nz.symm
  have nonzero : (1 - PowerSeries.X : Series) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simp at this
  apply mul_left_cancel₀ (pow_ne_zero k nonzero)
  rw [weighted_den_factor, ← dim, pow_add] at present
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X] at present
  linear_combination present

theorem unitProduct_eval_pos (ws : List ℕ) (hw : ∀ n ∈ ws, 0 < n) :
    0 < (unitProduct ws).eval 1 := by
  induction ws with
  | nil => simp [unitProduct]
  | cons n ws ih =>
    change 0 < (weightUnit n * unitProduct ws).eval 1
    rw [eval_mul]
    apply mul_pos _ (ih (fun k hk => hw k (by simp [hk])))
    simpa [weightUnit, Polynomial.eval_finsetSum] using hw n (by simp)

/-- The rational representative and its positive coefficient from a genuine
weighted Hilbert presentation, after cancellation of the numerator at one. -/
theorem weighted_series_degree {H : Series} (hn : ∀ n, 0 ≤ H.coeff n)
    (ws : List ℕ) (hw : ∀ n ∈ ws, 0 < n) (d k : ℕ) (dim : d + k = ws.length)
    {B : Polynomial ℚ} (nz : B.eval 1 ≠ 0)
    (present : (weightDen ws : Series) * H = (((1-X)^k * B : Polynomial ℚ) : Series)) :
    ∃ (F : QF) (a : ℚ), Represents H F ∧ Leading d F a ∧ 0 < a := by
  let P : Polynomial ℚ := (1-X)^k * B
  let D := weightDen ws
  have pos := unitProduct_eval_pos ws hw
  have nu : unitProduct ws ≠ 0 := fun h => pos.ne' (by simp [h])
  have nd : D ≠ 0 := by
    rw [show D = _ from weighted_den_factor ws]
    exact mul_ne_zero (pow_ne_zero _ (by
      intro h; have := congrArg (Polynomial.eval (0 : ℚ)) h; simp at this)) nu
  have reg : Regular (poly (unitProduct ws)) ((unitProduct ws).eval 1) := Regular.ofPoly _
  let F := poly P / poly D
  refine ⟨F, B.eval 1 * ((unitProduct ws).eval 1)⁻¹, ?_, ?_,
    mul_pos (weighted_numerator_positive ws hn d k dim nz present) (inv_pos.mpr pos)⟩
  · have lift_poly (T : Polynomial ℚ) : expansion (poly T) = seriesMap (T : Series) :=
      IsFractionRing.lift_algebraMap _ _
    unfold Represents
    rw [show F = _ from rfl, map_div₀, lift_poly, lift_poly, div_eq_iff]
    · rw [← map_mul]
      exact congrArg seriesMap (by simpa only [P, D, mul_comm H] using present.symm)
    · exact (map_ne_zero_iff seriesMap (IsFractionRing.injective Series SeriesField)).mpr
        (by simpa using nd)
  · unfold Leading
    have e : (1-q)^d * F = poly B * (poly (unitProduct ws))⁻¹ := by
      unfold F D P
      rw [weighted_den_factor, ← dim]
      simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, pow_add]
      field_simp [one_sub_q_ne, RatFunc.algebraMap_ne_zero nu]
    rw [e]
    exact (Regular.ofPoly B).mul (reg.inv pos.ne')

variable {K : Type*} [Field K]

/-- Hilbert series of the weight spaces in one fixed projective slice. -/
def hilbert (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] : Series :=
  PowerSeries.mk fun n => (Module.finrank K (V n) : ℚ)

theorem hilbert_section (V E : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, FiniteDimensional K (V n)] [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)]
    (U : ∀ n, Submodule K (V n)) (a : ℕ)
    (small : ∀ n < a, U n = ⊥) (mult : ∀ n, Nonempty (E n ≃ₗ[K] U (n + a))) :
    hilbert (K := K) (fun n => V n ⧸ U n) =
      hilbert (K := K) V - PowerSeries.X ^ a * hilbert (K := K) E := by
  ext n
  simp only [hilbert, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hn : a ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.le_add_right, if_true]
    change (Module.finrank K (V (a+j) ⧸ U (a+j)) : ℚ) =
      (Module.finrank K (V (a+j)) : ℚ) - (Module.finrank K (E (a+j-a)) : ℚ)
    rw [show a+j-a = j by omega]
    have eq := (mult j).some.finrank_eq
    rw [Nat.add_comm j a] at eq
    have dim := (U (a+j)).finrank_quotient_add_finrank
    exact sub_eq_of_eq_add' (by exact_mod_cast (show Module.finrank K (V (a+j)) =
      Module.finrank K (E j) + Module.finrank K (V (a+j) ⧸ U (a+j)) by omega)) |>.symm
  · have dim := (U n).finrank_quotient_add_finrank
    have z : Module.finrank K (U n) = 0 := by rw [small n (by omega)]; simp
    rw [z, Nat.add_zero] at dim
    simpa [hn] using congrArg (Nat.cast : ℕ → ℚ) dim

theorem represents_section {S T U : Series} {F G H : QF} (s : Represents S F)
    (t : Represents T G) (u : Represents U H) (a : ℕ) (e : U = T - PowerSeries.X ^ a * S) :
    H = G - q ^ a * F := by
  unfold Represents at s t u
  apply expansion.injective
  simp only [map_sub, map_mul, map_pow, expansion_X, s, t, u, e]

/-- Numerical form of (6), given the component series and their ordinary sum. -/
theorem divisor_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {d : ℕ} {F T : QF} {c : ℚ} (h : Leading (d+1) F c) (f g : ℤ)
    (A : ι → QF) (B : κ → QF) (a : ι → ℚ) (b : κ → ℚ)
    (ha : ∀ i ∈ s, Leading d (A i) (a i)) (hb : ∀ i ∈ t, Leading d (B i) (b i))
    (hf : ∑ i ∈ s, A i = T - q ^ f * F) (hg : ∑ i ∈ t, B i = T - q ^ g * F) :
    (∑ i ∈ s, a i) - ∑ i ∈ t, b i = ((f : ℚ) - g) * c :=
  ((Leading.sum s ha).sub (Leading.sum t hb)).unique (divisor_difference f g h hf hg)

/-- Formula (6) directly from two degreewise multiplication images. Only
the preceding slice and the two quotient series need rational representatives.
The common target slice cancels before any pole is extracted. -/
theorem divisor_from_weight_spaces {K : Type*} [Field K]
    (V E : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, FiniteDimensional K (V n)] [∀ n, AddCommGroup (E n)] [∀ n, Module K (E n)]
    (U W : ∀ n, Submodule K (V n)) (f g : ℕ)
    (uf : ∀ n < f, U n = ⊥) (ug : ∀ n < g, W n = ⊥)
    (mf : ∀ n, Nonempty (E n ≃ₗ[K] U (n + f))) (mg : ∀ n, Nonempty (E n ≃ₗ[K] W (n + g)))
    {F A B : QF} (e : Represents (hilbert (K := K) E) F)
    (a : Represents (hilbert (K := K) (fun n => V n ⧸ U n)) A)
    (b : Represents (hilbert (K := K) (fun n => V n ⧸ W n)) B)
    {d : ℕ} {c ca cb : ℚ} (h : Leading (d + 1) F c) (ha : Leading d A ca) (hb : Leading d B cb) :
    ca - cb = ((f : ℚ) - g) * c := by
  let T := A + q ^ f * F
  have eqf : A = T - q ^ (f : ℤ) * F := by simp [T]
  have eqg : B = T - q ^ (g : ℤ) * F := by
    apply expansion.injective
    unfold Represents at a b e
    simp only [T, zpow_natCast, map_sub, map_add, map_mul, map_pow, expansion_X, a, b, e,
      hilbert_section V E U f uf mf, hilbert_section V E W g ug mg]
    ring
  simpa using (ha.sub hb).unique (divisor_difference (f : ℤ) (g : ℤ) h eqf eqg)

open scoped Pointwise

/-- After division by a nonzero projective coordinate, the degree-l slice
is the lth power of the span of the coordinate ratios. One ratio equals one. -/
theorem generic_slice_stabilizes {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (S : Submodule K L) (one : 1 ≤ S)
    (generate : IntermediateField.adjoin K (S : Set L) = ⊤) :
    ∃ l : ℕ, ∀ m ≥ l, S ^ m = ⊤ := by
  let chain : ℕ →o Submodule K L := ⟨fun n => S ^ n, fun _ _ h => pow_le_pow_right' one h⟩
  obtain ⟨l, hl⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian K L) chain
  have generated : Algebra.adjoin K (S : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, generate]; rfl
  have exhaust (x : L) : ∃ n : ℕ, x ∈ S ^ n := by
    have mem : x ∈ Algebra.adjoin K (S : Set L) := by rw [generated]; trivial
    induction mem using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨max a b, add_mem (chain.monotone (le_max_left a b) ha)
        (chain.monotone (le_max_right a b) hb)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a+b, by rw [pow_add]; exact Submodule.mul_mem_mul ha hb⟩
  have top : chain l = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    obtain ⟨a, ha⟩ := exhaust x
    rw [hl _ (le_max_left l a)]
    exact chain.monotone (le_max_right l a) ha
  exact ⟨l, fun m hm => (hl m hm).symm.trans top⟩

section HomogeneousFactors

variable {ι σ R : Type*} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R]
  [AddCancelCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  (G : ι → σ) [GradedRing G]

omit [IsOrderedCancelAddMonoid ι] in
theorem homogeneous_colon {I : Ideal R} (hI : I.IsHomogeneous G) {x : R} {j : ι} (hx : x ∈ G j) :
    (I.colon {x}).IsHomogeneous G := by
  intro i r hr
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
  rw [← DirectSum.coe_decompose_mul_add_of_right_mem G hx]
  exact hI (i + j) hr

/-- Prime-factor induction for cyclic graded quotients. The two recursive
terms are the cokernel and the source of multiplication by the homogeneous
zero divisor. Recording its degree lets the caller shift the source. -/
theorem homogeneous_prime_induction [IsNoetherianRing R] (P : Ideal R → Prop) (top : P ⊤)
    (prime : ∀ I : Ideal R, I.IsHomogeneous G → I.IsPrime → P I)
    (step : ∀ (I : Ideal R) (j : ι) (x : R), I.IsHomogeneous G → x ∈ G j →
      P (I ⊔ Ideal.span {x}) → P (I.colon {x}) → P I)
    (I : Ideal R) (hI : I.IsHomogeneous G) : P I := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases ht : I = ⊤
    · simpa [ht] using top
    by_cases hp : I.IsPrime
    · exact prime I hI hp
    obtain ⟨x, y, hx, _, hxy, nx, ny⟩ :
        ∃ x y : R, SetLike.IsHomogeneousElem G x ∧ SetLike.IsHomogeneousElem G y ∧
          x * y ∈ I ∧ x ∉ I ∧ y ∉ I := by
      by_contra! h
      exact hp (hI.isPrime_of_homogeneous_mem_or_mem ht fun hx hy hxy =>
        or_iff_not_imp_left.mpr (h _ _ hx hy hxy))
    obtain ⟨j, hx⟩ := hx
    apply step I j x hI hx
    · apply ih _ (Submodule.lt_sup_iff_notMem.mpr nx)
      apply hI.sup
      exact Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨j,hx⟩))
    · have lt : I < I.colon {x} := by
        apply lt_of_le_of_ne
        · intro r hr
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact I.mul_mem_right _ hr
        · intro he
          apply ny
          rw [he, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
          exact hxy
      exact ih _ lt (homogeneous_colon G hI hx)

end HomogeneousFactors

open DirectSum

section Pieces

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {ι : Type*} [AddCancelCommMonoid ι] [DecidableEq ι]
  (G : ι → Submodule K A) [GradedRing G]

def pieceIdeal (I : Ideal A) (i : ι) : Submodule K (G i) :=
  (I.restrictScalars K).comap (G i).subtype

def pieceRank (I : Ideal A) (i : ι) : ℕ := Module.finrank K (G i ⧸ pieceIdeal G I i)

def shiftMap (i : ι) {a : ι} {x : A} (hx : x ∈ G a) : G i →ₗ[K] G (i+a) :=
  (((LinearMap.mulRight K x).comp (G i).subtype).codRestrict (G (i+a))
    (fun z => SetLike.GradedMul.mul_mem z.2 hx))

theorem piece_span {I : Ideal A} (hI : I.IsHomogeneous G) (i : ι) {a : ι} {x : A} (hx : x ∈ G a) :
    pieceIdeal G (I ⊔ Ideal.span {x}) (i+a) =
      pieceIdeal G I (i+a) ⊔ LinearMap.range (shiftMap G i hx) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨b,hb,y,hy,e⟩ := Submodule.mem_sup.mp (show z.val ∈ I ⊔ Ideal.span {x} from hz)
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hy
    refine Submodule.mem_sup.mpr ⟨decompose G b (i+a), hI _ hb, _,
      ⟨decompose G r i, rfl⟩, ?_⟩
    apply Subtype.ext
    have ee := congrArg (fun t : A => (decompose G t (i+a) : A)) e
    change (decompose G b (i+a) : A) + (decompose G r i : A) * x = z.val
    simpa only [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      coe_decompose_mul_add_of_right_mem G hx, decompose_of_mem_same G z.2] using ee
  · apply sup_le
    · exact fun _ h => Ideal.mem_sup_left h
    · rintro _ ⟨r,rfl⟩
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩)

theorem piece_divisor {I : Ideal A} (hI : I.IsHomogeneous G) (i : ι) {a : ι} {x : A}
    (hx : x ∈ G a) [FiniteDimensional K (G (i+a))] :
    pieceRank G (I ⊔ Ideal.span {x}) (i+a) + pieceRank G (I.colon {x}) i = pieceRank G I (i+a) := by
  let S := pieceIdeal G I (i+a)
  let L := shiftMap G i hx
  let f := S.mkQ.comp L
  have ker : f.ker = pieceIdeal G (I.colon {x}) i := by
    ext y
    change S.mkQ (L y) = 0 ↔ y.val ∈ I.colon {x}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_colon_singleton]
    rfl
  have q := (L.range.map S.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotientSup S L.range).finrank_eq] at q
  have ran : L.range.map S.mkQ = f.range := (LinearMap.range_comp L S.mkQ).symm
  rw [ran, ← f.quotKerEquivRange.finrank_eq, ker] at q
  unfold pieceRank
  rw [piece_span G hI i hx]
  exact q

end Pieces

section Small
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedRing G]

theorem piece_span_small {I : Ideal A} (hI : I.IsHomogeneous G) {i a : ℕ} (h : i < a)
    {x : A} (hx : x ∈ G a) :
    pieceIdeal G (I ⊔ Ideal.span {x}) i = pieceIdeal G I i := by
  apply le_antisymm
  · intro z hz
    obtain ⟨b,hb,y,hy,e⟩ := Submodule.mem_sup.mp (show z.val ∈ I ⊔ Ideal.span {x} from hz)
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have ee := congrArg (fun t : A => (decompose G t i : A)) e
    simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      coe_decompose_mul_of_right_mem_of_not_le G hx h.not_ge, add_zero,
      decompose_of_mem_same G z.2] at ee
    change z.val ∈ I
    rw [← ee]
    exact hI i hb
  · exact fun _ h => Ideal.mem_sup_left h

end Small

section WeightedQuotients

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedRing G] [∀ i, FiniteDimensional K (G i)]

def quotientSeries (I : Ideal A) : Series := PowerSeries.mk fun i => (pieceRank G I i : ℚ)

theorem colon_series {I : Ideal A} (hI : I.IsHomogeneous G) {a : ℕ} {x : A} (hx : x ∈ G a) :
    quotientSeries G (I ⊔ Ideal.span {x}) + PowerSeries.X ^ a * quotientSeries G (I.colon {x}) =
      quotientSeries G I := by
  ext n
  simp only [map_add, PowerSeries.coeff_X_pow_mul']
  by_cases hn : a ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.le_add_right, if_true, quotientSeries, PowerSeries.coeff_mk]
    rw [show a+i-a = i by omega, Nat.add_comm a i]
    exact_mod_cast piece_divisor G hI i hx
  · simp only [hn, if_false, add_zero, quotientSeries, PowerSeries.coeff_mk, pieceRank]
    exact_mod_cast (Submodule.quotEquivOfEq _ _ (piece_span_small G hI (lt_of_not_ge hn) hx)).finrank_eq

def HasWeightedPresentation (H : Series) : Prop :=
  ∃ (ws : List ℕ) (P : Polynomial ℚ), (∀ n ∈ ws, 0 < n) ∧ (weightDen ws : Series) * H = P

theorem HasWeightedPresentation.poly (P : Polynomial ℚ) : HasWeightedPresentation (P : Series) :=
  ⟨[], P, by simp, by simp [weightDen]⟩

theorem HasWeightedPresentation.add_shift {S T : Series} (hs : HasWeightedPresentation S)
    (ht : HasWeightedPresentation T) (a : ℕ) : HasWeightedPresentation (S + PowerSeries.X ^ a * T) := by
  obtain ⟨u,P,hu,ep⟩ := hs
  obtain ⟨v,Q,hv,eq⟩ := ht
  refine ⟨u ++ v, weightDen v * P + X ^ a * weightDen u * Q, ?_, ?_⟩
  · simpa only [List.mem_append, or_imp, forall_and] using And.intro hu hv
  · have hd : weightDen (u++v) = weightDen u * weightDen v := by simp [weightDen]
    rw [hd]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, ← ep, ← eq]
    ring

theorem HasWeightedPresentation.div_shift {H : Series} {a : ℕ} (ha : 0 < a)
    (h : HasWeightedPresentation ((1-PowerSeries.X^a)*H)) : HasWeightedPresentation H := by
  obtain ⟨w,P,hw,eq⟩ := h
  refine ⟨a :: w, P, fun n hn => (List.mem_cons.mp hn).elim (fun e => e ▸ ha) (hw n), ?_⟩
  change (((1-X^a)*weightDen w : Polynomial ℚ) : Series) * H = _
  rw [← eq, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  ring

omit [GradedRing G] in
theorem quotient_series_constant (I : Ideal A) (h : ∀ a > 0, ∀ x ∈ G a, x ∈ I) :
    quotientSeries G I = ((Polynomial.C (pieceRank G I 0 : ℚ) : Polynomial ℚ) : Series) := by
  ext i
  cases i with
  | zero => simp [quotientSeries]
  | succ i =>
    have top : pieceIdeal G I (i+1) = ⊤ := by
      apply top_unique
      exact fun y _ => h _ (by omega) y.val y.2
    have z : pieceRank G I (i+1) = 0 := by
      have e := (Submodule.quotEquivOfEq _ _ top).finrank_eq
      have dim := (⊤ : Submodule K (G (i+1))).finrank_quotient_add_finrank
      rw [finrank_top] at dim
      exact e.trans (by omega)
    simp [quotientSeries, z]

/-- Rationality for every homogeneous cyclic quotient of a Noetherian graded
ring with finite-dimensional nonnegative pieces. The proof uses a single
ascending-ideal induction and requires no normalization of generators. -/
theorem quotient_rational [IsNoetherianRing A] (I : Ideal A) (hI : I.IsHomogeneous G) :
    HasWeightedPresentation (quotientSeries G I) := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases nontriv : ∃ a > 0, ∃ x ∈ G a, x ∉ I
    · obtain ⟨a,ha,x,hx,nx⟩ := nontriv
      have hJ : (I ⊔ Ideal.span {x}).IsHomogeneous G := hI.sup
        (Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨a,hx⟩)))
      have qJ := ih _ (Submodule.lt_sup_iff_notMem.mpr nx) hJ
      have eq := colon_series G hI hx
      have le : I ≤ I.colon {x} := by
        intro z hz
        exact Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ hz)
      rcases le.eq_or_lt with same | proper
      · rw [← same] at eq
        apply HasWeightedPresentation.div_shift ha
        convert qJ using 1
        linear_combination -eq
      · rw [← eq]
        exact qJ.add_shift (ih _ proper (homogeneous_colon G hI hx)) a
    · push Not at nontriv
      rw [quotient_series_constant G I nontriv]
      exact HasWeightedPresentation.poly _

end WeightedQuotients

theorem expansion_poly (T : Polynomial ℚ) : expansion (poly T) = seriesMap (T : Series) :=
  IsFractionRing.lift_algebraMap _ _

/-- A rational function regular at one whose only possible denominator is a
power of one minus q is already a polynomial. -/
theorem polynomial_of_regular {F : QF} {c : ℚ} (reg : Regular F c) (m : ℕ) {P : Polynomial ℚ}
    (eq : (1-q)^m * F = poly P) : ∃ B : Polynomial ℚ, F = poly B := by
  induction m generalizing P with
  | zero => exact ⟨P,by simpa using eq⟩
  | succ m ih =>
    obtain ⟨A,D,hD,fr,_⟩ := reg
    have pe : P * D = (1-X)^(m+1) * A := by
      apply RatFunc.algebraMap_injective ℚ
      simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, ← eq, ← fr, mul_assoc]
    have ev := congrArg (Polynomial.eval (1 : ℚ)) pe
    have zero : P.eval 1 = 0 := (mul_eq_zero.mp (by simpa using ev)).resolve_right hD
    obtain ⟨T,ht⟩ := (Polynomial.dvd_iff_isRoot.mpr zero : X - C 1 ∣ P)
    refine ih (P := -T) ?_
    apply mul_left_cancel₀ one_sub_q_ne
    rw [← mul_assoc, ← pow_succ', eq, ht]
    simp
    ring

/-- The normalized coefficient at any regular exponent of an actual
nonnegative weighted Hilbert series is nonnegative. This also applies to a
difference of Hilbert series when the dimensions compare degree by degree. -/
theorem leading_nonnegative {H : Series} (hn : ∀ i, 0 ≤ H.coeff i)
    (present : HasWeightedPresentation H) {F : QF} (rep : Represents H F)
    {d : ℕ} {a : ℚ} (h : Leading d F a) : 0 ≤ a := by
  obtain ⟨ws,P,hw,hP⟩ := present
  have eq : poly (weightDen ws) * F = poly P := by
    apply expansion.injective
    rw [map_mul, expansion_poly, show expansion F = _ from rep, ← map_mul, hP, expansion_poly]
  let U := unitProduct ws
  let G := poly U * ((1-q)^d * F)
  have rg : Regular G (U.eval 1 * a) := (Regular.ofPoly U).mul h
  have eg : (1-q)^ws.length * G = poly ((1-X)^d * P) := by
    rw [weighted_den_factor, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X] at eq
    simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X, ← eq, G, U]
    ring
  obtain ⟨B,hB⟩ := polynomial_of_regular rg _ eg
  have poweq : (1-PowerSeries.X)^d * ((U : Series) * H) = (B : Series) := by
    apply IsFractionRing.injective Series SeriesField
    have mapped := congrArg expansion hB
    simp only [G, map_mul, map_pow, map_sub, map_one, expansion_X, expansion_poly,
      show expansion F = _ from rep] at mapped
    simp only [map_mul, map_pow, map_sub, map_one]
    rw [← mapped]; ring
  have pos := normalized_nonnegative (unitProduct_nonnegative ws H hn) d poweq
  have value : U.eval 1 * a = B.eval 1 := (hB ▸ rg : Regular (poly B) _).unique (Regular.ofPoly B)
  rw [← value] at pos
  exact nonneg_of_mul_nonneg_right pos (unitProduct_eval_pos ws hw)

/-- A proper specialization of a finite-transcendence-degree domain strictly
lowers its dimension. Lift a transcendence basis across the quotient. A
nonzero kernel element algebraic over its span would divide a nonzero
element of that span. -/
theorem trdeg_lt_of_proper_quotient {K A B : Type} [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (surj : Function.Surjective f) (proper : ¬Function.Injective f)
    (finite : Algebra.trdeg K A < Cardinal.aleph0) : Algebra.trdeg K B < Algebra.trdeg K A := by
  classical
  by_contra! hle
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis K B
  let x : s → A := fun i => (surj i).choose
  have lift_eq (i : s) : f (x i) = i := (surj i).choose_spec
  have ind : AlgebraicIndependent K (f ∘ x) := by
    simpa only [Function.comp_def, lift_eq] using basis.1
  have upstairs := (AlgebraicIndependent.of_comp f ind).isTranscendenceBasis_of_trdeg_le finite
    (hle.trans_eq basis.cardinalMk_eq_trdeg.symm)
  apply proper
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  obtain ⟨r, nr, hdiv⟩ := (upstairs.isAlgebraic.isAlgebraic a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz : f r.val = 0 := by
    simpa [ha] using map_dvd f hdiv
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial s K, MvPolynomial.aeval x p = r.val := by
    exact (Algebra.adjoin_range_eq_range_aeval K x).le r.property
  have ep : MvPolynomial.aeval (f ∘ x) p = 0 := by
    change MvPolynomial.aeval (fun i => f (x i)) p = 0
    rw [← MvPolynomial.comp_aeval_apply, hp, hz]
  have pz : p = 0 := (algebraicIndependent_iff_injective_aeval.mp ind) (by simpa using ep)
  exact nr (Subtype.ext (by simpa [pz] using hp.symm))

def BoundedPole (d : ℕ) (H : Series) : Prop := ∃ F a, Represents H F ∧ Leading d F a

theorem poly_bound_zero (P : Polynomial ℚ) : BoundedPole 0 (P : Series) := by
  refine ⟨poly P, P.eval 1, IsFractionRing.lift_algebraMap _ _, ?_⟩
  simpa [Leading] using Regular.ofPoly P

theorem BoundedPole.raise {e d : ℕ} {S : Series} (h : BoundedPole e S) (le : e ≤ d) :
    BoundedPole d S := by
  induction le with
  | refl => exact h
  | step _ ih => obtain ⟨F,a,rep,k⟩ := ih; exact ⟨F,0,rep,k.weaken⟩

theorem BoundedPole.add_shift {d a : ℕ} {S T : Series} (hs : BoundedPole d S) (ht : BoundedPole d T) :
    BoundedPole d (S + PowerSeries.X ^ a * T) := by
  obtain ⟨F,b,hf,hb⟩ := hs
  obtain ⟨G,c,hg,hc⟩ := ht
  refine ⟨F + q ^ a * G,b+c,?_,hb.add (by simpa using hc.shift (a : ℤ))⟩
  unfold Represents at *
  simp [map_add, map_mul, map_pow, expansion_X,hf,hg]

theorem BoundedPole.peel {d a : ℕ} {S : Series} (ha : 0 < a)
    (k : BoundedPole d ((1-PowerSeries.X^a)*S)) : BoundedPole (d+1) S := by
  obtain ⟨F,c,rep,h⟩ := k
  refine ⟨F * (1-q^a)⁻¹, _, ?_,h.mul (weighted_variable ha)⟩
  unfold Represents at *
  have nz : (1 - PowerSeries.X^a : Series) ≠ 0 := by
    intro e
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) e
    simp [ha.ne'] at this
  have nn : seriesMap (1-PowerSeries.X^a) ≠ 0 :=
    (map_ne_zero_iff seriesMap (IsFractionRing.injective Series SeriesField)).mpr nz
  simp only [map_mul, map_inv₀, map_sub, map_pow, map_one, expansion_X, rep]
  simp only [map_sub,map_one,map_pow] at nn
  field_simp [nn]

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (G : ℕ → Submodule K A) [GradedRing G] [∀ i, FiniteDimensional K (G i)]

abbrev primeDimension (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A] (I : Ideal A) :=
  (Algebra.trdeg K (A ⧸ I)).toNat

theorem prime_dimension_lt [Algebra.FiniteType K A] {I J : Ideal A} (hI : I.IsPrime)
    (hJ : J.IsPrime) (lt : I < J) : primeDimension K J < primeDimension K I := by
  let f := Ideal.Quotient.factorₐ K lt.le
  have fi : Algebra.trdeg K (A ⧸ I) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have fj : Algebra.trdeg K (A ⧸ J) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  apply (Cardinal.toNat_lt_iff_lt_of_lt_aleph0 fj fi).mpr
  refine trdeg_lt_of_proper_quotient f (Ideal.Quotient.factor_surjective lt.le) ?_ fi
  intro inj
  obtain ⟨x,hx,ni⟩ := SetLike.exists_of_lt lt
  apply ni
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply inj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem quotient_pole_bound [IsNoetherianRing A] [Algebra.FiniteType K A] (d : ℕ) (I : Ideal A)
    (hI : I.IsHomogeneous G) (bound : ∀ P : Ideal A, P.IsPrime → I ≤ P → primeDimension K P ≤ d) :
    BoundedPole d (quotientSeries G I) := by
  classical
  induction I using WellFoundedGT.induction generalizing d with
  | ind I ih =>
    by_cases nontriv : ∃ a > 0, ∃ x ∈ G a, x ∉ I
    · obtain ⟨a,ha,x,hx,nx⟩ := nontriv
      let J := I ⊔ Ideal.span {x}
      have hJ : J.IsHomogeneous G := hI.sup
        (Ideal.homogeneous_span G _ (by simpa using (show SetLike.IsHomogeneousElem G x from ⟨a,hx⟩)))
      have lt : I < J := Submodule.lt_sup_iff_notMem.mpr nx
      have eq := colon_series G hI hx
      by_cases prime : I.IsPrime
      · have same : I.colon {x} = I := by
          ext z
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact ⟨fun h => (prime.mem_or_mem h).resolve_right nx, fun h => I.mul_mem_right _ h⟩
        rw [same] at eq
        have small := piece_span_small G hI ha hx
        have proper : J ≠ ⊤ := by
          intro hj
          have one : (1 : A) ∈ G 0 := SetLike.GradedOne.one_mem
          have z : (⟨1,one⟩ : G 0) ∈ pieceIdeal G J 0 := by change (1 : A) ∈ J; rw [hj]; trivial
          have : (⟨1,one⟩ : G 0) ∈ pieceIdeal G I 0 := small ▸ z
          exact prime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
        obtain ⟨M, hm, le⟩ := J.exists_le_maximal proper
        have maxlt := prime_dimension_lt (K := K) prime hm.isPrime (lt.trans_le le)
        have upper := bound I prime le_rfl
        have lower : 0 < d := by omega
        have qJ := ih J lt (d-1) hJ (by
          intro P hp hJP
          have := prime_dimension_lt (K := K) prime hp (lt.trans_le hJP)
          omega)
        have e : (1-PowerSeries.X^a)*quotientSeries G I = quotientSeries G J := by
          linear_combination -eq
        have k := BoundedPole.peel ha (e.symm ▸ qJ)
        simpa [Nat.sub_add_cancel lower] using k
      · have hp := hI.isPrime_iff
        have ht : I ≠ ⊤ := fun e => nx (e ▸ Submodule.mem_top)
        obtain ⟨z, y, hz, _, hzy, nz, ny⟩ : ∃ z y : A, SetLike.IsHomogeneousElem G z ∧
            SetLike.IsHomogeneousElem G y ∧ z*y ∈ I ∧ z ∉ I ∧ y ∉ I := by
          by_contra! h
          exact prime (hp.mpr ⟨ht,fun az ay p => or_iff_not_imp_left.mpr (h _ _ az ay p)⟩)
        obtain ⟨j,hz⟩ := hz
        have h₁ : I < I ⊔ Ideal.span {z} := Submodule.lt_sup_iff_notMem.mpr nz
        have h₂ : I < I.colon {z} := by
          apply lt_of_le_of_ne (fun t ht => Submodule.mem_colon_singleton.mpr (I.mul_mem_right _ ht))
          intro he
          exact ny (he ▸ Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul, mul_comm y z] using hzy))
        rw [← colon_series G hI hz]
        exact (ih _ h₁ d (hI.sup (Ideal.homogeneous_span G _ (by simpa using
          (show SetLike.IsHomogeneousElem G z from ⟨j,hz⟩)))) (fun P p v => bound P p (h₁.le.trans v))).add_shift
          (ih _ h₂ d (homogeneous_colon G hI hz) (fun P p v => bound P p (h₂.le.trans v)))
    · push Not at nontriv
      rw [quotient_series_constant G I nontriv]
      exact (poly_bound_zero _).raise (Nat.zero_le _)


def freeSeries (D r : ℕ) (hD : D ≠ 0) : Series :=
  PowerSeries.expand D hD ((PowerSeries.invOneSubPow ℚ r).val)

theorem free_series_identity (D r : ℕ) (hD : D ≠ 0) :
    (1-PowerSeries.X^D)^r * freeSeries D r hD = 1 := by
  have h := (PowerSeries.invOneSubPow ℚ r).inv_val
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  have e := congrArg (PowerSeries.expand D hD) h
  simpa only [map_mul, map_one, map_pow, map_sub, PowerSeries.expand_X, freeSeries] using e

theorem free_series_presentation (D r : ℕ) (hD : D ≠ 0) :
    HasWeightedPresentation (freeSeries D r hD) := by
  refine ⟨List.replicate r D, 1, fun n hn => ?_, ?_⟩
  · have := List.eq_of_mem_replicate hn
    omega
  · simpa [weightDen] using free_series_identity D r hD

theorem free_series_rep (D r : ℕ) (hD : D ≠ 0) :
    Represents (freeSeries D r hD) (((1-q^D)⁻¹)^r) := by
  have nz : 1 - PowerSeries.X ^ D ≠ (0 : Series) := by
    intro e
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) e
    simp [hD] at this
  have nn := (map_ne_zero_iff seriesMap (IsFractionRing.injective Series SeriesField)).mpr nz
  have e := congrArg seriesMap (free_series_identity D r hD)
  unfold Represents
  simp only [map_mul, map_pow, map_one, map_inv₀, map_sub, expansion_X] at *
  rw [inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero r nn)
  rw [mul_inv_cancel₀ (pow_ne_zero r nn), e]

theorem free_series_le {K A ι : Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
    (G : ℕ → Submodule K A) [GradedRing G] [∀ i, FiniteDimensional K (G i)]
    (I : Ideal A) (D : ℕ) (hD : D ≠ 0) (x : ι → A) (hx : ∀ i, x i ∈ G D)
    (ind : AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (x i))) (n : ℕ) :
    (freeSeries D (Fintype.card ι) hD).coeff n ≤ (quotientSeries G I).coeff n := by
  classical
  by_cases dvd : D ∣ n
  · obtain ⟨m,rfl⟩ := dvd
    let s := (Finset.univ : Finset ι).finsuppAntidiag m
    let v (k : s) : G (D*m) := ⟨∏ i, x i ^ k.val i, by
      have h := SetLike.prod_pow_mem_graded G (fun _ : ι => D) x (F := Finset.univ)
        k.val fun i _ => hx i
      have hn : (∑ j : ι, k.val j) = m := (Finset.mem_finsuppAntidiag.mp k.property).1
      simpa [nsmul_eq_mul, ← Finset.sum_mul, hn, Nat.mul_comm D m] using h⟩
    let S := pieceIdeal G I (D*m)
    let L := ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (G (D*m)).subtype)
    let f := S.liftQ L (by intro z hz; exact Ideal.Quotient.eq_zero_iff_mem.mpr hz)
    have li : LinearIndependent K (fun k : s => S.mkQ (v k)) := by
      apply LinearIndependent.of_comp f
      have h := ((MvPolynomial.basisMonomials ι K).linearIndependent.comp
        (fun k : s => k.val) Subtype.val_injective).map'
        (MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (x i))).toLinearMap
        (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp ind))
      convert h using 1
      ext k
      change Ideal.Quotient.mk I (∏ i, x i ^ k.val i) = MvPolynomial.aeval _
        ((MvPolynomial.basisMonomials ι K) k.val)
      simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
    have count := li.fintype_card_le_finrank
    change Fintype.card s ≤ pieceRank G I (D*m) at count
    simp only [s, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ] at count
    simp only [freeSeries, PowerSeries.coeff_expand_mul, quotientSeries, PowerSeries.coeff_mk]
    cases he : Fintype.card ι with
    | zero =>
      rw [PowerSeries.invOneSubPow_zero]
      by_cases mm : m = 0
      · subst m; simpa [he] using count
      · simp [PowerSeries.coeff_one, mm]
    | succ r =>
      simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
      rw [he, show r+1+m-1 = r+m by omega] at count
      rw [Nat.choose_symm_add]
      exact_mod_cast count
  · simp [freeSeries, PowerSeries.coeff_expand_of_not_dvd _ _ _ dvd, quotientSeries]
/-- A common power makes homogeneous transcendence-basis elements have a
single positive weight, without changing their algebraic independence. -/
theorem equal_degree_basis {K A ι : Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
    (G : ℕ → Submodule K A) [GradedRing G] (I : Ideal A) [I.IsPrime]
    (x : ι → A) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ∈ G (w i))
    (generates : Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (x i)) = ⊤) :
    ∃ (D : ℕ) (y : Fin ((Algebra.trdeg K (A ⧸ I)).toNat) → A), 0 < D ∧
      (∀ i, y i ∈ G D) ∧ AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) := by
  classical
  let z := fun i => Ideal.Quotient.mk I (x i)
  have gen : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) (A ⧸ I) := by
    rw [show Algebra.adjoin K (Set.range z) = ⊤ from generates]
    exact ⟨fun a => (isIntegral_algebraMap (x := (⟨a,trivial⟩ : (⊤ : Subalgebra K (A ⧸ I))))).isAlgebraic⟩
  obtain ⟨s, sub, basis⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range z)
  let _ : Fintype s := ((Set.finite_range z).subset sub).fintype
  have card : Fintype.card s = (Algebra.trdeg K (A ⧸ I)).toNat := by
    simpa using congrArg Cardinal.toNat basis.cardinalMk_eq_trdeg
  let e := (Fintype.equivFinOfCardEq card).symm
  let j (i : Fin ((Algebra.trdeg K (A ⧸ I)).toNat)) : ι := (sub (e i).2).choose
  have je (i) : z (j i) = (e i).val := (sub (e i).2).choose_spec
  have ind : AlgebraicIndependent K (fun i => z (j i)) := by
    simp_rw [je]
    exact basis.1.comp e e.injective
  let D := ∏ i, w i
  have pos : 0 < D := Finset.prod_pos fun i _ => hw i
  let b := fun i => D / w (j i)
  have wb (i) : b i * w (j i) = D :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have bn (i) : b i ≠ 0 := by
    intro h
    have := wb i
    rw [h, zero_mul] at this
    omega
  refine ⟨D,fun i => (x (j i)) ^ (b i),pos,?_,?_⟩
  · intro i
    have eq : b i • w (j i) = D := by simpa [nsmul_eq_mul] using wb i
    exact eq ▸ SetLike.pow_mem_graded (b i) (hx (j i))
  · have h := ind.polynomial_aeval_of_transcendental (f := fun i => (X : Polynomial K) ^ b i)
      (fun i => Polynomial.transcendental ((X : Polynomial K) ^ b i) (by simpa using bn i) (by simp))
    simpa [z] using h
theorem HasWeightedPresentation.sub {H S : Series} (hh : HasWeightedPresentation H)
    (hs : HasWeightedPresentation S) : HasWeightedPresentation (H-S) := by
  obtain ⟨u,P,hu,ep⟩ := hh
  obtain ⟨v,Q,hv,eq⟩ := hs
  refine ⟨u++v, weightDen v * P - weightDen u * Q, ?_, ?_⟩
  · simpa only [List.mem_append, or_imp, forall_and] using And.intro hu hv
  · have hd : weightDen (u++v) = weightDen u * weightDen v := by simp [weightDen]
    rw [hd]
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, ← ep, ← eq]
    ring

/-- A homogeneous prime quotient has a pole of order exactly its
transcendence degree, with a strictly positive coefficient. -/
theorem prime_quotient_degree {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] [Algebra.FiniteType K A] [Fintype ι]
    (G : ℕ → Submodule K A) [GradedRing G] [∀ i, FiniteDimensional K (G i)]
    (I : Ideal A) [I.IsPrime] (hI : I.IsHomogeneous G)
    (x : ι → A) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (hx : ∀ i, x i ∈ G (w i))
    (generates : Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (x i)) = ⊤) :
    ∃ (F : QF) (a : ℚ), Represents (quotientSeries G I) F ∧ Leading (primeDimension K I) F a ∧ 0 < a := by
  classical
  let r := primeDimension K I
  obtain ⟨F,a,rep,lead⟩ := quotient_pole_bound G r I hI (by
    intro P hp le
    rcases le.eq_or_lt with same | lt
    · subst P; exact le_rfl
    · exact (prime_dimension_lt (K := K) inferInstance hp lt).le)
  obtain ⟨D,y,hd,hy,ind⟩ := equal_degree_basis G I x w hw hx generates
  have cmp (i) := free_series_le G I D hd.ne' y hy ind i
  have hfree := weighted_free (List.replicate r D) (fun n hn => (List.eq_of_mem_replicate hn) ▸ hd)
  have wf : Leading r (((1-q^D)⁻¹)^r) (((D : ℚ)⁻¹)^r) := by simpa using hfree
  let S := freeSeries D r hd.ne'
  have ps : HasWeightedPresentation S := free_series_presentation D r hd.ne'
  have rf : Represents S (((1-q^D)⁻¹)^r) := free_series_rep D r hd.ne'
  have rd : Represents (quotientSeries G I - S) (F - ((1-q^D)⁻¹)^r) := by
    unfold Represents at *
    rw [map_sub,rep,rf,map_sub]
  have nn := leading_nonnegative (H := quotientSeries G I - S)
    (fun n => by rw [map_sub]; exact sub_nonneg.mpr (by simpa [S, r, primeDimension] using cmp n))
    ((quotient_rational G I hI).sub ps) rd (lead.sub wf)
  refine ⟨F,a,rep,lead,?_⟩
  have pos : 0 < ((D : ℚ)⁻¹)^r := pow_pos (inv_pos.mpr (by exact_mod_cast hd)) _
  linarith

/-- Exact pole order and a positive leading coefficient for a positively
weighted polynomial ring modulo any homogeneous prime. -/
theorem weighted_prime_degree {K ι : Type} [Field K] [Fintype ι] (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial ι K)) [I.IsPrime]
    (closed : ∀ p ∈ I, ∀ m, MvPolynomial.weightedHomogeneousComponent w m p ∈ I) :
    ∃ (F : QF) (a : ℚ), Represents (quotientSeries (MvPolynomial.weightedHomogeneousSubmodule K w) I) F ∧
      Leading (primeDimension K I) F a ∧ 0 < a := by
  classical
  let G := MvPolynomial.weightedHomogeneousSubmodule K w
  let _ : GradedAlgebra G := MvPolynomial.weightedGradedAlgebra K w
  let _ (n : ℕ) : FiniteDimensional K (G n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg K w (fun i => (hw i).ne') n)
  have hi : I.IsHomogeneous G := by
    intro m p hp
    exact MvPolynomial.weightedDecomposition.decompose'_apply K w p m ▸ closed p hp m
  apply prime_quotient_degree G I hi (fun i => MvPolynomial.X i) w hw
  · exact MvPolynomial.isWeightedHomogeneous_X K w
  · let f := Ideal.Quotient.mkₐ K I
    rw [Algebra.adjoin_range_eq_range_aeval]
    change (MvPolynomial.aeval (f ∘ MvPolynomial.X)).range = ⊤
    rw [← MvPolynomial.aeval_unique f]
    rw [AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K I

theorem HasWeightedPresentation.shift {S : Series} (hs : HasWeightedPresentation S) (a : ℕ) :
    HasWeightedPresentation (PowerSeries.X ^ a * S) := by
  have h := (HasWeightedPresentation.poly 0).add_shift hs a
  simpa using h

theorem Represents.sub {S T : Series} {F G : QF} (s : Represents S F) (t : Represents T G) :
    Represents (S-T) (F-G) := by unfold Represents at *; rw [map_sub,s,t,map_sub]

theorem Represents.shift {S : Series} {F : QF} (h : Represents S F) (n : ℕ) :
    Represents (PowerSeries.X^n * S) (q^n*F) := by
  unfold Represents at *
  simp [map_mul,map_pow,expansion_X,h]

theorem HasWeightedPresentation.bounded {S : Series} (hs : HasWeightedPresentation S) :
    ∃ d, BoundedPole d S := by
  obtain ⟨w,P,hw,hp⟩ := hs
  let D := weightDen w
  have pos := unitProduct_eval_pos w hw
  have nu : unitProduct w ≠ 0 := fun h => pos.ne' (by simp [h])
  have nd : D ≠ 0 := by
    rw [show D = _ from weighted_den_factor w]
    exact mul_ne_zero (pow_ne_zero _ (by
      intro h; have := congrArg (Polynomial.eval (0 : ℚ)) h; simp at this)) nu
  let F := GradedDegree.poly P / GradedDegree.poly D
  refine ⟨w.length,F, P.eval 1 * ((unitProduct w).eval 1)⁻¹,?_,?_⟩
  · unfold Represents F
    rw [map_div₀, expansion_poly, expansion_poly, div_eq_iff]
    · rw [← map_mul,mul_comm S]; exact congrArg seriesMap hp.symm
    · exact (map_ne_zero_iff seriesMap (IsFractionRing.injective Series SeriesField)).mpr
        (by simpa using nd)
  · have e : (1-q)^w.length * F = GradedDegree.poly P * (GradedDegree.poly (unitProduct w))⁻¹ := by
      unfold F D
      rw [weighted_den_factor]
      simp only [map_mul,map_pow,map_sub,map_one,RatFunc.algebraMap_X]
      field_simp [one_sub_q_ne,RatFunc.algebraMap_ne_zero nu]
    unfold Leading
    rw [e]
    exact (Regular.ofPoly P).mul ((Regular.ofPoly _).inv pos.ne')

theorem Leading.drop_zero {e : ℕ} {F : QF} (h : Leading (e+1) F 0) : ∃ a, Leading e F a := by
  obtain ⟨A,B,hB,eq,ev⟩ := h
  have z : A.eval 1 = 0 := by simpa using ev
  obtain ⟨T,ht⟩ := (Polynomial.dvd_iff_isRoot.mpr z : X - C 1 ∣ A)
  refine ⟨(-T).eval 1 / B.eval 1, -T,B,hB,?_,by field_simp⟩
  apply mul_left_cancel₀ one_sub_q_ne
  rw [← mul_assoc, ← mul_assoc, ← pow_succ', eq, ht]
  simp
  ring

theorem coefficient_leading_mono {H S : Series} {F G : QF} {d : ℕ} {a b : ℚ}
    (ph : HasWeightedPresentation H) (ps : HasWeightedPresentation S)
    (rf : Represents H F) (rg : Represents S G) (hf : Leading d F a) (hg : Leading d G b)
    (cmp : ∀ i, H.coeff i ≤ S.coeff i) : a ≤ b := by
  exact sub_nonneg.mp (leading_nonnegative (H := S-H)
    (fun i => by rw [map_sub]; exact sub_nonneg.mpr (cmp i)) (ps.sub ph) (rg.sub rf) (hg.sub hf))

theorem bounded_of_le {H S : Series} {d : ℕ}
    (ph : HasWeightedPresentation H) (ps : HasWeightedPresentation S) (upper : BoundedPole d S)
    (nonneg : ∀ i, 0 ≤ H.coeff i) (cmp : ∀ i, H.coeff i ≤ S.coeff i) : BoundedPole d H := by
  obtain ⟨e,he⟩ := ph.bounded
  by_cases le : e ≤ d
  · exact he.raise le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
  rw [hk] at he
  clear hk le
  induction k with
  | zero => simpa using he
  | succ k ih =>
    obtain ⟨F,a,rf,h⟩ := he
    obtain ⟨G,b,rg,u⟩ := upper.raise (Nat.le_add_right d k)
    have ha := leading_nonnegative nonneg ph rf h
    have ub := coefficient_leading_mono ph ps rf rg h u.weaken cmp
    have az : a = 0 := by linarith
    obtain ⟨c,hc⟩ := Leading.drop_zero (e := d+k) (az ▸ h)
    exact ih ⟨F,c,rf,hc⟩

/-- A torsion-free slice lies between a free span and its shift. Degreewise
injectivity in the two directions thus gives the same pole coefficient. -/
theorem rank_sandwich {H S : Series} {d k : ℕ} {G : QF} {a : ℚ}
    (ph : HasWeightedPresentation H) (ps : HasWeightedPresentation S) (rg : Represents S G)
    (hs : Leading d G a) (nonneg : ∀ n, 0 ≤ H.coeff n)
    (lower : ∀ n, S.coeff n ≤ H.coeff n)
    (upper : ∀ n, (PowerSeries.X^k * H).coeff n ≤ S.coeff n) :
    ∃ F, Represents H F ∧ Leading d F a := by
  obtain ⟨e,F,b,rf,lb⟩ := ph.bounded
  have rsp := rf.shift k
  have nn (n) : 0 ≤ (PowerSeries.X^k * H).coeff n := by
    rw [PowerSeries.coeff_X_pow_mul']; split <;> simp [nonneg]
  obtain ⟨T,c,rt,lc⟩ := bounded_of_le (ph.shift k) ps ⟨G,a,rg,hs⟩ nn upper
  have ts : T = q^k*F := expansion.injective (rt.trans rsp.symm)
  have shifted := lc.shift (-(k : ℤ))
  have pole : Leading d F c := by simpa [ts,zpow_neg,inv_mul_cancel_left₀ (pow_ne_zero k (RatFunc.X_ne_zero : q ≠ 0))] using shifted
  have h₁ := coefficient_leading_mono ps ph rg rf hs pole lower
  have h₂ := coefficient_leading_mono (ph.shift k) ps rt rg lc hs upper
  exact ⟨F,rf,h₁.antisymm h₂ ▸ pole⟩


/-- Hilbert series of a free graded span with the listed generator weights. -/
def freeSpanSeries (S : Series) (w : List ℕ) : Series :=
  (w.map fun n => PowerSeries.X ^ n * S).sum

theorem freeSpan_data {S : Series} {G : QF} {d : ℕ} {a : ℚ}
    (ps : HasWeightedPresentation S) (rg : Represents S G) (hg : Leading d G a) (w : List ℕ) :
    HasWeightedPresentation (freeSpanSeries S w) ∧ ∃ F, Represents (freeSpanSeries S w) F ∧
      Leading d F ((w.length : ℚ) * a) := by
  induction w with
  | nil =>
    simp only [freeSpanSeries,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul]
    exact ⟨by simpa using HasWeightedPresentation.poly 0,0,by simp [Represents],Leading.zero d⟩
  | cons n w ih =>
    obtain ⟨p,F,rf,h⟩ := ih
    refine ⟨?_,q ^ n * G + F,?_,?_⟩
    · simpa [freeSpanSeries,add_comm] using p.add_shift ps n
    · change expansion (q ^ n * G + F) = seriesMap (PowerSeries.X ^ n * S + freeSpanSeries S w)
      rw [map_add,show expansion (q^n*G) = _ from rg.shift n,show expansion F = _ from rf,map_add]
    · have h' : Leading d (q^n*G) a := by simpa using hg.shift (n : ℤ)
      convert h'.add h using 1
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

/-- Fixed slice form of (5). The two inequalities express the free span
inside the slice and the image of the slice in that span after multiplication
by a common homogeneous denominator. The ambient dimension may exceed the
base dimension. -/
theorem slice_degree {H S : Series} {G : QF} {d D k : ℕ} {a : ℚ}
    (ph : HasWeightedPresentation H) (ps : HasWeightedPresentation S) (rep : Represents S G)
    (degree : Leading d G a) (dims : d ≤ D) (weights : List ℕ)
    (nonneg : ∀ i, 0 ≤ H.coeff i)
    (inside : ∀ i, (freeSpanSeries S weights).coeff i ≤ H.coeff i)
    (clear : ∀ i, (PowerSeries.X^k * H).coeff i ≤ (freeSpanSeries S weights).coeff i) :
    ∃ F, Represents H F ∧ Leading D F (if d = D then (weights.length : ℚ) * a else 0) := by
  obtain ⟨p,T,rt,lt⟩ := freeSpan_data ps rep degree weights
  obtain ⟨F,rf,hf⟩ := rank_sandwich ph p rt lt nonneg inside clear
  refine ⟨F,rf,?_⟩
  rcases dims.eq_or_lt with same | below
  · subst D; simpa using hf
  · rw [if_neg below.ne]
    have lift0 (l : ℕ) : Leading (d+1+l) F 0 := by
      induction l with
      | zero => exact hf.weaken
      | succ l ih => exact ih.weaken
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le below
    exact hl ▸ lift0 l

/-- Length of the localized homogeneous quotient. At a minimal prime this
is the generic multiplicity of the corresponding component. -/
def localizedLength {A : Type*} [CommRing A] (T : Submonoid A) (I : Ideal A) : ℕ∞ :=
  Module.length (Localization T) (LocalizedModule T (A ⧸ I))

theorem localizedLength_cut {A : Type*} [CommRing A] (T : Submonoid A) (I : Ideal A) (x : A) :
    localizedLength T I = localizedLength T (I.colon {x}) + localizedLength T (I ⊔ Ideal.span {x}) := by
  let C := I.colon {x}
  let J := I ⊔ Ideal.span {x}
  let m := I.mkQ.comp (LinearMap.mulRight A x)
  have ker : m.ker = C := by
    ext z
    change I.mkQ (z*x) = 0 ↔ z ∈ I.colon {x}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_colon_singleton, smul_eq_mul]
  let f := C.liftQ m ker.ge
  let g := (Ideal.Quotient.factorₐ A (show I ≤ J from le_sup_left)).toLinearMap
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot _ _ _ ker.le
  have surj : Function.Surjective g := Ideal.Quotient.factor_surjective (show I ≤ J from le_sup_left)
  have ex : Function.Exact f g := by
    intro z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · intro hr
      have mem : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hr
      obtain ⟨b,hb,y,hy,e⟩ := Submodule.mem_sup.mp mem
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨Ideal.Quotient.mk C a,?_⟩
      change Ideal.Quotient.mk I (a*x) = Ideal.Quotient.mk I r
      rw [← e,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,zero_add]
    · rintro ⟨y,e⟩
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← e]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,rfl⟩))
  exact Module.length_eq_add_of_exact (LocalizedModule.map T f) (LocalizedModule.map T g)
    (LocalizedModule.map_injective T f inj) (LocalizedModule.map_surjective T g surj)
    (LocalizedModule.map_exact T f g ex)

theorem localizedLength_eq {A : Type*} [CommRing A] (T : Submonoid A) (I : Ideal A) :
    localizedLength T I =
      Module.length (Localization T) (Localization T ⧸ I.map (algebraMap A (Localization T))) := by
  let S := Localization T
  let m := Algebra.linearMap A S
  let J := I.localized' S T m
  have eq : J = I.map (algebraMap A S) := by
    unfold J m
    rw [Ideal.map,Ideal.span,Submodule.localized'_eq_span,Algebra.coe_linearMap]
  let f := I.toLocalizedQuotient' S T m
  have := IsLocalization.linearMap_compatibleSMul T
  let e : (S ⧸ J) ≃ₗ[S] LocalizedModule T (A ⧸ I) :=
    (IsLocalizedModule.linearEquiv T f (LocalizedModule.mkLinearMap _ _)).restrictScalars S
  exact e.symm.length_eq.trans (Submodule.quotEquivOfEq _ _ eq).length_eq

theorem localizedLength_self {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    localizedLength P.primeCompl P = 1 := by
  rw [localizedLength_eq, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
  infer_instance

theorem localizedLength_outside {A : Type*} [CommRing A] {P Q : Ideal A} [P.IsPrime]
    (out : ¬Q ≤ P) : localizedLength P.primeCompl Q = 0 := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp out
  have sub : Subsingleton (LocalizedModule P.primeCompl (A ⧸ Q)) := by
    apply LocalizedModule.subsingleton_iff.mpr
    intro a
    refine ⟨x,nx,?_⟩
    change Ideal.Quotient.mk Q x * a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_mul]
  exact Module.length_eq_zero

def PrimeFactorList {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι]
    (G : ι → Submodule K A) [GradedRing G]
    (I : Ideal A) (L : List (ι × Ideal A)) : Prop :=
      (∀ p ∈ L, I ≤ p.2 ∧ p.2.IsHomogeneous G ∧ p.2.IsPrime) ∧
      (∀ i, pieceRank G I i = (L.map (fun p => pieceRank G p.2 (i-p.1))).sum) ∧
      ∀ T : Submonoid A, localizedLength T I = (L.map (fun p => localizedLength T p.2)).sum

/-- One finite list computes both the graded pieces and all the localized
lengths of R/I. The grading group permits negative shifts and both projective
and scalar degrees, by using their lexicographic product. -/
theorem prime_factors {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι] [IsNoetherianRing A]
    (G : ι → Submodule K A) [GradedRing G] [∀ i, FiniteDimensional K (G i)]
    (I : Ideal A) (hi : I.IsHomogeneous G) : ∃ L, PrimeFactorList G I L := by
  refine homogeneous_prime_induction G (fun J => ∃ L, PrimeFactorList G J L) ?_ ?_ ?_ I hi
  · refine ⟨[],by simp,?_,?_⟩
    · intro i
      have top : pieceIdeal G ⊤ i = ⊤ := top_unique fun _ _ => trivial
      have e := (Submodule.quotEquivOfEq _ _ top).finrank_eq
      have dim := (⊤ : Submodule K (G i)).finrank_quotient_add_finrank
      rw [finrank_top] at dim
      exact e.trans (by simp; omega)
    · intro T
      let _ : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.length_eq_zero
  · intro P hp prime
    exact ⟨[(0,P)],by simpa using And.intro hp prime,by simp,by simp⟩
  · intro I j x hI hx hJ hC
    obtain ⟨U,pu,gu,lu⟩ := hJ
    obtain ⟨V,pv,gv,lv⟩ := hC
    let shift : ι × Ideal A → ι × Ideal A := fun p => (j+p.1,p.2)
    refine ⟨U ++ V.map shift,?_,?_,?_⟩
    · intro p h
      rcases List.mem_append.mp h with u | v
      · obtain ⟨le, hp⟩ := pu p u
        exact ⟨le_sup_left.trans le,hp⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
        obtain ⟨le,hp⟩ := pv q hq
        exact ⟨fun z hz => le (Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hz)),hp⟩
    · intro i
      have e := piece_divisor G hI (i-j) hx
      rw [sub_add_cancel, gu, gv] at e
      simpa only [List.map_append, List.map_map, List.sum_append, Function.comp_def, shift,
        sub_add_eq_sub_sub] using e.symm
    · intro T
      rw [localizedLength_cut T I x, lu, lv]
      simp [shift,Function.comp_def,add_comm]

/-- At a minimal prime, every prime quotient in the common list contributes
one exactly when its prime is the specified component. -/
theorem PrimeFactorList.multiplicity {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup ι] [LinearOrder ι] [IsOrderedAddMonoid ι] [DecidableEq (Ideal A)]
    {G : ι → Submodule K A} [GradedRing G] {I P : Ideal A} [P.IsPrime]
    {L : List (ι × Ideal A)} (hL : PrimeFactorList G I L) (hp : I.IsMinimalPrime P) :
    localizedLength P.primeCompl I = ((L.filter (fun q => q.2 = P)).length : ℕ∞) := by
  obtain ⟨le,ranks,lengths⟩ := hL
  rw [lengths]
  have term (q) (hq : q ∈ L) :
      localizedLength P.primeCompl q.2 = if q.2 = P then 1 else 0 := by
    by_cases eq : q.2 = P
    · simp [eq,localizedLength_self]
    · rw [if_neg eq]
      apply localizedLength_outside
      intro below
      obtain ⟨inc,_,prime⟩ := le q hq
      exact eq (below.antisymm (hp.2 ⟨prime,inc⟩ below))
  clear lengths ranks le
  induction L with
  | nil => simp
  | cons q qs ih =>
    have e := term q (by simp)
    have t := ih (fun p h => term p (by simp [h]))
    by_cases eq : q.2 = P <;> simp_all [add_comm]


end

end OMA.S_arxiv_2608_17378.GradedDegree
