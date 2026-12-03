import OMAStatements.S_arxiv_2511_01436

namespace XiongBernoulli

def IsPInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (a : ℚ) / b

def ModEqP (p : ℕ) (q : ℚ) (r : ZMod p) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (a : ℚ) / b ∧ (a : ZMod p) = b * r

variable {p : ℕ} [Fact p.Prime] {x y : ℚ} {r s : ZMod p}

private theorem den_ok {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ZMod p) ≠ 0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb

omit [Fact p.Prime] in
private theorem den_rat {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  exact_mod_cast (fun h => hb (h ▸ dvd_zero _) : b ≠ 0)

omit [Fact p.Prime] in
theorem ModEqP.isPInt (h : ModEqP p x r) : IsPInt p x := by
  obtain ⟨a,b,hb,hx,_⟩ := h
  exact ⟨a,b,hb,hx⟩

theorem ModEqP.unique (h : ModEqP p x r) (h' : ModEqP p x s) : r = s := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,he,hc⟩ := h'
  have hz : a * d = c * b := by exact_mod_cast (div_eq_div_iff (den_rat hb) (den_rat hd)).mp he
  have hm : (a : ZMod p)*d = c*b := by exact_mod_cast congrArg (Int.castRingHom (ZMod p)) hz
  rw [ha,hc] at hm
  exact mul_left_cancel₀ (mul_ne_zero (den_ok hb) (den_ok hd)) (by linear_combination hm : (b : ZMod p) * d * r = b * d * s)

theorem ModEqP.intCast (a : ℤ) : ModEqP p a (a : ZMod p) :=
  ⟨a, 1, by exact_mod_cast (Fact.out : p.Prime).not_dvd_one, by simp, by simp⟩

private theorem den_mul {b d : ℤ} (hb : ¬ (p : ℤ) ∣ b) (hd : ¬ (p : ℤ) ∣ d) :
    ¬ (p : ℤ) ∣ b * d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
  exact mul_ne_zero (den_ok hb) (den_ok hd)

theorem ModEqP.add (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x+y) (r+s) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,rfl,hc⟩ := h'
  refine ⟨a*d+c*b,b*d,den_mul hb hd,?_,?_⟩
  · push_cast
    field_simp [den_rat hb, den_rat hd]
  · push_cast
    rw [ha,hc]
    ring

theorem ModEqP.neg (h : ModEqP p x r) : ModEqP p (-x) (-r) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  exact ⟨-a,b,hb,by simp [neg_div],by simp [ha]⟩

theorem ModEqP.sub (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x-y) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem ModEqP.mul (h : ModEqP p x r) (h' : ModEqP p y s) : ModEqP p (x*y) (r*s) := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  obtain ⟨c,d,hd,rfl,hc⟩ := h'
  exact ⟨a*c,b*d,den_mul hb hd,by push_cast; ring,by push_cast; rw [ha,hc]; ring⟩

theorem ModEqP.inv (h : ModEqP p x r) (hr : r ≠ 0) : ModEqP p x⁻¹ r⁻¹ := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  refine ⟨b,a,?_,by simp,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,ha]
    exact mul_ne_zero (den_ok hb) hr
  · simp [ha,hr]

theorem ModEqP.div (h : ModEqP p x r) (h' : ModEqP p y s) (hs : s ≠ 0) :
    ModEqP p (x/y) (r/s) := by simpa [div_eq_mul_inv] using h.mul (h'.inv hs)

theorem ModEqP.ne_zero (h : ModEqP p x r) (hr : r ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hr (h.unique (by simpa using ModEqP.intCast (p := p) 0))

theorem ModEqP.dvd_num (h : ModEqP p x 0) :
    ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ x = (a : ℚ)/b ∧ (p : ℤ) ∣ a := by
  obtain ⟨a,b,hb,hx,ha⟩ := h
  exact ⟨a,b,hb,hx,(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (by simpa using ha)⟩

def lamQ (k : ℕ) : ℚ := -(4 * (k : ℚ)) / bernoulli (2 * k)

def voronoiSum (p g e : ℕ) : ZMod p :=
  ∑ u ∈ Finset.Ico 1 p, (((g * u) / p : ℕ) : ZMod p) * ((g * u : ZMod p) ^ (e-1))
private theorem bern_3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_4 : bernoulli 4 = -1/30 := by
  have h := sum_bernoulli 5
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3] at h
  linarith

private theorem bern_5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_6 : bernoulli 6 = 1/42 := by
  have h := sum_bernoulli 7
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3, bern_4, bern_5] at h
  linarith

private theorem bern_7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_8 : bernoulli 8 = -1/30 := by
  have h := sum_bernoulli 9
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3, bern_4, bern_5, bern_6, bern_7] at h
  linarith

private theorem bern_9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_10 : bernoulli 10 = 5/66 := by
  have h := sum_bernoulli 11
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3, bern_4, bern_5, bern_6, bern_7, bern_8, bern_9] at h
  linarith

private theorem bern_11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_12 : bernoulli 12 = -691/2730 := by
  have h := sum_bernoulli 13
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3, bern_4, bern_5, bern_6, bern_7, bern_8, bern_9, bern_10, bern_11] at h
  linarith

private theorem bern_13 : bernoulli 13 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bern_14 : bernoulli 14 = 7/6 := by
  have h := sum_bernoulli 15
  norm_num [Finset.sum_range_succ, Nat.choose, bern_3, bern_4, bern_5, bern_6, bern_7, bern_8, bern_9, bern_10, bern_11, bern_12, bern_13] at h
  linarith

theorem lamQ_1 : lamQ 1 = -24 := by norm_num [lamQ]

theorem lamQ_2 : lamQ 2 = 240 := by norm_num [lamQ, bern_4]

theorem lamQ_3 : lamQ 3 = -504 := by norm_num [lamQ, bern_6]

theorem lamQ_4 : lamQ 4 = 480 := by norm_num [lamQ, bern_8]

theorem lamQ_5 : lamQ 5 = -264 := by norm_num [lamQ, bern_10]

theorem lamQ_7 : lamQ 7 = -24 := by norm_num [lamQ, bern_14]

theorem sigma_mod_p {i k k0 : ℕ} (hi : i < p) (hk : 0 < k) (hk0 : 0 < k0)
    (he : 2*k ≡ 2*k0 [MOD p-1]) :
    (ArithmeticFunction.sigma (2*k-1) i : ZMod p) = (ArithmeticFunction.sigma (2*k0-1) i : ZMod p) := by
  simp only [ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : (d : ZMod p) ≠ 0 := by
    apply mt (ZMod.natCast_eq_zero_iff d p).mp
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_mem_divisors hd) ((Nat.divisor_le hd).trans_lt hi)
  have he' : (2*k-1) ≡ (2*k0-1) [MOD p-1] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k),Nat.sub_add_cancel (by omega : 1 ≤ 2*k0)] using he
  rw [← pow_mod_orderOf,← pow_mod_orderOf (d : ZMod p) (2*k0-1)]
  exact congrArg _ (he'.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)))
theorem ModEqP.natCast (a : ℕ) : ModEqP p a (a : ZMod p) := by
  simpa only [Int.cast_natCast] using ModEqP.intCast (p := p) (a : ℤ)

theorem ModEqP.sum {ι : Type*} (S : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (h : ∀ i ∈ S, ModEqP p (f i) (g i)) : ModEqP p (S.sum f) (S.sum g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ModEqP.intCast (p := p) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private theorem pow_div_zero {m a : ℕ} (ha : 0 < a) (hv : padicValNat p a < m) :
    ModEqP p ((p : ℚ)^m/a) 0 := by
  let v := padicValNat p a
  obtain ⟨b,hb⟩ : p^v ∣ a := pow_padicValNat_dvd
  have hn : ¬ p ∣ b := by
    rintro ⟨c,hc⟩
    exact pow_succ_padicValNat_not_dvd (p := p) ha.ne' ⟨c,by simpa [v,pow_succ,mul_assoc,hc] using hb⟩
  have he : m = v + ((m-v-1)+1) := by dsimp [v]; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℤ)^((m-v-1)+1),(b : ℤ),by exact_mod_cast hn,?_,?_⟩
  · conv_lhs => rw [he,hb,pow_add,Nat.cast_mul,Nat.cast_pow]
    push_cast
    field_simp [hp0]
  · simp

omit [Fact p.Prime] in
private theorem val_le_of_lt_pow {a n : ℕ} (ha : 0 < a) (h : a < p^(n+1)) :
    padicValNat p a ≤ n := by
  by_contra! h'
  have := Nat.le_of_dvd ha ((pow_dvd_pow p h').trans (pow_padicValNat_dvd (p := p) (n := a)))
  exact (not_lt_of_ge this h).elim

private theorem linear_bound (a p : ℕ) (hp : a < p) (ha : 0 < a) (n : ℕ) : n+a < p^(n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < p^(n+1) := Nat.pow_pos (by omega)
    nlinarith

/-- Dividing the binomial expansion by the exponent changes the denominator of its
higher terms to the term index. This remains valid when the prime divides the exponent. -/
private theorem taylor_step (hp : 2 < p) (m : ℕ) (z Q : ℤ) :
    ModEqP p (((((z : ℚ)+p*Q)^(m+1)-z^(m+1))/((m+1 : ℕ)* (p : ℚ))))
      ((Q : ZMod p)*z^m) := by
  let T (i : ℕ) : ℚ := ((p : ℚ)*Q)^i * z^(m+1-i) * (m+1).choose i
  have hsum : ((z : ℚ)+p*Q)^(m+1) = ∑ i ∈ Finset.range (m+2), T i := by
    rw [add_comm,add_pow]
  have hD : ((m+1 : ℕ) : ℚ)*(p : ℚ) ≠ 0 := by positivity
  have hsplit : (((z : ℚ)+p*Q)^(m+1)-z^(m+1))/((m+1 : ℕ)*(p : ℚ)) =
      (Q : ℚ)*z^m + ∑ j ∈ Finset.range m, T (j+2)/((m+1 : ℕ)*(p : ℚ)) := by
    rw [hsum,Finset.sum_range_succ',Finset.sum_range_succ',← Finset.sum_div]
    simp [T]
    field_simp
    ring
  rw [hsplit]
  convert (ModEqP.intCast (p := p) (Q*z^m)).add
    (ModEqP.sum (Finset.range m) (fun j => T (j+2)/((m+1 : ℕ)*(p : ℚ))) (fun _ => 0) ?_) using 1
  · push_cast; rfl
  · simp
  intro j _
  have hv := val_le_of_lt_pow (p := p) (by omega : 0 < j+2) (linear_bound 2 p hp (by decide) j)
  have hc : ((m+1 : ℕ) : ℚ) * m.choose (j+1) = ((m+1).choose (j+2) : ℚ)*(j+2 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m (j+1)
  have hterm := (pow_div_zero (p := p) (m := j+1) (a := j+2) (by omega) (by omega)).mul
    (ModEqP.intCast (p := p) (Q^(j+2)*z^(m+1-(j+2))*(m.choose (j+1) : ℤ)))
  convert hterm using 1
  · dsimp [T]
    push_cast at hc ⊢
    field_simp
    rw [mul_pow,pow_succ (p : ℚ) (j+1)]
    linear_combination (p : ℚ)^(j+1) * Q^(j+2) * z^(m-(j+1)) * (p : ℚ) * hc.symm
  · simp

private theorem residue_pow {a n m : ℕ} (ha : (a : ZMod p) ≠ 0) (he : n ≡ m [MOD p-1]) :
    (a : ZMod p)^n = (a : ZMod p)^m := by
  rw [← pow_mod_orderOf,← pow_mod_orderOf (a : ZMod p) m]
  exact congrArg _ (he.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)))

private theorem fermat_dvd (q : ℕ) (hq : 0 < q) (hqp : q < p) :
    (p : ℤ) ∣ (q : ℤ)^(p-1)-1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hn := mt (ZMod.natCast_eq_zero_iff q p).mp (Nat.not_dvd_of_pos_of_lt hq hqp)
  simp [ZMod.pow_card_sub_one_eq_one hn]

theorem pow_binomial_perturbation {q t : ℕ} (hp : 2 < p) (hq : 0 < q) (hqp : q < p) (ht : 0 < t) :
    let L := 1+padicValNat p t
    let Q := ((q : ℤ)^(p-1)-1)/p
    (p : ℤ) ∣ ((q : ℤ)^(p-1)-1) ∧
    ((q : ℤ)^(t*(p-1)) : ZMod (p^(L+1))) =
      1+((p : ZMod (p^(L+1)))*t)*(Q : ZMod (p^(L+1))) := by
  intro L Q
  have hf := fermat_dvd (p := p) q hq hqp
  refine ⟨hf,?_⟩
  have hQ : (p : ℤ)*Q = (q : ℤ)^(p-1)-1 := Int.mul_ediv_cancel' hf
  let A := (q : ℤ)^(t*(p-1))-1-(p : ℤ)*t*Q
  have hn : (t-1)+1=t := by omega
  have herr := (taylor_step hp (t-1) 1 Q).sub (ModEqP.intCast Q)
  have he : ModEqP p ((A : ℚ)/((t : ℚ)*p)) 0 := by
    have heq : (1 : ℚ)+p*Q = (q : ℚ)^(p-1) := by
      have hh : (p : ℚ)*Q = (q : ℚ)^(p-1)-1 := by exact_mod_cast hQ
      linarith
    convert herr using 1
    · simp only [Int.cast_one,hn,one_pow,heq,← pow_mul]
      dsimp [A]
      push_cast
      rw [Nat.mul_comm t (p-1)]
      field_simp
    · simp
  obtain ⟨a,b,hb,hab,c,hc⟩ := he.dvd_num
  have htp : (t : ℚ)*(p : ℚ) ≠ 0 := by positivity
  have hcross : A*b = a*((t : ℤ)*p) := by exact_mod_cast (div_eq_div_iff htp (den_rat hb)).mp hab
  obtain ⟨s,hs⟩ : p^padicValNat p t ∣ t := pow_padicValNat_dvd
  have hsi : (t : ℤ) = (p : ℤ)^padicValNat p t*s := by exact_mod_cast hs
  have hd : (p : ℤ)^(L+1) ∣ A*b := by
    refine ⟨c*s,?_⟩
    rw [hcross,hc,hsi]
    dsimp [L]
    rw [pow_succ,pow_add,pow_one]
    ring
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hA := ((hprime.coprime_iff_not_dvd.mpr hb).pow_left).dvd_of_dvd_mul_right hd
  have hz : (A : ZMod (p^(L+1))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hA)
  dsimp [A] at hz
  push_cast at hz ⊢
  linear_combination hz

theorem sigma_perturbation {i k0 t : ℕ} (hp : 2 < p) (hi : i < p) (hk0 : 0 < k0) (ht : 0 < t) :
    let k := k0 + ((p-1)/2)*t
    let L := 1+padicValNat p t
    let Y := ((ArithmeticFunction.sigma (2*k0-1+(p-1)) i : ℤ) - ArithmeticFunction.sigma (2*k0-1) i)/p
    (((ArithmeticFunction.sigma (2*k-1) i : ℤ) - ArithmeticFunction.sigma (2*k0-1) i : ℤ) : ZMod (p^(L+1))) =
      ((p : ZMod (p^(L+1)))*t)*(Y : ZMod (p^(L+1))) := by
  intro k L Y
  let e := 2*k0-1
  let Δ := (ArithmeticFunction.sigma (e+(p-1)) i : ℤ) - ArithmeticFunction.sigma e i
  have hpar := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hk : 2*k-1 = e+t*(p-1) := by
    have hh : 2*((p-1)/2)=p-1 := by obtain ⟨v,hv⟩ := hpar; omega
    dsimp [k,e]
    rw [Nat.mul_add,← Nat.mul_assoc,hh,Nat.mul_comm (p-1) t]
    omega
  have hdelta : Δ = ∑ q ∈ i.divisors, (q : ℤ)^e*((q : ℤ)^(p-1)-1) := by
    simp [Δ,ArithmeticFunction.sigma_apply,pow_add,mul_sub,Finset.sum_sub_distrib]
  have hdiv : (p : ℤ) ∣ Δ := by
    rw [hdelta]
    exact Finset.dvd_sum fun q hq => dvd_mul_of_dvd_right
      (fermat_dvd q (Nat.pos_of_mem_divisors hq) ((Nat.divisor_le hq).trans_lt hi)) _
  have hY : (p : ℤ)*Y = Δ := Int.mul_ediv_cancel' hdiv
  have hYZ : (p : ZMod (p^(L+1)))*(Y : ZMod (p^(L+1))) = (Δ : ZMod (p^(L+1))) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod (p^(L+1)))) hY
  rw [mul_right_comm, hYZ,hdelta,hk]
  change ((↑(ArithmeticFunction.sigma (e+t*(p-1)) i) - ↑(ArithmeticFunction.sigma e i) : ℤ) : ZMod (p^(L+1))) = _
  simp only [ArithmeticFunction.sigma_apply,Int.cast_sub,Int.cast_natCast,Nat.cast_sum,Nat.cast_pow,
    Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_one,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have ⟨hf,hm⟩ := pow_binomial_perturbation hp (Nat.pos_of_mem_divisors hq) ((Nat.divisor_le hq).trans_lt hi) ht
  let Q := ((q : ℤ)^(p-1)-1)/p
  have hQ : (p : ZMod (p^(L+1))) * (Q : ZMod (p^(L+1))) = (q : ZMod (p^(L+1)))^(p-1)-1 := by
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_pow,Int.cast_one,Q] using
      congrArg (fun z : ℤ => (z : ZMod (p^(L+1)))) (Int.mul_ediv_cancel' hf)
  push_cast at hm
  change (q : ZMod (p^(L+1)))^(e+t*(p-1)) - (q : ZMod (p^(L+1)))^e = _
  rw [pow_add (q : ZMod (p^(L+1))) e,hm,← hQ]
  dsimp [Q]
  ring

private theorem pow_remainder (n : ℕ) (x h : ℤ) :
    ∃ c : ℤ, (x+h)^(n+1) = x^(n+1) + (n+1 : ℕ)*x^n*h + h^2*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(n+1 : ℕ)*x^n + c*(x+h),?_⟩
    rw [pow_succ (x+h),hc]
    push_cast
    ring

private theorem sum_blocks {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range (a*b), f j) = ∑ h ∈ Finset.range a, ∑ i ∈ Finset.range b, f (i+b*h) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp [Nat.add_comm,Nat.mul_comm]

def powerSum (n P : ℕ) : ℤ := ∑ u ∈ Finset.range P, (u : ℤ)^n

/-- Expand in blocks. The quadratic remainder vanishes at the next precision,
and the linear terms cancel because the prime divides the sum of the block indices. -/
private theorem powerSum_step {n : ℕ} (hn : 0 < n) (hp : 2 < p) (m : ℕ) :
    (p : ℤ)^(m+2) ∣ powerSum n (p^(m+2)) - (p : ℤ)*powerSum n (p^(m+1)) := by
  let B := p^(m+1)
  let N := p^(m+2)
  have hn' : n-1+1=n := by omega
  have hb : p*B=N := (pow_succ' p (m+1)).symm
  have hz : (B : ZMod N)^2 = 0 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact (show N ∣ B^2 by dsimp [N,B]; rw [← pow_mul]; exact pow_dvd_pow _ (by omega))
  have hlin (i h : ℕ) :
      ((i+B*h : ℕ) : ZMod N)^n = (i : ZMod N)^n + ((n : ZMod N)*(i : ZMod N)^(n-1))*((B : ZMod N)*h) := by
    obtain ⟨c,hc⟩ := pow_remainder (n-1) i ((B : ℤ)*h)
    rw [hn'] at hc
    have hh := congrArg (fun z : ℤ => (z : ZMod N)) hc
    push_cast at hh hz ⊢
    simpa [mul_pow,hz] using hh
  have hhalf : p ∣ ∑ h ∈ Finset.range p, h := by
    have h := Finset.sum_range_id_mul_two p
    have hd : p ∣ (∑ h ∈ Finset.range p, h)*2 := h ▸ dvd_mul_right p _
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have hz' : (B : ZMod N) * ∑ h ∈ Finset.range p, (h : ZMod N) = 0 := by
    rw [← Nat.cast_sum,← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [← hb,Nat.mul_comm p B]
    exact Nat.mul_dvd_mul_left B hhalf
  have hs : ((powerSum n N : ℤ) : ZMod N) = (p : ZMod N)*((powerSum n B : ℤ) : ZMod N) := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    rw [show Finset.range N = Finset.range (p*B) from congrArg Finset.range hb.symm,sum_blocks,Finset.sum_comm]
    simp only [hlin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ← Finset.mul_sum,hz',mul_zero,add_zero]
  have hcast : ((powerSum n N-(p : ℤ)*powerSum n B : ℤ) : ZMod N) = 0 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using hs
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

theorem powerSum_prime_power {n : ℕ} (hn : 0 < n) (hp : 2 < p) (m : ℕ) :
    (p : ℤ)^(m+1) ∣ powerSum n (p^(m+1)) - (p : ℤ)^m*powerSum n p := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,ha⟩ := powerSum_step hn hp m
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    linear_combination ha + (p : ℤ)*hb

/-- Choose one exponent large enough for every lower Faulhaber coefficient and for
subsequent division by the exponent of the power sum. -/
private theorem high_faulhaber (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 2 ≤ m ∧ padicValNat p n < m ∧
      ModEqP p (((powerSum n (p^m) : ℤ) : ℚ)/((n : ℚ)*p^m)-bernoulli n/n) 0 := by
  let C (i : ℕ) := bernoulli i * (n+1).choose i / ((n+1 : ℕ)*(n : ℚ))
  let m := (Finset.range n).sup (fun i => padicValNat p (C i).den) + padicValNat p n + 2
  have hm : padicValNat p n < m := by dsimp [m]; omega
  refine ⟨m,by dsimp [m]; omega,hm,?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hsum : ((powerSum n (p^m) : ℤ) : ℚ)/((n : ℚ)*p^m)-bernoulli n/n =
      ∑ i ∈ Finset.range n, C i*((p : ℚ)^m)^(n-i) := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast,sum_range_pow,Finset.sum_range_succ,Nat.cast_pow,
      show n+1-n=1 by omega,Nat.choose_succ_self_right,pow_one,Nat.cast_add,Nat.cast_one]
    rw [add_div,Finset.sum_div]
    have hlast : bernoulli n * (↑n+1) * (p : ℚ)^m / (↑n+1) / (↑n*↑p^m) = bernoulli n/n := by field_simp
    rw [hlast,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,pow_succ]
    dsimp [C]; push_cast; field_simp
  rw [hsum]
  convert ModEqP.sum (p := p) (Finset.range n) _ (fun _ => 0) ?_ using 1
  · simp
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd : padicValNat p (C i).den < m := by
    have hh := Finset.le_sup (f := fun j => padicValNat p (C j).den) hi
    dsimp [m]; omega
  have he : padicValNat p (C i).den < m*(n-i) := by
    have := Nat.mul_le_mul_left m (by omega : 1 ≤ n-i)
    omega
  have h := (pow_div_zero (p := p) (C i).den_pos he).mul (ModEqP.intCast (C i).num)
  convert h using 1
  · rw [← pow_mul]
    conv_lhs => lhs; rw [← Rat.num_div_den (C i)]
    ring
  · simp

private theorem affine_perm {R : Type*} [AddCommMonoid R] (D g c : ℕ) [NeZero D]
    (hg : IsUnit (g : ZMod D)) (f : ℕ → R) :
    (∑ v ∈ Finset.range D, f ((g*v+c)%D)) = ∑ v ∈ Finset.range D, f v := by
  let G := (g : ZMod D)
  apply Finset.sum_bij' (fun v _ => (g*v+c)%D) (fun u _ => (G⁻¹*((u : ZMod D)-c)).val)
  · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos _))
  · intro _ _; exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro v hv
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right,G,← mul_assoc,
      ZMod.inv_mul_of_unit _ hg,one_mul,ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)]
  · intro u hu
    have hh : ((g*(G⁻¹*((u : ZMod D)-c)).val+c : ℕ) : ZMod D) = (u : ZMod D) := by
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,G,← mul_assoc,ZMod.mul_inv_of_unit _ hg,
        one_mul,sub_add_cancel]
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hu)] using congrArg ZMod.val hh
  · intro _ _; rfl

/-- Translation permutes the remainders. Summing dividend equals divisor times
quotient plus remainder then gives the exact change in the sum of quotients. -/
private theorem floor_shift (D g c : ℕ) [NeZero D] (hg : IsUnit (g : ZMod D)) :
    (∑ v ∈ Finset.range D, (g*v+c)/D) = (∑ v ∈ Finset.range D, (g*v)/D)+c := by
  have H (a : ℕ) := Finset.sum_congr (s₁ := Finset.range D) rfl (fun v _ => Nat.mod_add_div (g*v+a) D)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  have h (a : ℕ) := affine_perm D g a hg id
  simp only [id_eq] at h
  have h1 := H c
  have h0 := H 0
  rw [h] at h1 h0
  simp only [Nat.cast_id] at h1
  simp only [add_zero,mul_zero] at h0
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos D)
  rw [Nat.mul_add]
  omega

private theorem odd_power_sum (g n : ℕ) (hn : Odd n) (hp : 2 < p) :
    (∑ u ∈ Finset.range p, ((g*u : ℕ) : ZMod p)^n) = 0 := by
  have hunit : IsUnit ((p-1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    simp
  have h := affine_perm p (p-1) 0 hunit (fun u => ((g*u : ℕ) : ZMod p)^n)
  simp only [add_zero,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,
    Nat.cast_one,zero_sub,neg_one_mul,mul_neg,hn.neg_pow,Finset.sum_neg_distrib] at h
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  simp only [Nat.cast_mul]
  apply (mul_eq_zero.mp ?_).resolve_left h2
  linear_combination -h

/-- Write each index as a residue plus a multiple of the prime. The constant part
of the inner floor sum disappears against the odd power sum. -/
private theorem voronoi_refine {g : ℕ} (hg : 0 < g) (hgp : g<p) (hp : 2<p) (a e : ℕ) (ho : Odd (e-1)) :
    (∑ j ∈ Finset.range (p^(a+1)), ((g*j/(p^(a+1)) : ℕ) : ZMod p)*((g*j : ℕ) : ZMod p)^(e-1)) =
      voronoiSum p g e := by
  let D := p^a
  have hD : 0 < D := Nat.pow_pos (Fact.out : p.Prime).pos
  have : NeZero D := ⟨hD.ne'⟩
  have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)).symm
  have hunit : IsUnit (g : ZMod D) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right a)
  have heq : p^(a+1) = D*p := pow_succ _ _
  rw [heq,sum_blocks,Finset.sum_comm]
  have H (u : ℕ) : (∑ v ∈ Finset.range D, ((g*(u+p*v)/(D*p) : ℕ) : ZMod p)*
      ((g*(u+p*v) : ℕ) : ZMod p)^(e-1)) =
      (((∑ v ∈ Finset.range D, g*v/D : ℕ) : ZMod p)+(g*u/p : ℕ))*((g*u : ℕ) : ZMod p)^(e-1) := by
    have hid (v : ℕ) : g*(u+p*v)/(D*p) = (g*v+g*u/p)/D := by
      rw [Nat.mul_comm D p,← Nat.div_div_eq_div_mul,show g*(u+p*v)=g*u+p*(g*v) by ring,
        Nat.add_mul_div_left _ _ (by omega),Nat.add_comm (g*u/p)]
    simp only [hid,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,zero_mul,add_zero,← Finset.sum_mul,← Nat.cast_sum,
      floor_shift D g (g*u/p) hunit]
  simp_rw [H,add_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,odd_power_sum g (e-1) ho hp,mul_zero,zero_add,
    Finset.sum_range_eq_add_Ico _ (by omega : 0<p)]
  simp [voronoiSum]

private theorem scaled_bernoulli_dvd {k : ℕ} (hp : 2 < p) (hk : k > 0) (hd : p-1 ∣ 2*k) :
    ModEqP p ((p : ℚ)*bernoulli (2*k)) (-1) := by
  let n := 2*k
  have hn : n > 0 := by dsimp [n]; omega
  obtain ⟨m,hm,_,herr⟩ := high_faulhaber (p := p) n hn
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨b,hb⟩ := powerSum_prime_power hn hp a
  have hbase : ((powerSum n p : ℤ) : ZMod p) = -1 := by
    simp only [powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < p)]
    have hall (u : ℕ) (hu : u ∈ Finset.Ico 1 p) : (u : ZMod p)^n = 1 := by
      have hh := Finset.mem_Ico.mp hu
      have hunit := mt (ZMod.natCast_eq_zero_iff u p).mp (Nat.not_dvd_of_pos_of_lt hh.1 hh.2)
      obtain ⟨s,hs⟩ := hd
      simp [n,hs,pow_mul,ZMod.pow_card_sub_one_eq_one hunit]
    rw [Finset.sum_congr rfl hall]
    simp [hn.ne',Nat.cast_sub (by omega : 1 ≤ p)]
  have he := ((ModEqP.intCast (p := p) (powerSum n p)).add
    ((ModEqP.natCast p).mul (ModEqP.intCast b))).sub
    (((ModEqP.natCast p).mul (ModEqP.natCast n)).mul herr)
  convert he using 1
  · have hh : ((powerSum n (p^(a+1)) : ℤ) : ℚ) - (p : ℚ)^a * (powerSum n p : ℤ) = (p : ℚ)^(a+1)*b := by
      exact_mod_cast hb
    change (p : ℚ)*bernoulli n = _
    field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero,
      show (n : ℚ) ≠ 0 by positivity]
    simp only [Nat.succ_eq_add_one] at *
    linear_combination (p : ℚ)*hh
  · simp [hbase]

theorem lambda_mod_p_of_dvd {k : ℕ} (hp : 2 < p) (hk : 0 < k) (hd : (p-1) ∣ (2*k)) :
    bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k) 0 := by
  have h := scaled_bernoulli_dvd hp hk hd
  have hn := h.ne_zero (by simp)
  have hb : bernoulli (2*k) ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨hb,?_⟩
  have hv := ((ModEqP.natCast (p := p) (4*k)).neg.mul (ModEqP.natCast p)).div h (by simp)
  convert hv using 1
  · unfold lamQ
    push_cast
    field_simp [hb,(by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0)]
  · simp

theorem bernoulli_div_two_k_mod_p {g k k0 : ℕ} (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hlt : 2*k0 < p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (hu : (g : ZMod p)^(2*k0)-1 ≠ 0) :
    ModEqP p (bernoulli (2*k)/(2*(k : ℚ)))
      (voronoiSum p g (2*k0) * ((g : ZMod p)^(2*k0)-1)⁻¹) := by
  let n := 2*k
  have hn : 0 < n := by dsimp [n]; omega
  have hns : n-1+1=n := by omega
  have hgn := mt (ZMod.natCast_eq_zero_iff g p).mp (Nat.not_dvd_of_pos_of_lt hg hgp)
  have he' : (n-1) ≡ (2*k0-1) [MOD p-1] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [hns,Nat.sub_add_cancel (by omega : 1 ≤ 2*k0)] using he
  obtain ⟨m,hm,hv,herr⟩ := high_faulhaber (p := p) n hn
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let P := p^(a+1)
  have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hgp)).symm
  have hP : 0 < P := Nat.pow_pos (Fact.out : p.Prime).pos
  have : NeZero P := ⟨hP.ne'⟩
  have hunit : IsUnit (g : ZMod P) := (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right _)
  let F (u : ℕ) := (((g*u : ℕ) : ℚ)^n - ((g*u%P : ℕ) : ℚ)^n)/((n : ℚ)*P)
  let R (u : ℕ) := ((g*u/P : ℕ) : ZMod p)*((g*u : ℕ) : ZMod p)^(2*k0-1)
  have ht (u : ℕ) : ModEqP p (F u) (R u) := by
    let z := g*u%P
    let Q := g*u/P
    have hj : (z : ℤ)+(P : ℤ)*Q = (g*u : ℕ) := by exact_mod_cast Nat.mod_add_div (g*u) P
    obtain ⟨c,hc⟩ := pow_remainder (n-1) z ((P : ℤ)*Q)
    rw [hns,hj] at hc
    have H := (ModEqP.intCast (p := p) ((Q : ℤ)*z^(n-1))).add
      ((pow_div_zero (p := p) hn hv).mul (ModEqP.intCast ((Q : ℤ)^2*c)))
    have hz : (z : ZMod p) = ((g*u : ℕ) : ZMod p) := by
      have h := congrArg (fun t : ℤ => (t : ZMod p)) hj
      simpa [P,pow_succ] using h
    convert H using 1
    · change (((↑(g*u) : ℚ)^n-(z : ℚ)^n)/((n : ℚ)*P)) = _
      push_cast
      have hh := congrArg (fun t : ℤ => (t : ℚ)) hc
      push_cast at hh
      field_simp [show (n : ℚ) ≠ 0 by positivity,show (P : ℚ) ≠ 0 by positivity]
      simp only [P,Nat.cast_pow,Nat.succ_eq_add_one] at hh ⊢
      linear_combination hh
    · simp only [R,Int.cast_mul,Int.cast_natCast,Int.cast_pow,hz,zero_mul,add_zero]
      by_cases hgu : ((g*u : ℕ) : ZMod p) = 0
      · simp [hgu,zero_pow (by dsimp [n]; omega : n-1 ≠ 0),zero_pow (by omega : 2*k0-1 ≠ 0)]
      · rw [residue_pow hgu he']
  have hsum := ModEqP.sum (Finset.range P) F R (fun u _ => ht u)
  have hperm := affine_perm P g 0 hunit (fun u => (u : ℚ)^n)
  simp only [add_zero] at hperm
  have hF : (∑ u ∈ Finset.range P, F u) = ((g : ℚ)^n-1)*(((powerSum n P : ℤ) : ℚ)/((n : ℚ)*P)) := by
    simp only [F,← Finset.sum_div,Finset.sum_sub_distrib,hperm,Nat.cast_mul,mul_pow,← Finset.mul_sum,
      powerSum,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    ring
  have hR : (∑ u ∈ Finset.range P, R u) = voronoiSum p g (2*k0) :=
    voronoi_refine hg hgp (by omega) a (2*k0) ⟨k0-1,by omega⟩
  rw [hF,hR] at hsum
  have hfactor : ModEqP p ((g : ℚ)^n-1) ((g : ZMod p)^(2*k0)-1) := by
    have h := ModEqP.intCast (p := p) ((g : ℤ)^n-1)
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,residue_pow (n := n) hgn he] using h
  have h := (hsum.sub (hfactor.mul herr)).div hfactor hu
  convert h using 1
  · push_cast [P]
    rw [mul_sub,sub_sub_cancel,mul_div_cancel_left₀ _ (hfactor.ne_zero hu)]
    simp [n]
  · simp [div_eq_mul_inv]

theorem lambda_mod_p_of_not_dvd {g k k0 : ℕ} (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hlt : 2*k0 < p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (hu : (g : ZMod p)^(2*k0)-1 ≠ 0) (hv : voronoiSum p g (2*k0) ≠ 0) :
    bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k)
      (-(2 : ZMod p)*((g : ZMod p)^(2*k0)-1)*(voronoiSum p g (2*k0))⁻¹) := by
  have h := bernoulli_div_two_k_mod_p hg hgp hk hk0 hlt he hu
  have hunit := mul_ne_zero hv (inv_ne_zero hu)
  have hb : bernoulli (2*k) ≠ 0 := (div_ne_zero_iff.mp (h.ne_zero hunit)).1
  refine ⟨hb,?_⟩
  convert (ModEqP.intCast (p := p) (-2)).div h hunit using 1
  · simp [lamQ,div_div_eq_mul_div]
    ring
  · push_cast
    simp [div_eq_mul_inv,mul_assoc]

end XiongBernoulli

namespace XiongDet

def modPowFuel (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f+1, a, e =>
    let z := modPowFuel p f (a*a % p) (e/2)
    if e%2 = 0 then z else a*z % p

def modInv (p a : ℕ) : ℕ := modPowFuel p 9 a (p-2)

theorem modPowFuel_spec (p f a e : ℕ) (h : e < 2^f) :
    (modPowFuel p f a e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing a e with
  | zero => have : e = 0 := by simpa using h
            simp [this, modPowFuel]
  | succ f ih =>
    have he : e/2 < 2^f := by rw [pow_succ] at h; omega
    have hz := ih (a*a%p) (e/2) he
    rw [ZMod.natCast_mod,Nat.cast_mul,← sq (a : ZMod p),← pow_mul] at hz
    by_cases hr : e%2 = 0
    · simpa only [modPowFuel,hr,if_true,show 2*(e/2) = e by omega] using hz
    · simp only [modPowFuel,if_neg hr,ZMod.natCast_mod,Nat.cast_mul,hz,← pow_succ',
        show 2*(e/2)+1 = e by omega]

theorem modInv_mul_eq_one {p a : ℕ} [Fact p.Prime] (hp : p < 512) (ha : a%p ≠ 0) :
    ((modInv p a * a : ℕ) : ZMod p) = 1 := by
  have hn : (a : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff a p).mp (mt Nat.dvd_iff_mod_eq_zero.mp ha)
  have h2 := (Fact.out : p.Prime).two_le
  rw [Nat.cast_mul,modInv,modPowFuel_spec _ _ _ _ (by norm_num; omega),← pow_succ,
    show p-2+1 = p-1 by omega,ZMod.pow_card_sub_one_eq_one hn]

theorem poly_eq_of_eval_range {p d : ℕ} [Fact p.Prime] (hd : d < p)
    (f g : Polynomial (ZMod p)) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (h : ∀ j : Fin (d+1), f.eval (j.val : ZMod p) = g.eval (j.val : ZMod p)) : f = g := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq f g _ h
  · simpa using Nat.lt_succ_of_le (max_le hf hg)
  · intro i j hij
    apply Fin.ext
    have hv := congrArg ZMod.val hij
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < p by omega),
      Nat.mod_eq_of_lt (show j.val < p by omega)] using hv

def evalListMod (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, x => (c+x*evalListMod p cs x)%p

noncomputable def ofListMod (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | c::cs => Polynomial.C (c : ZMod p) + Polynomial.X * ofListMod p cs

theorem evalListMod_spec (p : ℕ) (cs : List ℕ) (x : ℕ) :
    (evalListMod p cs x : ZMod p) = (ofListMod p cs).eval (x : ZMod p) := by
  induction cs with
  | nil => simp [evalListMod,ofListMod]
  | cons c cs ih => simp [evalListMod,ofListMod,ZMod.natCast_mod,ih]

def addListMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)%p :: addListMod p as bs

def mulListMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a::as, bs => addListMod p (bs.map (fun b => a*b%p)) (0 :: mulListMod p as bs)

theorem addListMod_spec (p : ℕ) (as bs : List ℕ) :
    ofListMod p (addListMod p as bs) = ofListMod p as + ofListMod p bs := by
  induction as generalizing bs with
  | nil => simp [addListMod,ofListMod]
  | cons a as ih =>
    cases bs with
    | nil => simp [addListMod,ofListMod]
    | cons b bs => simp [addListMod,ofListMod,ZMod.natCast_mod,ih]; ring

theorem scaleListMod_spec (p a : ℕ) (bs : List ℕ) :
    ofListMod p (bs.map (fun b => a*b%p)) = Polynomial.C (a : ZMod p) * ofListMod p bs := by
  induction bs with
  | nil => simp [ofListMod]
  | cons b bs ih => simp [ofListMod,ZMod.natCast_mod,ih]; ring

theorem mulListMod_spec (p : ℕ) (as bs : List ℕ) :
    ofListMod p (mulListMod p as bs) = ofListMod p as * ofListMod p bs := by
  induction as with
  | nil => simp [mulListMod,ofListMod]
  | cons a as ih => simp [mulListMod,addListMod_spec,scaleListMod_spec,ofListMod,ih]; ring

def HasDerivMod (p μ : ℕ) (x x0 : ZMod (p^(μ+1))) (dx : ZMod p) : Prop :=
  ∃ d : ℤ, (d : ZMod p) = dx ∧ x = x0 + ((p^μ : ℕ) : ZMod (p^(μ+1))) * d

variable {p μ : ℕ} {x x0 y y0 : ZMod (p^(μ+1))} {dx dy : ZMod p}

def reduceMod (p μ : ℕ) : ZMod (p^(μ+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (by omega : μ+1 ≠ 0)) _

theorem HasDerivMod.const (x : ZMod (p^(μ+1))) : HasDerivMod p μ x x 0 :=
  ⟨0,by simp,by simp⟩

theorem HasDerivMod.add (hx : HasDerivMod p μ x x0 dx) (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x+y) (x0+y0) (dx+dy) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a+b,by simp,by push_cast; ring⟩

theorem HasDerivMod.neg (hx : HasDerivMod p μ x x0 dx) :
    HasDerivMod p μ (-x) (-x0) (-dx) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨-a,by simp,by push_cast; ring⟩

theorem HasDerivMod.sub (hx : HasDerivMod p μ x x0 dx) (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x-y) (x0-y0) (dx-dy) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem HasDerivMod.eq_zero_imp [Fact p.Prime] (hx : HasDerivMod p μ 0 0 dx) : dx = 0 := by
  obtain ⟨d,rfl,hd⟩ := hx
  rw [zero_add] at hd
  have hv : ((p^(μ+1) : ℕ) : ℤ) ∣ (p : ℤ)^μ * d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hd.symm)
  push_cast at hv
  rw [pow_succ] at hv
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero μ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mp hv)
private theorem deriv_of_coeff (u : ZMod (p^(μ+1)))
    (hx : x = x0 + ((p^μ : ℕ) : ZMod (p^(μ+1))) * u) (hu : reduceMod p μ u = dx) :
    HasDerivMod p μ x x0 dx := by
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective u
  exact ⟨d,by simpa only [map_intCast] using hu,hx⟩

theorem HasDerivMod.reduce_eq (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx) :
    reduceMod p μ x = reduceMod p μ x0 := by
  obtain ⟨d,_,rfl⟩ := hx
  simp [zero_pow (by omega : μ ≠ 0)]

theorem HasDerivMod.mul (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx)
    (hy : HasDerivMod p μ y y0 dy) :
    HasDerivMod p μ (x*y) (x0*y0) (dx * reduceMod p μ y0 + reduceMod p μ x0 * dy) := by
  have hr := hy.reduce_eq hm
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  apply deriv_of_coeff ((a : ZMod (p^(μ+1))) * y + x0 * (b : ZMod (p^(μ+1))))
  · linear_combination y * ha + x0 * hb
  · simp only [map_add,map_mul,map_intCast,hr]

private theorem unit_of_reduce [Fact p.Prime] (u : ZMod (p^(μ+1))) (h : reduceMod p μ u ≠ 0) :
    IsUnit u := by
  have hv := ZMod.natCast_zmod_val u
  rw [← hv] at h ⊢
  rw [map_natCast] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr h)

private theorem reduce_inv [Fact p.Prime] (u : ZMod (p^(μ+1))) (h : reduceMod p μ u ≠ 0) :
    reduceMod p μ u⁻¹ = (reduceMod p μ u)⁻¹ := by
  apply mul_left_cancel₀ h
  rw [← map_mul,ZMod.mul_inv_of_unit u (unit_of_reduce u h),map_one,mul_inv_cancel₀ h]

theorem HasDerivMod.inv [Fact p.Prime] (hm : 1 ≤ μ) (hx : HasDerivMod p μ x x0 dx)
    (hu : reduceMod p μ x0 ≠ 0) :
    HasDerivMod p μ x⁻¹ x0⁻¹ (-dx * (reduceMod p μ x0)⁻¹ * (reduceMod p μ x0)⁻¹) := by
  have hr := hx.reduce_eq hm
  have hv : reduceMod p μ x ≠ 0 := hr ▸ hu
  obtain ⟨a,rfl,ha⟩ := hx
  apply deriv_of_coeff (-(a : ZMod (p^(μ+1))) * x⁻¹ * x0⁻¹)
  · calc
      x⁻¹ = x⁻¹ * (x0 * x0⁻¹) := by rw [ZMod.mul_inv_of_unit x0 (unit_of_reduce x0 hu),mul_one]
      _ = x0⁻¹ + ((p^μ : ℕ) : ZMod (p^(μ+1))) * (-↑a * x⁻¹ * x0⁻¹) := by
        linear_combination -(x⁻¹ * x0⁻¹) * ha + x0⁻¹ * (ZMod.mul_inv_of_unit x (unit_of_reduce x hv))
  · simp only [map_mul,map_neg,map_intCast,reduce_inv _ hv,reduce_inv _ hu,hr]
def entry (rows : List (List ℕ)) (i j : ℕ) : ℕ := (rows[i]?.getD [])[j]?.getD 0

def findPivot (p : ℕ) (rows : List (List ℕ)) : ℕ → Option ℕ
  | 0 => none
  | n+1 => (findPivot p rows n).or (if entry rows n 0 % p = 0 then none else some n)

private theorem pivot_spec (p : ℕ) (rows : List (List ℕ)) (n : ℕ) :
    match findPivot p rows n with
    | none => ∀ i < n, entry rows i 0 % p = 0
    | some k => k < n ∧ entry rows k 0 % p ≠ 0 := by
  induction n with
  | zero => simp [findPivot]
  | succ n ih =>
    simp only [findPivot]
    cases he : findPivot p rows n with
    | none =>
      rw [he] at ih
      split_ifs with h
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · exact ih i hil
        · exact h
      · exact ⟨by omega,h⟩
    | some k => rw [he] at ih; exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩

def elimRow (p n : ℕ) (rows : List (List ℕ)) (k i v : ℕ) : List ℕ :=
  let c := entry rows i 0 * v % p
  List.ofFn fun j : Fin n => (entry rows i (j.val+1) + (p - (c * entry rows k (j.val+1) % p))) % p

def elimRows (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) : List (List ℕ) :=
  List.ofFn fun i : Fin n => elimRow p n rows k (if i.val < k then i.val else i.val+1) v

def detList (p : ℕ) : ℕ → List (List ℕ) → ℕ → ℕ
  | 0, _, acc => acc % p
  | n+1, rows, acc =>
    match findPivot p rows (n+1) with
    | none => 0
    | some k =>
      let a := entry rows k 0
      let sign := if k%2=0 then 1 else p-1
      detList p n (elimRows p n rows k (modInv p a)) (acc * sign * a % p)

private theorem skip_index {n : ℕ} (k : Fin (n+1)) (i : Fin n) :
    (k.succAbove i).val = (if i.val < k.val then i.val else i.val+1) := by
  simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

private theorem det_step {p n : ℕ} [Fact p.Prime] (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p))
    (k : Fin (n+1)) (v : ZMod p) (hv : v*M k 0 = 1) :
    M.det = (-1)^k.val * M k 0 * (Matrix.of fun i j : Fin n =>
        M (k.succAbove i) j.succ - M (k.succAbove i) 0 * v * M k j.succ).det := by
  let c (i : Fin (n+1)) := if i=k then 0 else -(M i 0 * v)
  let A := Matrix.of fun i j => M i j + c i * M k j
  have ha : A.det = M.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c k (by simp [c]) (fun _ _ => rfl)
  rw [← ha, Matrix.det_succ_column_zero,Finset.sum_eq_single k]
  · have hminor : A.submatrix k.succAbove Fin.succ = Matrix.of (fun i j : Fin n =>
        M (k.succAbove i) j.succ - M (k.succAbove i) 0 * v * M k j.succ) := by
      ext i j
      simp [A,c,Fin.succAbove_ne,sub_eq_add_neg,Matrix.submatrix]
    rw [hminor]
    simp [A,c]
  · intro b _ hb
    simp [A,c,hb,mul_assoc,hv]
  · simp

theorem detList_acc {p : ℕ} [Fact p.Prime] (hp : p < 512) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (rows : List (List ℕ)) (acc : ℕ)
    (hr : ∀ i j : Fin n, (entry rows i j : ZMod p) = M i j) :
    (detList p n rows acc : ZMod p) = (acc : ZMod p) * M.det := by
  induction n generalizing rows acc with
  | zero => simp [detList,ZMod.natCast_mod]
  | succ n ih =>
    have hs := pivot_spec p rows (n+1)
    rw [detList]
    cases he : findPivot p rows (n+1) with
    | none =>
      rw [he] at hs
      have hz : ∀ i : Fin (n+1), M i 0 = 0 := by
        intro i
        rw [← hr]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr (hs i i.isLt))
      simp [Matrix.det_succ_column_zero M,hz]
    | some k =>
      rw [he] at hs
      let K : Fin (n+1) := ⟨k,hs.1⟩
      let a := entry rows k 0
      let v := modInv p a
      have hv : (v : ZMod p) * M K 0 = 1 := by
        rw [← hr]; exact_mod_cast modInv_mul_eq_one hp hs.2
      rw [det_step M K v hv,ih (Matrix.of fun i j : Fin n => M (K.succAbove i) j.succ - M (K.succAbove i) 0 * (v : ZMod p) * M K j.succ)]
      · have hk : ((if k%2=0 then 1 else p-1 : ℕ) : ZMod p) = (-1)^k := by
          split_ifs with h
          · simp [(Nat.even_iff.mpr h).neg_one_pow]
          · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
            simp [hodd.neg_one_pow,Nat.cast_sub (Fact.out : p.Prime).one_le]
        have hka := hr K 0
        simp only [ZMod.natCast_mod,Nat.cast_mul,hk,← hka]
        simp [K,mul_assoc]
      · intro i j
        simp only [entry,elimRows,elimRow,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,
          ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ (Fact.out : p.Prime).pos).le,
          ZMod.natCast_self,zero_sub,Nat.cast_mul,Matrix.of_apply]
        rw [show (if i.val < k then i.val else i.val+1) = (K.succAbove i).val from (skip_index K i).symm]
        change (entry rows (K.succAbove i) j.succ : ZMod p) +
          -((entry rows (K.succAbove i) 0 : ZMod p) * v * (entry rows K j.succ : ZMod p)) = _
        simp only [hr,sub_eq_add_neg]
        rw [← hr (K.succAbove i) 0]
        rfl

theorem detList_eq_det {p : ℕ} [Fact p.Prime] (hp : p < 512) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (rows : List (List ℕ))
    (hr : ∀ i j : Fin n, (entry rows i j : ZMod p) = M i j) :
    (detList p n rows 1 : ZMod p) = M.det := by
  simpa using detList_acc hp n M rows 1 hr

theorem detList_eq_det_of_get {p : ℕ} [Fact p.Prime] (hp : p < 512) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (rows : List (List ℕ))
    (hrows : rows.length = n)
    (hcols : ∀ i : Fin n, (rows[i.val]'(i.isLt.trans_eq hrows.symm)).length = n)
    (hentries : ∀ i j : Fin n,
      (((rows[i.val]'(i.isLt.trans_eq hrows.symm))[j.val]'(j.isLt.trans_eq (hcols i).symm) : ℕ) : ZMod p) = M i j) :
    (detList p n rows 1 : ZMod p) = M.det := by
  apply detList_eq_det hp
  intro i j
  simpa only [entry,getElem?_pos rows i.val (i.isLt.trans_eq hrows.symm),Option.getD_some,
    getElem?_pos (rows[i.val]'(i.isLt.trans_eq hrows.symm)) j.val (j.isLt.trans_eq (hcols i).symm)] using hentries i j

end XiongDet

namespace XiongTransfer

open Polynomial Matrix
open scoped nonZeroDivisors

variable (p : ℕ) [Fact p.Prime]

def denominators : Submonoid ℤ where
  carrier := {c | ¬ (p : ℤ) ∣ c}
  one_mem' := (Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))).not_dvd_one
  mul_mem' ha hb h := ((Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))).dvd_mul.mp h).elim ha hb

private theorem denominators_regular : denominators p ≤ (ℤ⁰) :=
  fun _ hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hx (h ▸ dvd_zero _))

/-- The localization of the integers at p, realized inside the rationals. -/
noncomputable abbrev pIntSubring : Subring ℚ :=
  (Localization.subalgebra.ofField ℚ (denominators p) (denominators_regular p)).toSubring

instance : IsLocalization (denominators p) (pIntSubring p) :=
  Localization.subalgebra.isLocalization_ofField ℚ _ (denominators_regular p)

theorem mem_pIntSubring (q : ℚ) : q ∈ pIntSubring p ↔ ¬ p ∣ q.den := by
  change (∃ (a b : ℤ), ∃ _ : b ∈ denominators p, q = (a : ℚ) * (b : ℚ)⁻¹) ↔ _
  constructor
  · rintro ⟨a, b, hb, rfl⟩ h
    apply hb
    rw [← div_eq_mul_inv, ← Rat.divInt_eq_div] at h
    exact (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd a b)
  · intro h
    exact ⟨q.num, q.den, fun hh => h (Int.natCast_dvd_natCast.mp hh), by
      simpa [← div_eq_mul_inv] using (Rat.num_div_den q).symm⟩

noncomputable abbrev toRat := (pIntSubring p).subtype
noncomputable abbrev toComplex := (algebraMap ℚ ℂ).comp (toRat p)

private theorem unit_int_pow (e : ℕ) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    IsUnit (c : ZMod (p ^ e)) := by
  cases e with
  | zero => rw [pow_zero]; exact ⟨1, Subsingleton.elim ..⟩
  | succ e =>
    have H := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := c.natAbs)
      (Fact.out (p := p.Prime)) (Nat.zero_lt_succ e)).2 (by
        intro h
        exact hc (Int.natCast_dvd.mpr h))
    cases c with
    | ofNat a => simpa using H
    | negSucc a => simpa [Int.cast_negSucc, neg_add_rev] using H.neg

noncomputable def toZModPow (e : ℕ) : pIntSubring p →+* ZMod (p ^ e) :=
  IsLocalization.lift (M := denominators p) (g := Int.castRingHom _) (fun c =>
    unit_int_pow p e c c.2)

noncomputable def toZMod : pIntSubring p →+* ZMod p :=
  IsLocalization.lift (M := denominators p) (g := Int.castRingHom _) (fun c =>
    by exact isUnit_iff_ne_zero.mpr (fun h => c.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)))

theorem toZModPow_intCast (e : ℕ) (c : ℤ) :
    toZModPow p e c = (c : ZMod (p ^ e)) := map_intCast .. 

theorem toZModPow_compat {i j : ℕ} (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (toZModPow p j) = toZModPow p i :=
  IsLocalization.ringHom_ext (denominators p) (Subsingleton.elim ..)

theorem toZMod_compat {e : ℕ} (h : 1 ≤ e) :
    (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) _).comp (toZModPow p e) = toZMod p :=
  IsLocalization.ringHom_ext (denominators p) (Subsingleton.elim ..)

theorem isUnit_of_toZMod_ne_zero {x : pIntSubring p} (hx : toZMod p x ≠ 0) : IsUnit x := by
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (denominators p) x
  change x * (b.val : pIntSubring p) = (a : pIntSubring p) at hab
  have ha : a ∈ denominators p := by
    intro hd
    have H := congrArg (toZMod p) hab
    simp only [map_mul, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd] at H
    exact (mul_ne_zero hx (fun h => b.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))) H
  have H := IsLocalization.map_units (pIntSubring p) (⟨a,ha⟩ : denominators p)
  change IsUnit (a : pIntSubring p) at H
  rw [← hab] at H
  exact isUnit_of_mul_isUnit_left H

theorem isUnit_toZModPow_of_toZMod_ne_zero (e : ℕ) {x : pIntSubring p}
    (hx : toZMod p x ≠ 0) : IsUnit (toZModPow p e x) :=
  (isUnit_of_toZMod_ne_zero p hx).map _

theorem clearDenom (f : Polynomial (pIntSubring p)) :
    ∃ (c : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      G.map (Int.castRingHom (pIntSubring p)) = C (c : pIntSubring p) * f := by
  obtain ⟨c,hc,h⟩ := IsLocalization.integerNormalization_spec (denominators p) f
  exact ⟨c, _, hc, by simpa [C_mul', Int.cast_smul_eq_zsmul] using h⟩

private theorem map_clear {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {G : Polynomial ℤ} {c : ℤ} {f : Polynomial R}
    (h : G.map (Int.castRingHom R) = C (c : R) * f) :
    G.map (Int.castRingHom S) = C (c : S) * f.map φ := by
  simpa [Polynomial.map_map, show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim ..] using congrArg (Polynomial.map φ) h

/-- One integer denominator clears both the rational and prime-power images. -/
theorem clearDenomPoly (f : Polynomial (pIntSubring p)) (e : ℕ) :
    ∃ (c : ℤ) (G : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      C (c : ℚ) * f.map (toRat p) = G.map (Int.castRingHom ℚ) ∧
      G.map (Int.castRingHom (ZMod (p ^ e))) = C (c : ZMod (p ^ e)) * f.map (toZModPow p e) := by
  obtain ⟨c,G,hc,h⟩ := clearDenom p f
  exact ⟨c,G,hc,(map_clear (toRat p) h).symm,map_clear (toZModPow p e) h⟩


private theorem primitive_associate (g : Polynomial ℚ) (hg : g ≠ 0) :
    ∃ F : Polynomial ℤ, F.IsPrimitive ∧ Associated (F.map (Int.castRingHom ℚ)) g := by
  let G := IsLocalization.integerNormalization (ℤ⁰) g
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (ℤ⁰) g
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have he' : G.map (Int.castRingHom ℚ) = C (c : ℚ) * g := by
    simpa [C_mul', Int.cast_smul_eq_zsmul, G] using he
  have hG : G ≠ 0 := by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hc) (by simpa [h,hg] using he')
  have hu : IsUnit (C (G.content : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast (content_eq_zero_iff.not.mpr hG))).map C
  have h := G.eq_C_content_mul_primPart
  have hh : C (G.content : ℚ) * G.primPart.map (Int.castRingHom ℚ) = C (c : ℚ) * g := by
    calc
      _ = G.map (Int.castRingHom ℚ) := by
        simpa using congrArg (Polynomial.map (Int.castRingHom ℚ)) h.symm
      _ = _ := he'
  refine ⟨G.primPart,G.isPrimitive_primPart,(associated_unit_mul_right _ _ hu).trans ?_⟩
  rw [hh]
  exact associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hc').map C)

/-- Every equation at a has an integer numerator divisible by F. -/
def FactorsAt (a : ℂ) (F : Polynomial ℤ) : Prop :=
  ∀ P : Polynomial (pIntSubring p), (P.map (toComplex p)).eval a = 0 →
    ∃ (c : ℤ) (Q : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      (F * Q).map (Int.castRingHom (pIntSubring p)) = C (c : pIntSubring p) * P

theorem FactorsAt.rational {a F} (h : FactorsAt p a F) {P : Polynomial (pIntSubring p)} (hP : (P.map (toComplex p)).eval a = 0) :
    ∃ (c : ℤ) (Q : Polynomial ℤ), ¬ (p : ℤ) ∣ c ∧
      C (c : ℚ) * P.map (toRat p) = (F * Q).map (Int.castRingHom ℚ) := by
  obtain ⟨c,Q,hc,hQ⟩ := h P hP
  exact ⟨c,Q,hc,(map_clear (toRat p) hQ).symm⟩

theorem FactorsAt.reduce {a F} (h : FactorsAt p a F) {P : Polynomial (pIntSubring p)} (hP : (P.map (toComplex p)).eval a = 0)
    {S : Type*} [CommRing S] (φ : pIntSubring p →+* S) :
    F.map (Int.castRingHom S) ∣ P.map φ := by
  obtain ⟨c,Q,hc,hQ⟩ := h P hP
  have hu := (IsLocalization.map_units (pIntSubring p) (⟨c,hc⟩ : denominators p)).map φ
  change IsUnit (φ (c : pIntSubring p)) at hu
  rw [map_intCast] at hu
  apply dvd_trans _ (associated_unit_mul_left (P.map φ) _ (hu.map C)).dvd
  use Q.map (Int.castRingHom S)
  rw [← Polynomial.map_mul, map_clear φ hQ]

/-- The top coefficient of the first equation guarantees that the primitive
minimal polynomial remains nonconstant after reduction. -/
theorem exists_primitive_minpoly_dvd (a : ℂ) (D1 D2 : Polynomial (pIntSubring p)) (d1 : ℕ)
    (h1 : (D1.map (toComplex p)).eval a = 0) (h2 : (D2.map (toComplex p)).eval a = 0)
    (hd : (D1.map (toRat p)).natDegree ≤ d1) (ht : (D1.map (toZMod p)).coeff d1 ≠ 0) :
    ∃ F : Polynomial ℤ, F.IsPrimitive ∧ (F.map (Int.castRingHom ℂ)).eval a = 0 ∧
      ¬ (p : ℤ) ∣ F.leadingCoeff ∧ 1 ≤ (F.map (Int.castRingHom (ZMod p))).natDegree ∧
      FactorsAt p a F ∧ F.map (Int.castRingHom (ZMod p)) ∣ D1.map (toZMod p) ∧
      F.map (Int.castRingHom (ZMod p)) ∣ D2.map (toZMod p) := by
  classical
  have hD : D1 ≠ 0 := by rintro rfl; simp at ht
  have hA : IsAlgebraic ℚ a :=
    ⟨D1.map (toRat p), Polynomial.map_ne_zero_iff (pIntSubring p).subtype_injective |>.2 hD, by
      simpa only [aeval_def, eval₂_map, eval_map] using h1⟩
  obtain ⟨F,hF,hassoc⟩ := primitive_associate _ (minpoly.ne_zero hA.isIntegral)
  have hrootQ := aeval_eq_zero_of_dvd_aeval_eq_zero hassoc.symm.dvd (minpoly.aeval ℚ a)
  have compInt : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim ..
  have hroot : (F.map (Int.castRingHom ℂ)).eval a = 0 := by
    simpa only [aeval_def, eval₂_map, compInt, eval_map] using hrootQ
  have hall : FactorsAt p a F := by
    intro P hP
    obtain ⟨c,G,hc,hG⟩ := clearDenom p P
    have hz : (G.map (Int.castRingHom ℂ)).eval a = 0 := by rw [map_clear (toComplex p) hG]; simp [hP]
    have hdiv := minpoly.dvd ℚ a (p := G.map (Int.castRingHom ℚ)) (by
      simpa only [aeval_def, eval₂_map, compInt, eval_map] using hz)
    obtain ⟨Q,hQ⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F G hF).2 (hassoc.dvd.trans hdiv)
    exact ⟨c,Q,hc,hQ ▸ hG⟩
  obtain ⟨c,Q,hc,hQ⟩ := hall D1 h1
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 from fun h => hc (h ▸ dvd_zero _))
  have hdG : (F * Q).natDegree ≤ d1 := by
    rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) (F * Q),
      map_clear (toRat p) hQ, natDegree_C_mul hcQ]
    exact hd
  have htG : (((F * Q).coeff d1 : ℤ) : ZMod p) ≠ 0 := by
    have H := congrArg (fun q : Polynomial (ZMod p) => q.coeff d1) (map_clear (toZMod p) hQ)
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at H
    rw [H]
    exact mul_ne_zero (fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)) (by simpa only [coeff_map] using ht)
  have hdEq := natDegree_eq_of_le_of_coeff_ne_zero hdG (fun h => htG (by rw [h]; simp))
  have hl : ¬ (p : ℤ) ∣ F.leadingCoeff := by
    intro bad
    apply htG
    rw [← hdEq, ← leadingCoeff, leadingCoeff_mul, Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 bad, zero_mul]
  have hpos : 1 ≤ F.natDegree := by
    by_contra! h
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    rw [eq, map_C, eval_C] at hroot
    change ((F.coeff 0 : ℤ) : ℂ) = 0 at hroot
    have h0 : F.coeff 0 = 0 := by exact_mod_cast hroot
    exact hF.ne_zero (by simpa [h0] using eq)
  refine ⟨F,hF,hroot,hl,?_,hall,hall.reduce p h1 _,hall.reduce p h2 _⟩
  rwa [natDegree_map_of_leadingCoeff_ne_zero _ (fun h => hl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))]

theorem empty_case_contradiction (a : ℂ) (D1 D2 : Polynomial (pIntSubring p)) (d1 : ℕ)
    (h1 : (D1.map (toComplex p)).eval a = 0) (h2 : (D2.map (toComplex p)).eval a = 0)
    (hd : (D1.map (toRat p)).natDegree ≤ d1) (ht : (D1.map (toZMod p)).coeff d1 ≠ 0)
    (U V : Polynomial (ZMod p)) (h : U * D1.map (toZMod p) + V * D2.map (toZMod p) = 1) : False := by
  obtain ⟨F,_,_,_,hdeg,_,hF,hG⟩ := exists_primitive_minpoly_dvd p a D1 D2 d1 h1 h2 hd ht
  have hz := dvd_add (dvd_mul_of_dvd_right hF U) (dvd_mul_of_dvd_right hG V)
  rw [h] at hz
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hz)
  omega


private theorem hensel_integer (F : Polynomial ℤ) (r : ZMod p)
    (hr : (F.map (Int.castRingHom (ZMod p))).eval r = 0)
    (hs : ((F.map (Int.castRingHom (ZMod p))).derivative).eval r ≠ 0) :
    ∀ e : ℕ, 1 ≤ e → ∃ z : ℤ, (z : ZMod p) = r ∧ (p : ℤ) ^ e ∣ F.eval z := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective r
    refine ⟨z,hz,?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (F.eval z) = 0
    simpa only [← eval_map_apply, Int.coe_castRingHom, hz] using hr
  | succ e he ih =>
    obtain ⟨z,hz,q,hq⟩ := ih
    let d := F.derivative.eval z
    have hd : (d : ZMod p) ≠ 0 := by
      change Int.castRingHom (ZMod p) (F.derivative.eval z) ≠ 0
      rw [← eval_map_apply, ← derivative_map]
      simpa only [Int.coe_castRingHom, hz] using hs
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / (d : ZMod p))
    have hlin : (p : ℤ) ∣ d * t + q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ht]
      field_simp
      ring
    obtain ⟨s,hs'⟩ := hlin
    obtain ⟨v,hv⟩ := dvd_pow_self (p : ℤ) (by omega : e ≠ 0)
    let y := (p : ℤ)^e * t
    obtain ⟨k,hk⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add z y
    refine ⟨z+y,?_,?_⟩
    · simp [y, hz, show e ≠ 0 by omega]
    · refine ⟨k * v * t^2 + s,?_⟩
      change k * y^2 + d * y + F.eval z = F.eval (z+y) at hk
      rw [← hk,hq,pow_succ (p : ℤ) e]
      change k * ((p : ℤ)^e * t)^2 + d * ((p : ℤ)^e * t) + (p : ℤ)^e * q = _
      linear_combination k * (p : ℤ)^e * t^2 * hv + (p : ℤ)^e * hs'

/-- A nonconstant divisor of a product of distinct listed linear factors has
one of the listed roots, and that root lifts to every positive precision. -/
theorem simple_root_hensel_lift (F : Polynomial ℤ) (roots : List (ZMod p))
    (hn : roots.Nodup) (hl : ¬ (p : ℤ) ∣ F.leadingCoeff) (hd : 1 ≤ F.natDegree)
    (hdiv : F.map (Int.castRingHom (ZMod p)) ∣ (roots.map (fun r => X - C r)).prod) :
    ∃ r ∈ roots, (F.map (Int.castRingHom (ZMod p))).eval r = 0 ∧
      (F.map (Int.castRingHom (ZMod p))).derivative.eval r ≠ 0 ∧
      ∀ e : ℕ, ∀ he : 1 ≤ e, ∃ A : ZMod (p ^ e),
        ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) A = r ∧
        (F.map (Int.castRingHom (ZMod (p ^ e)))).eval A = 0 := by
  classical
  let f := F.map (Int.castRingHom (ZMod p))
  let s : Multiset (ZMod p) := roots
  let g := (s.map (fun r => X - C r)).prod
  have hg : g ≠ 0 := (monic_multiset_prod_of_monic s _ (fun r _ => monic_X_sub_C r)).ne_zero
  have hfg : f ∣ g := hdiv
  have hsp : g.Splits := Splits.multisetProd (by
    intro q hq
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hq
    exact Splits.X_sub_C r)
  have hdeg : 1 ≤ f.natDegree := by
    rwa [show f.natDegree = F.natDegree from natDegree_map_of_leadingCoeff_ne_zero _
      (fun h => hl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))]
  have hf : f ≠ 0 := by intro h; simp [h] at hdeg
  have hspl := hsp.of_dvd hg hfg
  obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero (hspl.roots_ne_zero (by omega))
  have hsub : f.roots ≤ s := (roots_multiset_prod_X_sub_C s) ▸ (Polynomial.roots.le_of_dvd hg hfg)
  have hsep := (nodup_roots_iff_of_splits hf hspl).1 (Multiset.nodup_of_le hsub hn)
  have hr0 := (mem_roots hf).1 hr
  have hs0 : f.derivative.eval r ≠ 0 := hsep.eval₂_derivative_ne_zero (RingHom.id _) hr0
  refine ⟨r,Multiset.mem_of_le hsub hr,hr0,hs0,?_⟩
  intro e he
  obtain ⟨z,hz,hdz⟩ := hensel_integer p F r hr0 hs0 e he
  refine ⟨z,by simpa only [map_intCast] using hz,?_⟩
  change (F.map (Int.castRingHom (ZMod (p ^ e)))).eval (Int.castRingHom (ZMod (p ^ e)) z) = 0
  rw [eval_map_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (by simpa using hdz)

/-- The largest common power yields a nonzero vector modulo p. The last
coordinate supplies an upper bound on this common power. -/
theorem rank_six_rigidity_contradiction (L : ℕ) (hL : 1 ≤ L) (Δ : Fin 6 → ℤ)
    (ha : ∀ j, (p : ℤ) ∣ Δ j) (hb : ¬ (p : ℤ) ^ (L+1) ∣ Δ 5) :
    ∃ μ : ℕ, 1 ≤ μ ∧ μ ≤ L ∧ ∃ w : Fin 6 → ZMod p, w ≠ 0 ∧
      (∀ j, ∃ d : ℤ, (d : ZMod p) = w j ∧ (Δ j : ZMod (p ^ (μ+1))) =
        ((p ^ μ : ℕ) : ZMod (p ^ (μ+1))) * (d : ZMod (p ^ (μ+1)))) ∧
      ∀ J : Matrix (Fin 6) (Fin 6) (ZMod p), J.det ≠ 0 → J *ᵥ w ≠ 0 := by
  classical
  let P (k : ℕ) := ∀ j, (p : ℤ)^k ∣ Δ j
  let μ := Nat.findGreatest P L
  have h1 : P 1 := by simpa [P] using ha
  have hμ : P μ := Nat.findGreatest_spec hL h1
  have hm : μ ≤ L := Nat.findGreatest_le _
  choose d hd using hμ
  let w (j : Fin 6) : ZMod p := d j
  have hw : w ≠ 0 := by
    intro hw
    have hall : P (μ+1) := by
      intro j
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (congrFun hw j)
      exact ⟨t,by rw [hd j,ht,pow_succ,mul_assoc]⟩
    by_cases h : μ = L
    · exact hb (h ▸ hall 5)
    · exact Nat.findGreatest_is_greatest (k := μ+1) (Nat.lt_succ_self μ) (by omega : μ+1 ≤ L) hall
  refine ⟨μ,Nat.le_findGreatest hL h1,hm,w,hw,fun j => ⟨d j,rfl,?_⟩,?_⟩
  · rw [hd j]; push_cast; rfl
  · intro J hJ h
    apply hw
    exact Matrix.mulVec_injective_of_isUnit (J.isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 hJ))
      (by simpa using h)


noncomputable abbrev atPoint {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : S) :
    Polynomial R →+* S := (evalRingHom x).comp (mapRingHom φ)

private theorem atPoint_compat {e : ℕ} (he : 1 ≤ e) {r : ZMod p} {A : ZMod (p^e)}
    (h : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) A = r) :
    (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).comp (atPoint (toZModPow p e) A) =
      atPoint (toZMod p) r := by
  apply Polynomial.ringHom_ext
  · intro x
    simpa [atPoint] using DFunLike.congr_fun (toZMod_compat p he) x
  · simpa [atPoint] using h

private theorem cramer_coordinate {R S : Type*} [CommRing R] [CommRing S] {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n+1)) R) (rows : Fin n → Fin m) (φ : R →+* S)
    (v : Fin (n+1) → S) (hv : v 0 = 1) (hM : M.map φ *ᵥ v = 0) (i : Fin n) :
    φ (M.submatrix rows Fin.succ).det * v i.succ =
      φ (((M.submatrix rows Fin.succ).adjugate *ᵥ (fun j => -M (rows j) 0)) i) := by
  let N := M.submatrix rows Fin.succ
  let w (j : Fin n) := v j.succ
  have heq : N.map φ *ᵥ w = φ ∘ (fun j => -M (rows j) 0) := by
    funext j
    have H := congrFun hM (rows j)
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply, hv, mul_one, Pi.zero_apply] at H
    change (∑ k : Fin n, φ (M (rows j) k.succ) * v k.succ) = φ (-M (rows j) 0)
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right H
  rw [φ.map_mulVec]
  change φ N.det * w i = (φ.mapMatrix N.adjugate *ᵥ _) i
  rw [φ.map_adjugate, RingHom.mapMatrix_apply, ← heq, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, φ.map_det]
  rfl

/-- Clearing a power of the common denominator gives the same numerator for
both evaluations. Its vanishing therefore transfers to the second ring. -/
private theorem transfer_fractions {R B K S ι : Type*} [CommRing R] [CommRing B]
    [CommRing K] [CommRing S] (f : B →+* K) (g : B →+* S) (c : R →+* B)
    (L : B) (hL : IsUnit (g L)) (zeroTransfer : ∀ b, f b = 0 → g b = 0)
    (x : ι → K) (y : ι → S) (t : ι → B)
    (hx : ∀ i, f (t i) = f L * x i) (hy : ∀ i, g (t i) = g L * y i)
    (P : MvPolynomial ι R) :
    MvPolynomial.eval₂Hom (f.comp c) x P = 0 → MvPolynomial.eval₂Hom (g.comp c) y P = 0 := by
  let F := MvPolynomial.eval₂Hom (f.comp c) x
  let G := MvPolynomial.eval₂Hom (g.comp c) y
  have clear (Q : MvPolynomial ι R) : ∃ (k : ℕ) (b : B),
      f b = f L ^ k * F Q ∧ g b = g L ^ k * G Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => exact ⟨0,c a,by simp [F],by simp [G]⟩
    | add a b ha hb =>
      obtain ⟨i,u,hu,hu'⟩ := ha
      obtain ⟨j,v,hv,hv'⟩ := hb
      exact ⟨i+j,L^j*u+L^i*v,by simp [hu,hv,pow_add]; ring,by simp [hu',hv',pow_add]; ring⟩
    | mul_X a i ha =>
      obtain ⟨k,u,hu,hu'⟩ := ha
      exact ⟨k+1,u*t i,by simp [F] at hu ⊢; rw [hu,hx]; ring,
        by simp [G] at hu' ⊢; rw [hu',hy]; ring⟩
  intro h
  obtain ⟨k,b,hb,hb'⟩ := clear P
  change F P = 0 at h
  rw [h,mul_zero] at hb
  have hz := zeroTransfer b hb
  apply (hL.pow k).mul_right_inj.mp
  rw [mul_zero]
  exact hb'.symm.trans hz

private theorem unit_of_reduction {e : ℕ} (he : 1 ≤ e) (x : ZMod (p^e))
    (h : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast] at h
  exact unit_int_pow p e z (fun hd => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hd))

/-- The chosen minor supplies a single denominator for the normalized complex
kernel vector and for all its specializations to prime powers. -/
theorem cramer_lift_solution {m n : ℕ} (M : Matrix (Fin m) (Fin (n+1)) (Polynomial (pIntSubring p)))
    (a : ℂ) (v : Fin (n+1) → ℂ) (hv : v 0 = 1) (hM : M.map (atPoint (toComplex p) a) *ᵥ v = 0)
    (F : Polynomial ℤ) (hF : ∀ P : Polynomial (pIntSubring p), (P.map (toComplex p)).eval a = 0 →
      ∀ e : ℕ, 1 ≤ e → F.map (Int.castRingHom (ZMod (p^e))) ∣ P.map (toZModPow p e))
    (r : ZMod p) (A : ∀ e : ℕ, 1 ≤ e → ZMod (p^e))
    (hA : ∀ e he, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (A e he) = r)
    (hroot : ∀ e he, (F.map (Int.castRingHom (ZMod (p^e)))).eval (A e he) = 0)
    (rows : Fin n → Fin m)
    (hdet : ((M.submatrix rows Fin.succ).map (atPoint (toZMod p) r)).det ≠ 0) :
    ∃ (L : Polynomial (pIntSubring p)) (T : Fin n → Polynomial (pIntSubring p)),
      L = (M.submatrix rows Fin.succ).det ∧ atPoint (toZMod p) r L ≠ 0 ∧
      atPoint (toComplex p) a L ≠ 0 ∧
      (∀ i, atPoint (toComplex p) a L * v i.succ = atPoint (toComplex p) a (T i)) ∧
      ∀ e he, let g := atPoint (toZModPow p e) (A e he)
              let u : Fin (n+1) → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun i => g (T i) * (g L)⁻¹)
              IsUnit (g L) ∧
                (∀ (b c d : Fin n) (P : MvPolynomial (Fin 4) (pIntSubring p)),
                  MvPolynomial.eval ![a,v b.succ,v c.succ,v d.succ] (P.map (toComplex p)) = 0 →
                  MvPolynomial.eval ![A e he,u b.succ,u c.succ,u d.succ] (P.map (toZModPow p e)) = 0) ∧
                ∀ (v0 : Fin (n+1) → ZMod p), v0 0 = 1 →
                  M.map (atPoint (toZMod p) r) *ᵥ v0 = 0 →
                  ∀ i, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (u i) = v0 i := by
  let N := M.submatrix rows Fin.succ
  let L := N.det
  let T := N.adjugate *ᵥ (fun j => -M (rows j) 0)
  let f := atPoint (toComplex p) a
  let g0 := atPoint (toZMod p) r
  have hL : g0 L ≠ 0 := by simpa only [L,g0,RingHom.map_det,RingHom.mapMatrix_apply,N] using hdet
  have transfer (e : ℕ) (he : 1 ≤ e) (P : Polynomial (pIntSubring p)) (h : f P = 0) :
      atPoint (toZModPow p e) (A e he) P = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (hF P h e he) (hroot e he)
  have hcL : f L ≠ 0 := by
    intro bad
    have H := DFunLike.congr_fun (atPoint_compat p (le_refl 1) (hA 1 (le_refl 1))) L
    rw [RingHom.comp_apply,transfer 1 (le_refl 1) L bad,map_zero] at H
    exact hL H.symm
  have hvT := cramer_coordinate M rows f v hv hM
  refine ⟨L,T,rfl,hL,hcL,hvT,?_⟩
  intro e he
  let g := atPoint (toZModPow p e) (A e he)
  let π := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  have compat (P) : π (g P) = g0 P := DFunLike.congr_fun (atPoint_compat p he (hA e he)) P
  have hu : IsUnit (g L) := unit_of_reduction p he _ (fun h => hL ((compat L).symm.trans h))
  let u : Fin (n+1) → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun i => g (T i) * (g L)⁻¹)
  have huT (i) : g L * u i.succ = g (T i) := by
    change g L * (g (T i) * (g L)⁻¹) = _
    rw [mul_left_comm,ZMod.mul_inv_of_unit _ hu,mul_one]
  refine ⟨hu,?_,?_⟩
  · intro b c d P hP
    let x := ![a,v b.succ,v c.succ,v d.succ]
    let y := ![A e he,u b.succ,u c.succ,u d.succ]
    let t := ![L * X,T b,T c,T d]
    have hx (i : Fin 4) : f (t i) = f L * x i := by
      fin_cases i
      · simp [t,x,f,atPoint]
      · exact (hvT b).symm
      · exact (hvT c).symm
      · exact (hvT d).symm
    have hy (i : Fin 4) : g (t i) = g L * y i := by
      fin_cases i
      · simp [t,y,g,atPoint]
      · exact (huT b).symm
      · exact (huT c).symm
      · exact (huT d).symm
    have H := transfer_fractions f g C L hu (transfer e he) x y t hx hy P
    have hfC : f.comp C = toComplex p := by ext z; simp [f,atPoint]
    have hgC : g.comp C = toZModPow p e := by ext z; simp [g,atPoint]
    rw [hfC,hgC] at H
    simp only [MvPolynomial.coe_eval₂Hom] at H
    exact (MvPolynomial.eval_map ..).trans (H ((MvPolynomial.eval_map ..).symm.trans hP))
  · intro v0 hv0 hM0 i
    refine Fin.cases (by change π 1 = v0 0; rw [map_one,hv0]) (fun j => ?_) i
    have H := congrArg π (huT j)
    rw [map_mul,compat,compat] at H
    exact mul_left_cancel₀ hL (H.trans (cramer_coordinate M rows g0 v0 hv0 hM0 j).symm)

end XiongTransfer

namespace XiongElim

open scoped BigOperators
open Matrix

def splitPair (n : ℕ) : ℕ × ℕ :=
  match n with
  | 6 => (2, 3)
  | 10 => (2, 5)
  | 12 => (4, 3)
  | 14 => (2, 7)
  | 15 => (3, 5)
  | 18 => (2, 9)
  | 20 => (4, 5)
  | 21 => (3, 7)
  | 22 => (2, 11)
  | 24 => (8, 3)
  | 26 => (2, 13)
  | 28 => (4, 7)
  | 30 => (2, 15)
  | 33 => (3, 11)
  | 34 => (2, 17)
  | 35 => (5, 7)
  | 36 => (4, 9)
  | 38 => (2, 19)
  | 39 => (3, 13)
  | 40 => (8, 5)
  | 42 => (2, 21)
  | 44 => (4, 11)
  | 45 => (9, 5)
  | 46 => (2, 23)
  | 48 => (16, 3)
  | 50 => (2, 25)
  | 51 => (3, 17)
  | 52 => (4, 13)
  | 54 => (2, 27)
  | 55 => (5, 11)
  | 56 => (8, 7)
  | 57 => (3, 19)
  | 58 => (2, 29)
  | 60 => (4, 15)
  | 62 => (2, 31)
  | 63 => (9, 7)
  | 65 => (5, 13)
  | 66 => (2, 33)
  | 68 => (4, 17)
  | 69 => (3, 23)
  | 70 => (2, 35)
  | _ => (n, 1)

theorem splitPair_spec (n : ℕ) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) :
    0 < (splitPair n).1 ∧ 0 < (splitPair n).2 ∧
    (splitPair n).1 * (splitPair n).2 = n ∧ Nat.Coprime (splitPair n).1 (splitPair n).2 := by
  exact (by decide : ∀ i : Fin 71, 1 < (splitPair i).2 →
    0 < (splitPair i).1 ∧ 0 < (splitPair i).2 ∧
    (splitPair i).1 * (splitPair i).2 = i ∧ Nat.Coprime (splitPair i).1 (splitPair i).2)
    ⟨n, by omega⟩ hs

structure Block where
  lo : ℕ
  hi : ℕ
  size : ℕ
  holes : Fin size → ℕ
  rows : Fin size → ℕ

def unitBlock (i : ℕ) : Block := ⟨i-1, i+1, 1, fun _ => i, fun _ => i+1⟩

def skipBlock (i : ℕ) : Block := ⟨i-1, i, 0, Fin.elim0, Fin.elim0⟩

def block1 : Block := ⟨7, 15, 4, ![8,9,11,13], ![10,12,14,15]⟩
def block2 : Block := ⟨15, 22, 3, ![16,17,19], ![18,20,22]⟩
def block3 : Block := ⟨30, 34, 2, ![31,32], ![33,34]⟩

def schedule : List Block := [
unitBlock 5, skipBlock 7, block1, block2,
  unitBlock 23, unitBlock 25, unitBlock 27, unitBlock 29,
  block3, skipBlock 35, skipBlock 36, unitBlock 37,
  skipBlock 39, skipBlock 40, unitBlock 41, unitBlock 43,
  skipBlock 45, skipBlock 46, unitBlock 47, unitBlock 49,
  skipBlock 51, skipBlock 52, unitBlock 53, skipBlock 55,
  skipBlock 56, skipBlock 57, skipBlock 58, unitBlock 59,
  unitBlock 61, skipBlock 63, unitBlock 64, skipBlock 66,
  unitBlock 67, skipBlock 69, skipBlock 70]

variable {R S : Type*} [CommRing R] [CommRing S]

def kernelCoeff (y : ℕ → R) (n i : ℕ) : R :=
  if 0 < i ∧ i < n then y (n-i) else 0

def Block.mat (q : Block) (y : ℕ → R) : Matrix (Fin q.size) (Fin q.size) R :=
  fun i j => kernelCoeff y (q.rows i) (q.holes j)

/-- Laplace expansion. The schedule uses orders at most four. -/
def detEval : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1 : R)^j.val * A 0 j * detEval (A.submatrix Fin.succ j.succAbove)

theorem detEval_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : detEval A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, detEval]
    simp only [ih]

def adjEval : {n : ℕ} → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, _ => fun i => Fin.elim0 i
  | _+1, A => fun i j => (-1 : R)^(j.val+i.val) * detEval (A.submatrix j.succAbove i.succAbove)

theorem adjEval_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : adjEval A = A.adjugate := by
  funext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, adjEval, detEval_eq]

def detBlock1 (y : ℕ → R) := detEval (block1.mat y)
def detBlock2 (y : ℕ → R) := detEval (block2.mat y)
def detBlock3 (y : ℕ → R) := detEval (block3.mat y)

def convolution (y b : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.Ico 1 n, y (n-i) * b i

def equation (lam : R) (y b : ℕ → R) (n : ℕ) : R :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  convolution y b n - b m * convolution y b s - b s * convolution y b m -
    lam * convolution y b m * convolution y b s

def Block.base (q : Block) (old : ℕ → R) (i : ℕ) : R :=
  if i ≤ q.lo ∨ i = 7 then old i else
  if 1 < (splitPair i).2 then old (splitPair i).1 * old (splitPair i).2 else 0

def Block.correction (q : Block) (x : Fin q.size → R) (i : ℕ) : R :=
  ∑ j, if q.holes j = i then x j else 0

def Block.inverse (q : Block) (i₁ i₂ i₃ : R) : R :=
  if q.size = 4 then i₁ else if q.size = 3 then i₂ else if q.size = 2 then i₃ else 1

noncomputable def Block.solve (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (old : ℕ → R) : Fin q.size → R :=
  fun j => q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ
    (fun i => -equation lam y (q.base old) (q.rows i))) j

noncomputable def Block.step (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (old : ℕ → R) : ℕ → R :=
  let x := q.solve lam y i₁ i₂ i₃ old
  fun i => q.base old i + q.correction x i

def initial (a b c d : R) : ℕ → R
  | 1 => 1
  | 2 => a
  | 3 => b
  | 4 => c
  | 7 => d
  | _ => 0

structure Result (R : Type*) where
  bVal : ℕ → R
  freeEq : ℕ → R

/-- The array stores all coefficients through the end of the current block. -/
structure CoeffCache (T : Type*) where
  values : Array T
  fallback : ℕ → T

def CoeffCache.build {T : Type*} (n : ℕ) (g : ℕ → T) : CoeffCache T :=
  ⟨Array.ofFn (fun j : Fin n => g j), g⟩

def CoeffCache.read {T : Type*} (v : CoeffCache T) (n : ℕ) : T :=
  if h : n < v.values.size then v.values[n] else v.fallback n

private theorem cache_read {T : Type*} (n : ℕ) (g : ℕ → T) : (CoeffCache.build n g).read = g := by
  funext i
  simp [CoeffCache.build, CoeffCache.read]

def Block.evalStep (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : CoeffCache R) :
    CoeffCache R :=
  let rhs := Vector.ofFn (fun j => -equation lam y (q.base old.read) (q.rows j))
  let cof := adjEval (q.mat y)
  let x := Vector.ofFn (fun k => q.inverse i₁ i₂ i₃ * (∑ j, cof k j * rhs[j.val]))
  CoeffCache.build (q.hi+1) (fun i => q.base old.read i + q.correction (fun j => x[j.val]) i)

private theorem evalStep_eq (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : CoeffCache R) :
    (q.evalStep lam y i₁ i₂ i₃ old).read = q.step lam y i₁ i₂ i₃ old.read := by
  simp only [Block.evalStep, cache_read, Vector.getElem_ofFn, adjEval_eq]
  rfl

private theorem evalFold_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (l : List Block) (v : CoeffCache R) :
    (l.foldl (fun old q => q.evalStep lam y i₁ i₂ i₃ old) v).read =
    l.foldl (fun old q => q.step lam y i₁ i₂ i₃ old) v.read := by
  induction l generalizing v with
  | nil => rfl
  | cons q l ih => rw [List.foldl_cons, List.foldl_cons, ih, evalStep_eq]

def computeValues (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  (schedule.foldl (fun old q => q.evalStep lam y i₁ i₂ i₃ old)
    (CoeffCache.build 8 (initial a b c d))).read

def resultOfValues (lam : R) (y w : ℕ → R) : Result R := ⟨w, equation lam y w⟩

def runElim (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : Result R :=
  resultOfValues lam y (computeValues lam y i₁ i₂ i₃ a b c d)

private theorem freeEq_values (lam : R) (y w : ℕ → R) :
    (resultOfValues lam y w).freeEq = equation lam y (resultOfValues lam y w).bVal := rfl

theorem runElim_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    runElim lam y i₁ i₂ i₃ a b c d =
    let vals := schedule.foldl (fun old q => q.step lam y i₁ i₂ i₃ old) (initial a b c d)
    ⟨vals, equation lam y vals⟩ := by
  simp only [runElim, resultOfValues, computeValues, evalFold_eq, cache_read]

theorem runElim_freeEq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq =
    equation lam y (runElim lam y i₁ i₂ i₃ a b c d).bVal :=
  freeEq_values lam y (computeValues lam y i₁ i₂ i₃ a b c d)

def freeIndices : List ℕ := [21,35,36,39,40,45,46,51,52,55,56,57,58,63,66,69,70]

theorem map_convolution (φ : R →+* S) (y b : ℕ → R) (n : ℕ) :
    φ (convolution y b n) = convolution (φ ∘ y) (φ ∘ b) n := by
  simp [convolution]

theorem map_equation (φ : R →+* S) (lam : R) (y b : ℕ → R) (n : ℕ) :
    φ (equation lam y b n) = equation (φ lam) (φ ∘ y) (φ ∘ b) n := by
  simp [equation, map_convolution, Function.comp_def]

theorem map_base (φ : R →+* S) (q : Block) (b : ℕ → R) :
    φ ∘ q.base b = q.base (φ ∘ b) := by
  funext i
  simp [Block.base, apply_ite φ]

theorem map_mat (φ : R →+* S) (q : Block) (y : ℕ → R) :
    φ.mapMatrix (q.mat y) = q.mat (φ ∘ y) := by
  ext i j
  simp [Block.mat, kernelCoeff, apply_ite φ]

theorem map_step (φ : R →+* S) (q : Block) (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R) :
    φ ∘ q.step lam y i₁ i₂ i₃ b =
    q.step (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (φ ∘ b) := by
  have ha := φ.map_adjugate (q.mat y)
  rw [map_mat] at ha
  have he (i j : Fin q.size) := congrFun (congrFun ha i) j
  have hb (i : ℕ) : φ (q.base b i) = q.base (φ ∘ b) i := congrFun (map_base φ q b) i
  funext n
  simp only [Function.comp_apply, Block.step, map_add, Block.correction, map_sum,
    apply_ite φ, map_zero, Block.solve, map_mul, Matrix.mulVec, dotProduct, map_neg,
    map_equation, map_base, Block.inverse, map_one, hb, RingHom.mapMatrix_apply,
    Matrix.map_apply] at he ⊢
  simp only [he]

theorem map_runElim (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    let e := runElim lam y i₁ i₂ i₃ a b c d
    let f := runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (φ a) (φ b) (φ c) (φ d)
    φ ∘ e.bVal = f.bVal ∧ φ ∘ e.freeEq = f.freeEq := by
  have go (l : List Block) (b₀ : ℕ → R) :
      φ ∘ l.foldl (fun b q => q.step lam y i₁ i₂ i₃ b) b₀ =
      l.foldl (fun b q => q.step (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) b) (φ ∘ b₀) := by
    induction l generalizing b₀ with
    | nil => rfl
    | cons h t ih => rw [List.foldl_cons, List.foldl_cons, ih, map_step]
  have hi : φ ∘ initial a b c d = initial (φ a) (φ b) (φ c) (φ d) := by
    funext n
    unfold initial
    simp only [Function.comp_apply]
    split <;> simp
  simp only [runElim, resultOfValues, computeValues, evalFold_eq, cache_read]
  constructor
  · rw [go, hi]
  · funext n
    simp only [Function.comp_apply, map_equation, go, hi]

def Block.Shape (q : Block) : Prop :=
  q.hi ≤ 70 ∧
  (∀ j, q.lo < q.holes j ∧ q.holes j ≠ 7 ∧ (splitPair (q.holes j)).2 = 1) ∧
  (∀ i j, q.holes i = q.holes j → i = j) ∧
  (∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 →
    (∃ j, q.holes j = i.val) ∨ (1 < (splitPair i).2 ∧
      (splitPair i).1 ≤ q.lo ∧ (splitPair i).2 ≤ q.lo)) ∧
  (∀ j, q.rows j ≤ q.hi ∧ 1 < (splitPair (q.rows j)).2 ∧
    (splitPair (q.rows j)).1 ≤ q.lo ∧ (splitPair (q.rows j)).2 ≤ q.lo)

theorem conv_congr {f g : ℕ → R} (y : ℕ → R) {n : ℕ}
    (h : ∀ i < n, f i = g i) : convolution y f n = convolution y g n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_Ico.mp hi).2]

theorem conv_correction (q : Block) (x : Fin q.size → R) (y base : ℕ → R) (n : ℕ) :
    convolution y (fun i => base i + q.correction x i) n =
    convolution y base n + ∑ j, kernelCoeff y n (q.holes j) * x j := by
  simp only [convolution, mul_add, Finset.sum_add_distrib, Block.correction, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_ite, mul_zero, kernelCoeff, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Ico, Nat.succ_le_iff]

def Agrees (b old : ℕ → R) (k : ℕ) : Prop :=
  ∀ i, i ≤ k ∨ i = 7 → old i = b i

theorem Block.step_sound (q : Block) (shape : q.Shape) (lam : R) (y b old : ℕ → R)
    (i₁ i₂ i₃ : R) (hold : Agrees b old q.lo)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0)
    (hinv : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :
    Agrees b (q.step lam y i₁ i₂ i₃ old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  let x := fun j => b (q.holes j)
  let base := q.base old
  have hearly (i) (hi : i ≤ q.lo ∨ i = 7) : base i = b i := by
    simpa [base, Block.base, hi] using hold i hi
  have outside (i) (hi : ∀ j, q.holes j ≠ i) : q.correction x i = 0 := by
    simp [Block.correction, hi]
  have hfull (i) (hi : i ≤ q.hi ∨ i = 7) : base i + q.correction x i = b i := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · rw [hearly i h, outside i]
      · simp
      · intro j hj
        rcases h with h | h <;> obtain ⟨h₁,h₂,_⟩ := hh j <;> omega
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm'
      · obtain ⟨j,rfl⟩ := hj
        have huniq (l) : q.holes l = q.holes j ↔ l = j := ⟨hinj l j, congrArg _⟩
        simp [base, Block.base, h, (hh j).2.2, Block.correction, huniq, x]
      · obtain ⟨hs,h₁,h₂⟩ := hm'
        change 1 < (splitPair i).2 at hs
        rw [outside i (fun j hj => by rw [← hj, (hh j).2.2] at hs; omega), add_zero]
        simpa [base, Block.base, h, hs, hold _ (Or.inl h₁), hold _ (Or.inl h₂)] using
          (hm i (by omega) hs).symm
  have before (n) (hn : n ≤ q.lo) : convolution y base n = convolution y b n :=
    conv_congr y (fun i hi => hearly i (Or.inl (by omega)))
  have rows : (q.mat y) *ᵥ x = fun j => -equation lam y base (q.rows j) := by
    funext j
    obtain ⟨hn,hs,h₁,h₂⟩ := hr j
    have hc' := conv_correction q x y base (q.rows j)
    rw [conv_congr y (fun i (hi : i < q.rows j) => hfull i (Or.inl (by omega)))] at hc'
    have hz := he (q.rows j) (by omega) hs
    simp only [equation] at hz ⊢
    rw [hearly _ (Or.inl h₁), hearly _ (Or.inl h₂), before _ h₁, before _ h₂]
    change (∑ l, kernelCoeff y (q.rows j) (q.holes l) * x l) = _
    linear_combination hz - hc'
  have hx : q.solve lam y i₁ i₂ i₃ old = x := by
    funext j
    unfold Block.solve
    change q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ (fun i => -equation lam y base (q.rows i))) j = x j
    rw [← rows, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    change q.inverse i₁ i₂ i₃ * ((q.mat y).det * x j) = x j
    rw [← mul_assoc, hinv, one_mul]
  intro i hi
  simpa only [Block.step, hx] using hfull i hi

theorem convolution_reflect (y b : ℕ → R) (n : ℕ) :
    convolution y b n = ∑ i ∈ Finset.Ico 1 n, y i * b (n-i) := by
  have h := Finset.sum_Ico_reflect (fun j => y j * b (n-j)) 1 (m := n) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.sub_sub_self (by have := (Finset.mem_Ico.mp hi).2; omega)]

theorem reduction {lam : ℂ} (hlam : lam ≠ 0) (y b : ℕ → ℂ)
    (bm : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n)
    (cm : let c := fun n => b n + lam * ∑ i ∈ Finset.Ico 1 n, y i * b (n-i)
          ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → c (m*n) = c m * c n) :
    (∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2) ∧
    (∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0) := by
  constructor <;> intro n hn hs <;> obtain ⟨hm,hj,hp,hcop⟩ := splitPair_spec n hn hs
  · simpa only [hp] using bm _ _ hm hj hcop
  · have hb := bm _ _ hm hj hcop
    have h := cm _ _ hm hj hcop
    dsimp only at h
    rw [hp, ← convolution_reflect, ← convolution_reflect, ← convolution_reflect] at h
    rw [hp] at hb
    apply (mul_eq_zero.mp (show lam * equation lam y b n = 0 by
      unfold equation
      linear_combination h - hb)).resolve_left hlam

private theorem unit_inverse (y : ℕ → R) (hy : y 1 = 1) (a b c : R) (i : ℕ) (hi : 0 < i) :
    (unitBlock i).inverse a b c * ((unitBlock i).mat y).det = 1 := by
  change 1 * _ = _
  rw [one_mul]
  exact (Matrix.det_fin_one ((unitBlock i).mat y)).trans (by simpa [unitBlock, Block.mat, kernelCoeff, hi] using hy)

private theorem skip_inverse (y : ℕ → R) (a b c : R) (i : ℕ) :
    (skipBlock i).inverse a b c * ((skipBlock i).mat y).det = 1 := by
  change 1 * Matrix.det (n := Fin 0) _ = 1
  rw [one_mul]
  exact Matrix.det_fin_zero

theorem runElim_sound (lam : ℂ) (y b : ℕ → ℂ) (i₁ i₂ i₃ : ℂ)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (bm : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n)
    (cm : let c := fun n => b n + lam * ∑ i ∈ Finset.Ico 1 n, y i * b (n-i)
          c 1 = 1 ∧ ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → c (m*n) = c m * c n)
    (hlam : lam ≠ 0) (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    (∀ i ≤ 70, b i = e.bVal i) ∧ (∀ n ∈ freeIndices, e.freeEq n = 0) := by
  obtain ⟨hm,he⟩ := reduction hlam y b bm cm.2
  have t₀ : Agrees b (initial (b 2) (b 3) (b 4) (b 7)) 4 := by
    intro i hi
    rcases hi with hi | rfl
    · interval_cases i <;> simp [initial, h₀, h₁]
    · rfl
  have next (q : Block) (s : q.Shape) {old : ℕ → ℂ} (h : Agrees b old q.lo)
      (u : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :=
    q.step_sound s lam y b old i₁ i₂ i₃ h hm he u
  have t1 := next (unitBlock 5) (by unfold Block.Shape; decide) t₀ (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t2 := next (skipBlock 7) (by unfold Block.Shape; decide) t1 (skip_inverse y i₁ i₂ i₃ _)
  have t3 := next (block1) (by unfold Block.Shape; decide) t2 (by change i₁ * (block1.mat y).det = 1; simpa only [detBlock1, detEval_eq] using hI₁)
  have t4 := next (block2) (by unfold Block.Shape; decide) t3 (by change i₂ * (block2.mat y).det = 1; simpa only [detBlock2, detEval_eq] using hI₂)
  have t5 := next (unitBlock 23) (by unfold Block.Shape; decide) t4 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t6 := next (unitBlock 25) (by unfold Block.Shape; decide) t5 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t7 := next (unitBlock 27) (by unfold Block.Shape; decide) t6 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t8 := next (unitBlock 29) (by unfold Block.Shape; decide) t7 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t9 := next (block3) (by unfold Block.Shape; decide) t8 (by change i₃ * (block3.mat y).det = 1; simpa only [detBlock3, detEval_eq] using hI₃)
  have t10 := next (skipBlock 35) (by unfold Block.Shape; decide) t9 (skip_inverse y i₁ i₂ i₃ _)
  have t11 := next (skipBlock 36) (by unfold Block.Shape; decide) t10 (skip_inverse y i₁ i₂ i₃ _)
  have t12 := next (unitBlock 37) (by unfold Block.Shape; decide) t11 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t13 := next (skipBlock 39) (by unfold Block.Shape; decide) t12 (skip_inverse y i₁ i₂ i₃ _)
  have t14 := next (skipBlock 40) (by unfold Block.Shape; decide) t13 (skip_inverse y i₁ i₂ i₃ _)
  have t15 := next (unitBlock 41) (by unfold Block.Shape; decide) t14 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t16 := next (unitBlock 43) (by unfold Block.Shape; decide) t15 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t17 := next (skipBlock 45) (by unfold Block.Shape; decide) t16 (skip_inverse y i₁ i₂ i₃ _)
  have t18 := next (skipBlock 46) (by unfold Block.Shape; decide) t17 (skip_inverse y i₁ i₂ i₃ _)
  have t19 := next (unitBlock 47) (by unfold Block.Shape; decide) t18 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t20 := next (unitBlock 49) (by unfold Block.Shape; decide) t19 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t21 := next (skipBlock 51) (by unfold Block.Shape; decide) t20 (skip_inverse y i₁ i₂ i₃ _)
  have t22 := next (skipBlock 52) (by unfold Block.Shape; decide) t21 (skip_inverse y i₁ i₂ i₃ _)
  have t23 := next (unitBlock 53) (by unfold Block.Shape; decide) t22 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t24 := next (skipBlock 55) (by unfold Block.Shape; decide) t23 (skip_inverse y i₁ i₂ i₃ _)
  have t25 := next (skipBlock 56) (by unfold Block.Shape; decide) t24 (skip_inverse y i₁ i₂ i₃ _)
  have t26 := next (skipBlock 57) (by unfold Block.Shape; decide) t25 (skip_inverse y i₁ i₂ i₃ _)
  have t27 := next (skipBlock 58) (by unfold Block.Shape; decide) t26 (skip_inverse y i₁ i₂ i₃ _)
  have t28 := next (unitBlock 59) (by unfold Block.Shape; decide) t27 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t29 := next (unitBlock 61) (by unfold Block.Shape; decide) t28 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t30 := next (skipBlock 63) (by unfold Block.Shape; decide) t29 (skip_inverse y i₁ i₂ i₃ _)
  have t31 := next (unitBlock 64) (by unfold Block.Shape; decide) t30 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t32 := next (skipBlock 66) (by unfold Block.Shape; decide) t31 (skip_inverse y i₁ i₂ i₃ _)
  have t33 := next (unitBlock 67) (by unfold Block.Shape; decide) t32 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t34 := next (skipBlock 69) (by unfold Block.Shape; decide) t33 (skip_inverse y i₁ i₂ i₃ _)
  have t35 := next (skipBlock 70) (by unfold Block.Shape; decide) t34 (skip_inverse y i₁ i₂ i₃ _)
  let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
  have hv : Agrees b e.bVal 70 := by
    simp only [e, runElim, resultOfValues, computeValues, evalFold_eq, cache_read]
    exact t35
  constructor
  · exact fun i hi => (hv i (Or.inl hi)).symm
  · intro n hn
    have checks : ∀ n ∈ freeIndices, n ≤ 70 ∧ 1 < (splitPair n).2 := by decide
    obtain ⟨hₙ,hs⟩ := checks n hn
    obtain ⟨hp,hq,hmul,_⟩ := splitPair_spec n hₙ hs
    have hp' : (splitPair n).1 ≤ 70 := le_trans (Nat.le_mul_of_pos_right _ hq) (hmul.le.trans hₙ)
    have hq' : (splitPair n).2 ≤ 70 := le_trans (Nat.le_mul_of_pos_left _ hp) (hmul.le.trans hₙ)
    have hc (i) (hi : i ≤ 70) : convolution y e.bVal i = convolution y b i :=
      conv_congr y (fun t ht => hv t (Or.inl (by omega)))
    change e.freeEq n = 0
    rw [show e.freeEq = equation lam y e.bVal from runElim_freeEq ..]
    simp only [equation, hc n hₙ, hc _ hp', hc _ hq', hv _ (Or.inl hp'), hv _ (Or.inl hq')]
    exact he n hₙ hs

abbrev PolyBCD (R : Type*) [CommRing R] := MvPolynomial (Fin 3) (Polynomial R)
noncomputable def scalar : R →+* PolyBCD R := MvPolynomial.C.comp Polynomial.C

def columnPowers : Fin 16 → ℕ × ℕ × ℕ :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(0,3,0),(1,0,0),
    (1,0,1),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0)]

noncomputable def columnIndex (j : Fin 16) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(columnPowers j).1,(columnPowers j).2.1,(columnPowers j).2.2]

def rowNumber : Fin 19 → ℕ := ![21,21,21,35,36,39,40,45,46,51,52,55,56,57,58,63,66,69,70]

def rowFactor (b c : R) (i : Fin 19) : R := if i=1 then c else if i=2 then b else 1

noncomputable def polyRow (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) : PolyBCD R :=
  rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i *
  (runElim (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2)).freeEq (rowNumber i)

noncomputable def polyMatrix (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    Matrix (Fin 19) (Fin 16) (Polynomial R) :=
  fun i j => (polyRow lam y i₁ i₂ i₃ i).coeff (columnIndex j)

noncomputable def monomVec (b c d : R) (j : Fin 16) : R :=
  ∏ k, (![b,c,d] : Fin 3 → R) k ^ columnIndex j k

theorem monomVec_zero (b c d : R) : monomVec b c d 0 = 1 := by
  simp [monomVec, columnIndex, columnPowers, Fin.prod_univ_three]

noncomputable def liftMap (φ : R →+* S) : PolyBCD R →+* PolyBCD S :=
  MvPolynomial.map (Polynomial.mapRingHom φ)

theorem map_polyRow (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    liftMap φ (polyRow lam y i₁ i₂ i₃ i) =
    polyRow (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) i := by
  have h := (map_runElim (liftMap φ) (scalar lam) (scalar ∘ y)
    (scalar i₁) (scalar i₂) (scalar i₃) (MvPolynomial.C Polynomial.X)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)).2
  have he := congrFun h (rowNumber i)
  simpa [polyRow, rowFactor, liftMap, scalar, Function.comp_def, apply_ite (MvPolynomial.map _),
    map_mul] using congrArg (fun z => rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i * z) he

theorem map_polyMatrix (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.map φ) =
    polyMatrix (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) := by
  funext i j
  simpa [liftMap, polyMatrix, MvPolynomial.coeff_map] using
    congrArg (MvPolynomial.coeff (columnIndex j)) (map_polyRow φ lam y i₁ i₂ i₃ i)

/-- The nonnegative exponent triples of weight at most 23 are exactly the 16 columns. -/
def weight (e : Fin 3 →₀ ℕ) := 6*e 0 + 7*e 1 + 10*e 2

def Fits (w : ℕ) (p : PolyBCD R) : Prop := ∀ e ∈ p.support, weight e ≤ w

theorem Fits.mono {v w : ℕ} {p : PolyBCD R} (h : Fits v p) (hle : v ≤ w) : Fits w p :=
  fun e he => (h e he).trans hle

theorem fits_zero (w : ℕ) : Fits w (0 : PolyBCD R) := by simp [Fits]
theorem fits_C (p : Polynomial R) : Fits 0 (MvPolynomial.C p) := by
  intro e he
  have h := (MvPolynomial.support_monomial_subset he)
  have he' : e = 0 := Finset.mem_singleton.mp h
  simp [he', weight]

theorem fits_X (i : Fin 3) : Fits (weight (Finsupp.single i 1)) (MvPolynomial.X i : PolyBCD R) := by
  intro e he
  have he' : e = Finsupp.single i 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  simp [he']

theorem Fits.add {p q : PolyBCD R} {n : ℕ} (h : Fits n p) (g : Fits n q) : Fits n (p+q) := by
  intro e he
  exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (h e) (g e)

theorem Fits.neg {p : PolyBCD R} {n : ℕ} (h : Fits n p) : Fits n (-p) := by
  intro e he
  apply h
  simpa [MvPolynomial.mem_support_iff] using he

theorem Fits.sub {p q : PolyBCD R} {n : ℕ} (h : Fits n p) (g : Fits n q) : Fits n (p-q) := by
  simpa [sub_eq_add_neg] using h.add g.neg

theorem Fits.mul {p q : PolyBCD R} {v w : ℕ} (h : Fits v p) (g : Fits w q) : Fits (v+w) (p*q) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  have h₁ := h x hx
  have h₂ := g y hy
  simp only [weight, Finsupp.add_apply] at *
  omega

theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → PolyBCD R) (w)
    (h : ∀ i ∈ s, Fits w (f i)) : Fits w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  exact h i hi e he

def convWeight (g : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.Ico 1 n).sup g

def eqWeight (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  max (max (convWeight g n) (g m + convWeight g s))
    (max (g s + convWeight g m) (convWeight g m + convWeight g s))

theorem fits_convolution {T : Type*} [CommRing T] (f : T →+* PolyBCD R)
    (hf : ∀ t, Fits 0 (f t)) (y : ℕ → T) (b : ℕ → PolyBCD R) (g : ℕ → ℕ) (n : ℕ)
    (hb : ∀ i < n, Fits (g i) (b i)) :
    Fits (convWeight g n) (convolution (f ∘ y) b n) := by
  apply fits_sum
  intro i hi
  exact ((hf _).mul (hb i (Finset.mem_Ico.mp hi).2)).mono (by
    simpa [convWeight] using (Finset.le_sup (f := g) hi))

theorem fits_equation {T : Type*} [CommRing T] (f : T →+* PolyBCD R)
    (hf : ∀ t, Fits 0 (f t)) (lam : T) (y : ℕ → T) (b : ℕ → PolyBCD R)
    (g : ℕ → ℕ) (cap n : ℕ) (hn : n ≤ cap) (hm : (splitPair n).1 ≤ cap)
    (hs : (splitPair n).2 ≤ cap) (hb : ∀ i ≤ cap, Fits (g i) (b i)) :
    Fits (eqWeight g n) (equation (f lam) (f ∘ y) b n) := by
  have hc (j) (hj : j ≤ cap) := fits_convolution f hf y b g j (fun i hi => hb i (by omega))
  apply Fits.sub
  · apply Fits.sub
    · apply Fits.sub
      · exact (hc n hn).mono (le_trans (le_max_left ..) (le_max_left ..))
      · exact ((hb _ hm).mul (hc _ hs)).mono (le_trans (le_max_right ..) (le_max_left ..))
    · exact ((hb _ hs).mul (hc _ hm)).mono (le_trans (le_max_left ..) (le_max_right ..))
  · exact (((hf lam).mul (hc _ hm)).mul (hc _ hs)).mono (by
      simpa only [zero_add] using (le_trans (le_max_right ..) (le_max_right ..) :
        convWeight g (splitPair n).1 + convWeight g (splitPair n).2 ≤ eqWeight g n))

def coordWeight (i : ℕ) : ℕ := ([
  0,0,0,6,7,7,6,10,13,13,7,13,13,13,10,13,
  16,16,13,16,14,16,13,16,19,19,13,19,17,19,13,19,
  19,19,16,17,20,20,16,19,20,20,16,20,20,20,16,20,
  22,22,19,22,20,22,19,20,23,22,19,23,20,23,19,23,
  23,20,19,23,23,22,17] : List ℕ)[i]?.getD 0

def Block.baseWeight (q : Block) (n : ℕ) : ℕ :=
  if n ≤ q.lo ∨ n = 7 then coordWeight n else
  if 1 < (splitPair n).2 then coordWeight (splitPair n).1 + coordWeight (splitPair n).2 else 0

def Block.WeightCheck (q : Block) : Prop :=
  (∀ i : Fin (q.hi+1), q.baseWeight i ≤ coordWeight i) ∧
  (∀ j k, eqWeight q.baseWeight (q.rows j) ≤ coordWeight (q.holes k))

def FitsState (b : ℕ → PolyBCD R) (n : ℕ) :=
  ∀ i, i ≤ n ∨ i = 7 → Fits (coordWeight i) (b i)

theorem fits_step (q : Block) (shape : q.Shape) (chk : q.WeightCheck) (lam : R)
    (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → PolyBCD R) (hw : FitsState old q.lo) :
    FitsState (q.step (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  have hscalar (t : R) : Fits 0 (scalar t) := fits_C _
  have hb (i) (hi : i ≤ q.hi ∨ i = 7) : Fits (q.baseWeight i) (q.base old i) := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · simpa only [Block.baseWeight, Block.base, if_pos h] using hw i h
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      simp only [Block.baseWeight, Block.base, if_neg h]
      split
      · rename_i hs
        rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm
        · obtain ⟨j,hj⟩ := hj
          change q.holes j = i at hj
          rw [← hj, (hh j).2.2] at hs
          omega
        · exact (hw _ (Or.inl hm.2.1)).mul (hw _ (Or.inl hm.2.2))
      · exact fits_zero _
  have hsolve (k : Fin q.size) : Fits (coordWeight (q.holes k))
      (q.solve (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old k) := by
    have ha := (scalar (R := R)).map_adjugate (q.mat y)
    rw [map_mat] at ha
    have hentry (i j) : scalar ((q.mat y).adjugate i j) = (q.mat (scalar ∘ y)).adjugate i j :=
      congrFun (congrFun ha i) j
    have hi : scalar (q.inverse i₁ i₂ i₃) = q.inverse (scalar i₁) (scalar i₂) (scalar i₃) := by
      simp only [Block.inverse, apply_ite (scalar (R := R)), map_one]
    unfold Block.solve
    rw [← hi]
    rw [← Nat.zero_add (coordWeight (q.holes k))]
    apply Fits.mul (hscalar _)
    change Fits _ (∑ j, _)
    apply fits_sum
    intro j _
    dsimp only
    rw [← hentry k j]
    obtain ⟨hn,hs,hm,hj⟩ := hr j
    obtain ⟨hp,hq,hn',_⟩ := splitPair_spec _ (hn.trans hl) hs
    have h₁ := (Nat.le_mul_of_pos_right (splitPair (q.rows j)).1 hq).trans (hn'.le.trans hn)
    have h₂ := (Nat.le_mul_of_pos_left (splitPair (q.rows j)).2 hp).trans (hn'.le.trans hn)
    have he := fits_equation scalar hscalar lam y (q.base old) q.baseWeight q.hi (q.rows j)
      hn h₁ h₂ (fun i hi => hb i (Or.inl hi))
    exact ((hscalar _).mul he.neg).mono (by simpa using chk.2 j k)
  intro i hi
  apply Fits.add
  · exact (hb i hi).mono (by rcases hi with hi | rfl
                             · exact chk.1 ⟨i, by omega⟩
                             · simp [Block.baseWeight])
  · apply fits_sum
    intro j _
    split
    · rename_i h
      rw [← h]
      exact hsolve j
    · exact fits_zero _

noncomputable def polyResult (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) : Result (PolyBCD R) :=
  runElim (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

theorem polyRow_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    polyRow lam y i₁ i₂ i₃ i = rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i *
      equation (scalar lam) (scalar ∘ y) (polyResult lam y i₁ i₂ i₃).bVal (rowNumber i) := by
  unfold polyRow polyResult
  rw [runElim_freeEq]

private theorem fits_initial : FitsState
    (initial (MvPolynomial.C Polynomial.X : PolyBCD R) (MvPolynomial.X 0)
      (MvPolynomial.X 1) (MvPolynomial.X 2)) 4 := by
  intro i hi
  rcases hi with hi | rfl
  · interval_cases i
    · exact fits_zero _
    · change Fits 0 (1 : PolyBCD R)
      simpa only [map_one] using (fits_C (1 : Polynomial R))
    · exact fits_C _
    · exact (fits_X 0).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
    · exact (fits_X 1).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
  · exact (fits_X 2).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem fits_result (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) :
    FitsState (polyResult lam y i₁ i₂ i₃).bVal 70 := by
  have next (q : Block) (s : q.Shape) (c : q.WeightCheck) {old : ℕ → PolyBCD R}
      (h : FitsState old q.lo) := fits_step q s c lam y i₁ i₂ i₃ old h
  have t1 := next (unitBlock 5) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) (fits_initial (R := R))
  have t2 := next (skipBlock 7) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t1
  have t3 := next (block1) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t2
  have t4 := next (block2) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t3
  have t5 := next (unitBlock 23) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t4
  have t6 := next (unitBlock 25) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t5
  have t7 := next (unitBlock 27) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t6
  have t8 := next (unitBlock 29) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t7
  have t9 := next (block3) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t8
  have t10 := next (skipBlock 35) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t9
  have t11 := next (skipBlock 36) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t10
  have t12 := next (unitBlock 37) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t11
  have t13 := next (skipBlock 39) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t12
  have t14 := next (skipBlock 40) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t13
  have t15 := next (unitBlock 41) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t14
  have t16 := next (unitBlock 43) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t15
  have t17 := next (skipBlock 45) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t16
  have t18 := next (skipBlock 46) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t17
  have t19 := next (unitBlock 47) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t18
  have t20 := next (unitBlock 49) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t19
  have t21 := next (skipBlock 51) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t20
  have t22 := next (skipBlock 52) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t21
  have t23 := next (unitBlock 53) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t22
  have t24 := next (skipBlock 55) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t23
  have t25 := next (skipBlock 56) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t24
  have t26 := next (skipBlock 57) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t25
  have t27 := next (skipBlock 58) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t26
  have t28 := next (unitBlock 59) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t27
  have t29 := next (unitBlock 61) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t28
  have t30 := next (skipBlock 63) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t29
  have t31 := next (unitBlock 64) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t30
  have t32 := next (skipBlock 66) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t31
  have t33 := next (unitBlock 67) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t32
  have t34 := next (skipBlock 69) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t33
  have t35 := next (skipBlock 70) (by unfold Block.Shape; decide) (by unfold Block.WeightCheck; decide) t34
  simp only [polyResult, runElim, resultOfValues, computeValues, evalFold_eq, cache_read]
  exact t35

def factorWeight (i : Fin 19) : ℕ := if i=1 then 7 else if i=2 then 6 else 0

set_option maxRecDepth 8192 in
theorem fits_row (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    Fits 23 (polyRow lam y i₁ i₂ i₃ i) := by
  have check : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70 ∧ factorWeight i + eqWeight coordWeight (rowNumber i) ≤ 23 := by decide
  obtain ⟨hn,hm,hs,hle⟩ := check i
  have hf : Fits (factorWeight i) (rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i : PolyBCD R) := by
    unfold factorWeight rowFactor
    split
    · exact (fits_X 1).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
    · split
      · exact (fits_X 0).mono (by norm_num [weight, Finsupp.single_apply, coordWeight]; decide)
      · simpa only [map_one] using (fits_C (1 : Polynomial R))
  rw [polyRow_eq]
  exact (hf.mul (fits_equation scalar (fun t => fits_C _) lam y (polyResult lam y i₁ i₂ i₃).bVal coordWeight 70 _ hn hm hs
    (fun j hj => fits_result lam y i₁ i₂ i₃ j (Or.inl hj)))).mono hle

theorem columnIndex_injective : Function.Injective columnIndex := by
  have h : ∀ i j : Fin 16, columnPowers i = columnPowers j → i = j := by decide
  intro i j hij
  apply h
  have h₀ := DFunLike.congr_fun hij 0
  have h₁ := DFunLike.congr_fun hij 1
  have h₂ := DFunLike.congr_fun hij 2
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

theorem index_of_weight_le (e : Fin 3 →₀ ℕ) (h : weight e ≤ 23) :
    ∃ j, columnIndex j = e := by
  unfold weight at h
  have check : ∀ b c d : Fin 4, 6*b.val + 7*c.val + 10*d.val ≤ 23 →
      ∃ j, columnPowers j = (b.val,c.val,d.val) := by decide
  obtain ⟨j,hj⟩ := check ⟨e 0, by omega⟩ ⟨e 1, by omega⟩ ⟨e 2, by omega⟩ h
  refine ⟨j, ?_⟩
  ext i
  fin_cases i <;> simp [columnIndex, hj]

theorem polyRow_support (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (i : Fin 19) :
    (polyRow lam y i₁ i₂ i₃ i).support ⊆ Finset.univ.image columnIndex := by
  classical
  intro e he
  obtain ⟨j,rfl⟩ := index_of_weight_le e (fits_row lam y i₁ i₂ i₃ i e he)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem eval_polyRow (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) (i : Fin 19) :
    (polyRow lam y i₁ i₂ i₃ i).eval₂ (Polynomial.evalRingHom a) ![b,c,d] =
    rowFactor b c i * (runElim lam y i₁ i₂ i₃ a b c d).freeEq (rowNumber i) := by
  let φ : PolyBCD R →+* R := MvPolynomial.eval₂Hom (Polynomial.evalRingHom a) ![b,c,d]
  have h := (map_runElim φ (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃)
    (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)).2
  have he := congrFun h (rowNumber i)
  change φ (rowFactor (MvPolynomial.X 0) (MvPolynomial.X 1) i * _) = _
  rw [map_mul]
  simpa [φ, scalar, Function.comp_def, rowFactor, apply_ite φ,
    apply_ite (MvPolynomial.eval₂ _ _)] using
    congrArg (fun z => rowFactor b c i * z) he

theorem polyMatrix_mulVec (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R)
    (h : ∀ n ∈ freeIndices, (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = 0) :
    (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a) *ᵥ monomVec b c d = 0 := by
  classical
  funext i
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → R) k ^ e k
  change (∑ j, term (columnIndex j)) = 0
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)]
  rw [← Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term, MvPolynomial.notMem_support_iff.mp hₑ])]
  have he := eval_polyRow lam y i₁ i₂ i₃ a b c d i
  rw [h _ ((by decide : ∀ i : Fin 19, rowNumber i ∈ freeIndices) i), mul_zero,
    MvPolynomial.eval₂_eq'] at he
  exact he

end XiongElim

namespace XiongDegree

open Polynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A zero entry imposes no inequality on an integer potential. -/
def DegLE (p : Polynomial K) (z : ℤ) := p ≠ 0 → (p.natDegree : ℤ) ≤ z

theorem det_degree_of_potentials {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial K)) (r t : n → ℤ) (bound : ℕ)
    (h : ∀ i j, DegLE (M i j) (r i + t j))
    (hs : ∑ i, r i + ∑ j, t j ≤ (bound : ℤ)) : M.det.natDegree ≤ bound := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, M (σ i) i).natDegree ≤ bound := by
    by_cases hz : ∃ i, M (σ i) i = 0
    · obtain ⟨i,hi⟩ := hz
      have hzero : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hzero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i (hz i))
      rw [Finset.sum_add_distrib, Equiv.sum_comp] at hh
      have hb : ∑ i, (M (σ i) i).natDegree ≤ bound := by exact_mod_cast hh.trans hs
      exact (Polynomial.natDegree_prod_le _ _).trans hb
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg | sg
  · simpa only [sg, one_smul] using hp
  · simpa only [sg, Units.neg_smul, one_smul, Polynomial.natDegree_neg] using hp

abbrev Square (K : Type*) [Field K] := Matrix (Fin 16) (Fin 16) (Polynomial K)

section Operations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def addColumn (M : Matrix ι ι (Polynomial K)) (dst src : ι) (p : Polynomial K) :=
  M.updateCol dst (fun i => M i dst + p • M i src)

noncomputable def scaleColumn (M : Matrix ι ι (Polynomial K)) (j : ι) :=
  M.updateCol j ((Polynomial.X : Polynomial K) • fun i => M i j)

theorem det_addColumn (M : Matrix ι ι (Polynomial K)) (i j : ι) (h : i ≠ j) (p : Polynomial K) :
    (addColumn M i j p).det = M.det := Matrix.det_updateCol_add_smul_self M h p

theorem det_scaleColumn (M : Matrix ι ι (Polynomial K)) (j : ι) :
    (scaleColumn M j).det = Polynomial.X * M.det := by
  rw [scaleColumn, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

/-- Scale three destination columns by X before adding their source columns.
This clears the Laurent denominators and multiplies the determinant by X cubed. -/
noncomputable def transform (M : Matrix ι ι (Polynomial K)) (u v : K)
    (b bc bcd bcc d dd cd : ι) :=
  let h := Polynomial.C (u^2-v+1)
  let N := scaleColumn (scaleColumn (scaleColumn M bc) bcd) bcc
  let N := addColumn N b d (-Polynomial.C u * Polynomial.X)
  let N := addColumn N bc cd (-Polynomial.C u * Polynomial.X^2)
  let N := addColumn N bc d h
  let N := addColumn N bcd dd h
  addColumn N bcc cd h

theorem det_transform (M : Matrix ι ι (Polynomial K)) (u v : K)
    (b bc bcd bcc d dd cd : ι) (h₁ : b ≠ d) (h₂ : bc ≠ cd) (h₃ : bc ≠ d)
    (h₄ : bcd ≠ dd) (h₅ : bcc ≠ cd) :
    (transform M u v b bc bcd bcc d dd cd).det = Polynomial.X^3 * M.det := by
  simp only [transform, det_addColumn _ _ _ h₅, det_addColumn _ _ _ h₄,
    det_addColumn _ _ _ h₃, det_addColumn _ _ _ h₂, det_addColumn _ _ _ h₁, det_scaleColumn]
  ring

end Operations

noncomputable def sheared (M : Square K) (u v : K) := transform M u v 7 9 10 11 1 2 4

theorem det_sheared (M : Square K) (u v : K) :
    (sheared M u v).det = Polynomial.X^3 * M.det :=
  det_transform M u v 7 9 10 11 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)

def shift (j : Fin 16) : ℤ := if j=9 ∨ j=10 ∨ j=11 then 1 else 0

def minorRows : Fin 4 → Fin 16 → Fin 19 := ![
![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16],
  ![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18],
  ![0,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18]]

def rowPotential : Fin 4 → Fin 16 → ℤ := ![
  ![-3,0,-1,-2,-2,-2,-2,-2,-2,-1,-1,-1,-1,-1,-1,-1],
  ![-3,0,-1,-2,-2,-2,-2,-2,-2,-1,-1,-1,-1,-1,-1,-1],
  ![-3,-1,-2,-2,-2,-2,-2,-2,-1,-1,-1,-1,-1,-1,-1,0],
  ![-2,0,-1,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0]]

def colPotential : Fin 4 → Fin 16 → ℤ := ![
  ![7,5,2,5,3,3,0,5,3,3,0,1,4,1,2,2],
  ![7,5,2,5,3,3,0,5,3,3,0,1,4,1,2,2],
  ![7,5,2,5,3,3,0,5,3,3,0,1,4,1,2,2],
  ![6,4,1,4,2,2,0,4,2,2,0,0,3,0,1,1]]

def minorBound : Fin 4 → ℕ := ![23,23,23,24]

theorem potential_sum (k : Fin 4) :
    ∑ i, rowPotential k i + ∑ j, (colPotential k j + shift j) = (minorBound k : ℤ) + 3 := by
  exact (by decide : ∀ k : Fin 4, ∑ i, rowPotential k i +
    ∑ j, (colPotential k j + shift j) = (minorBound k : ℤ) + 3) k

theorem minor_degree_of_entries (M : Matrix (Fin 19) (Fin 16) (Polynomial K))
    (u v : K) (k : Fin 4)
    (h : ∀ i j, DegLE (sheared (M.submatrix (minorRows k) id) u v i j)
      (rowPotential k i + (colPotential k j + shift j))) :
    (M.submatrix (minorRows k) id).det.natDegree ≤ minorBound k := by
  let N := M.submatrix (minorRows k) id
  have ht := det_degree_of_potentials (sheared N u v) (rowPotential k)
    (fun j => colPotential k j + shift j) (minorBound k + 3) h
    (by simpa using (potential_sum k).le)
  rw [det_sheared] at ht
  change N.det.natDegree ≤ minorBound k
  by_cases hn : N.det = 0
  · simp [hn]
  · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,
        Polynomial.natDegree_X_pow] at ht
    omega

end XiongDegree

namespace XiongElim

open scoped BigOperators
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S]

def rawPairs : Fin 16 → List (Fin 16 × Fin 16) := ![
  [(0,0)],
  [(0,1),(1,0)],
  [(0,2),(1,1),(2,0)],
  [(0,3),(3,0)],
  [(0,4),(1,3),(3,1),(4,0)],
  [(0,5),(3,3),(5,0)],
  [(0,6),(3,5),(5,3),(6,0)],
  [(0,7),(7,0)],
  [(0,8),(1,7),(7,1),(8,0)],
  [(0,9),(3,7),(7,3),(9,0)],
  [(0,10),(1,9),(3,8),(4,7),(7,4),(8,3),(9,1),(10,0)],
  [(0,11),(3,9),(5,7),(7,5),(9,3),(11,0)],
  [(0,12),(7,7),(12,0)],
  [(0,13),(1,12),(7,8),(8,7),(12,1),(13,0)],
  [(0,14),(3,12),(7,9),(9,7),(12,3),(14,0)],
  [(0,15),(7,12),(12,7),(15,0)]]

private theorem column_add_iff (i j k : Fin 16) :
    columnIndex i + columnIndex j = columnIndex k ↔
    columnPowers i + columnPowers j = columnPowers k := by
  constructor
  · intro h
    exact Prod.ext (DFunLike.congr_fun h 0)
      (Prod.ext (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 2))
  · intro h
    ext t
    fin_cases t
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h

theorem coeff_product (p q : PolyBCD R) (k : Fin 16) :
    (p*q).coeff (columnIndex k) = ((rawPairs k).map (fun ij =>
      p.coeff (columnIndex ij.1) * q.coeff (columnIndex ij.2))).sum := by
  classical
  have hn : ∀ k, (rawPairs k).Nodup := by decide
  have hm : ∀ i j k, (i,j) ∈ rawPairs k ↔ columnPowers i + columnPowers j = columnPowers k := by decide
  have hweight (k) : weight (columnIndex k) ≤ 23 := by
    change 6*(columnPowers k).1 + 7*(columnPowers k).2.1 + 10*(columnPowers k).2.2 ≤ 23
    exact (by decide : ∀ j, 6*(columnPowers j).1 + 7*(columnPowers j).2.1 +
      10*(columnPowers j).2.2 ≤ 23) k
  rw [MvPolynomial.coeff_mul, ← List.sum_toFinset _ (hn k)]
  symm
  apply Finset.sum_bij (fun ij _ => (columnIndex ij.1, columnIndex ij.2))
  · intro ij hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr ((column_add_iff ..).mpr ((hm ..).mp (List.mem_toFinset.mp hij)))
  · intro i _ j _ h
    exact Prod.ext (columnIndex_injective (congrArg Prod.fst h))
      (columnIndex_injective (congrArg Prod.snd h))
  · intro xy hxy
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have hw := hweight k
    rw [← ha] at hw
    have hadd : weight (xy.1+xy.2) = weight xy.1 + weight xy.2 := by simp [weight, Nat.mul_add]; omega
    rw [hadd] at hw
    obtain ⟨i,hi⟩ := index_of_weight_le xy.1 (by omega)
    obtain ⟨j,hj⟩ := index_of_weight_le xy.2 (by omega)
    refine ⟨(i,j), List.mem_toFinset.mpr ((hm ..).mpr ((column_add_iff ..).mp ?_)), Prod.ext hi hj⟩
    simpa only [hi,hj] using ha
  · intros
    rfl

/-- Additional product terms for the five linear forms. A triple (t,i,j)
contributes X to the power t times feature i of the first factor and feature j of the second.
The two rules for the fourth form give separate upper bounds for the same polynomial. -/
def extraRules (flip : Bool) : Fin 5 → List (ℕ × Fin 21 × Fin 21) := ![
  [(0,0,16),(0,16,0)],
  [(0,0,17),(0,17,0),(1,3,16),(1,16,3)],
  [(0,0,18),(0,18,0),(1,3,7),(1,7,3)],
  (if flip then [(0,0,19),(0,19,0),(1,3,8),(1,8,3),(1,4,7),(1,7,4),(0,18,1),(1,1,9)] else [(0,0,19),(0,19,0),(1,3,8),(1,8,3),(1,4,7),(1,7,4),(0,1,18),(1,9,1)]),
  [(0,0,20),(0,20,0),(0,3,18),(0,18,3),(1,5,7),(1,7,5)]]

def widen (i : Fin 16) : Fin 21 := ⟨i, by omega⟩

def rules (flip : Bool) (k : Fin 21) : List (ℕ × Fin 21 × Fin 21) :=
  if hk : k.val < 16 then (rawPairs ⟨k,hk⟩).map (fun ij => (0,widen ij.1,widen ij.2))
  else extraRules flip ⟨k.val-16, by omega⟩

/-- Slots 0 through 15 are ordinary coefficients. The remaining slots hold
Φ₁, XΦ₂, XΦ₂′, XΦ₃, and XΦ₄, so every entry is an ordinary polynomial. -/
noncomputable def feature (u v : R) (p : PolyBCD R) (k : Fin 21) : Polynomial R :=
  let c := fun j => p.coeff (columnIndex j)
  let x := Polynomial.X
  let z := Polynomial.C u
  let h := Polynomial.C (u^2-v+1)
  if hk : k.val < 16 then c ⟨k,hk⟩ else
    (![c 7-z*x*c 1, x*c 9-z*x^2*c 4+h*c 1, x*c 9+h*c 1,
      x*c 10+h*c 2, x*c 11+h*c 4] : Fin 5 → Polynomial R) ⟨k.val-16, by omega⟩

theorem feature_raw (u v : R) (p : PolyBCD R) (j : Fin 16) :
    feature u v p (widen j) = p.coeff (columnIndex j) := by
  simp [feature, widen, j.isLt]

theorem feature_product (u v : R) (p q : PolyBCD R) (k : Fin 21) (flip : Bool) :
    feature u v (p*q) k = ((rules flip k).map (fun t =>
      Polynomial.X^t.1 * feature u v p t.2.1 * feature u v q t.2.2)).sum := by
  by_cases hk : k.val < 16
  · simp only [feature, dif_pos hk, rules, List.map_map]
    rw [coeff_product]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [widen, a.1.isLt, a.2.isLt]
  · have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by
      fin_cases k <;> first | decide | contradiction
    rcases h with rfl | rfl | rfl | rfl | rfl <;> cases flip <;>
      simp [feature, rules, extraRules, coeff_product, rawPairs,
        Fin.reduceFinMk] <;> ring

abbrev Profile := Fin 21 → ℕ
def Short (n : ℕ) (p : Polynomial R) := p ≠ 0 → p.natDegree < n
def HasProfile (u v : R) (g : Profile) (p : PolyBCD R) := ∀ j, Short (g j) (feature u v p j)

theorem Short.mono {a b : ℕ} {p : Polynomial R} (h : Short a p) (h' : a ≤ b) : Short b p :=
  fun hp => (h hp).trans_le h'

theorem short_zero (n : ℕ) : Short n (0 : Polynomial R) := fun h => (h rfl).elim

theorem Short.add {n : ℕ} {p q : Polynomial R} (hp : Short n p) (hq : Short n q) :
    Short n (p+q) := by
  by_cases h : p = 0
  · simpa [h] using hq
  by_cases h' : q = 0
  · simpa [h'] using hp
  exact fun _ => (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hp h) (hq h'))

theorem Short.neg {n : ℕ} {p : Polynomial R} (hp : Short n p) : Short n (-p) := by
  simpa [Short] using hp

theorem Short.scalar {n : ℕ} {p : Polynomial R} (hp : Short n p) (a : R) :
    Short n (Polynomial.C a * p) := by
  intro hn
  exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hp (right_ne_zero_of_mul hn))

def capMul (t a b : ℕ) := if a=0 ∨ b=0 then 0 else t+a+b-1

theorem short_product {a b : ℕ} {p q : Polynomial R} (hp : Short a p) (hq : Short b q) (t : ℕ) :
    Short (capMul t a b) (Polynomial.X^t * p * q) := by
  intro hn
  have hp' := hp (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hq' := hq (right_ne_zero_of_mul hn)
  have he := Polynomial.natDegree_mul_le (p := Polynomial.X^t*p) (q := q)
  have hf := Polynomial.natDegree_mul_le (p := Polynomial.X^t) (q := p)
  have hx := Polynomial.natDegree_X_pow_le (R := R) t
  unfold capMul
  split <;> omega

theorem feature_add (u v : R) (p q : PolyBCD R) (k) :
    feature u v (p+q) k = feature u v p k + feature u v q k := by
  fin_cases k <;> simp [feature, MvPolynomial.coeff_add] <;> ring

theorem feature_scale (u v t : R) (p : PolyBCD R) (k) :
    feature u v (scalar t * p) k = Polynomial.C t * feature u v p k := by
  fin_cases k <;> simp [feature, scalar, MvPolynomial.coeff_C_mul] <;> ring

theorem feature_zero (u v : R) (k) : feature u v 0 k = 0 := by
  simpa using feature_scale u v 0 (0 : PolyBCD R) k

theorem HasProfile.mono {u v : R} {A B : Profile} {p : PolyBCD R} (h : HasProfile u v A p)
    (hle : ∀ i, A i ≤ B i) : HasProfile u v B p := fun i => (h i).mono (hle i)

theorem HasProfile.add {u v : R} {A : Profile} {p q : PolyBCD R}
    (h : HasProfile u v A p) (g : HasProfile u v A q) : HasProfile u v A (p+q) := by
  intro k
  rw [feature_add]
  exact (h k).add (g k)

theorem profile_zero (u v : R) (A : Profile) : HasProfile u v A 0 := by
  intro k
  rw [feature_zero]
  exact short_zero _

theorem HasProfile.scale {u v : R} {A : Profile} {p : PolyBCD R}
    (h : HasProfile u v A p) (r : R) : HasProfile u v A (scalar r * p) := by
  intro k
  rw [feature_scale]
  exact (h k).scalar _

theorem HasProfile.neg {u v : R} {A : Profile} {p : PolyBCD R}
    (h : HasProfile u v A p) : HasProfile u v A (-p) := by
  have he : scalar (-1 : R) * p = -p := by rw [map_neg, map_one]; ring
  rw [← he]
  exact h.scale _

theorem HasProfile.sub {u v : R} {A : Profile} {p q : PolyBCD R}
    (h : HasProfile u v A p) (g : HasProfile u v A q) : HasProfile u v A (p-q) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem profile_sum {ι : Type*} (s : Finset ι) (f : ι → PolyBCD R) (u v : R) (A : Profile)
    (h : ∀ i ∈ s, HasProfile u v A (f i)) : HasProfile u v A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using profile_zero u v A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def ProdOK (A B D : Profile) : Prop :=
  ∀ k, ∃ flip : Bool, ∀ t ∈ rules flip k, capMul t.1 (A t.2.1) (B t.2.2) ≤ D k

theorem HasProfile.mul {u v : R} {A B D : Profile} {p q : PolyBCD R}
    (hf : HasProfile u v A p) (hg : HasProfile u v B q) (hc : ProdOK A B D) :
    HasProfile u v D (p*q) := by
  intro k
  obtain ⟨flip,hh⟩ := hc k
  rw [feature_product u v p q k flip]
  let terms := fun t : ℕ × Fin 21 × Fin 21 =>
    (Polynomial.X^(t.1) * feature u v p t.2.1 * feature u v q t.2.2)
  have aux (l : List (ℕ × Fin 21 × Fin 21)) (hl : ∀ t ∈ l, Short (D k) (terms t)) :
      Short (D k) (l.map terms).sum := by
    induction l with
    | nil => exact short_zero _
    | cons t l ih => exact (hl t (by simp)).add (ih (fun j hj => hl j (by simp [hj])))
  exact aux _ (fun t ht => (short_product (hf _) (hg _) t.1).mono (hh t ht))

/-- Each hexadecimal digit stores a coefficient length. Zero means the polynomial
vanishes. A positive digit n allows degrees strictly below n. The least significant
digit is slot zero. All bounds below are verified against the recurrence. -/
def unpack (n : ℕ) (j : Fin 21) : ℕ := (n >>> (4*j.val)) % 16

def coordProfile (i : ℕ) : Profile := unpack ((#[
  0x0,0x1,0x2,0x10000000010000000,0x1000,
  0x10000000010001003,0x20000000020000000,0x1120000000000000010,0x1120001001030002024,0x1120001001030002024,
  0x20000000020002004,0x1120001001030002024,0x2200000001000000000,0x2230001001030002024,0x2230000000000000020,
  0x2230001001030000000,0x2230002002140103035,0x2230002002140103035,0x2230002002040003035,0x2230002002140103035,
  0x2200000001000103000,0x100000000,0x2230002002040003035,0x2230002002140103035,0x3341103002240000000,
  0x3341103002240103035,0x3340002002040003035,0x3341103002240103035,0x100300000000000010000,0x103341103002240113035,
  0x3340002002040000000,0x103341103003250214046,0x103341103003250214046,0x3341103002240000000,0x3340003003250204046,
  0x103340000000100010030,0x104300100103000224000,0x104341103103250224046,0x3340003003250204046,0x3341103002240000000,
  0x104341103103250224046,0x104341103103250224046,0x200000000,0x104341103103250224046,0x104300100103000224000,
  0x104341103103250224046,0x3340003003250204046,0x104341103103250224046,0x204452214103350000000,0x204452214103350224046,
  0x4452204003350204046,0x204452214103350000000,0x204400100103000224000,0x204452214103350224046,0x4452204003350204046,
  0x104341103103250224046,0x214450010010300020240,0x204452214103350000000,0x204452204003350224046,0x214452214113350224246,
  0x204400100103000000000,0x214452214113350224246,0x204452204004360325057,0x214450010010300020240,0x214452214114360325257,
  0x204451103103250224046,0x4452204003350000000,0x225452214214361335257,0x225400200214001335000,0x204452214103350000000,
  0x204450000000200020040] : Array ℕ)[i]?.getD 0)

def convProfile (i : ℕ) : Profile := unpack ((#[
  0x0,0x0,0x1,0x2,0x10000000010000002,
  0x10000000010001002,0x10000000010001003,0x20000000020001003,0x1120000000020001013,0x1120001001030002024,
  0x1120001001030002024,0x1120001001030002024,0x1120001001030002024,0x2220001001030002024,0x2230001001030002024,
  0x2230001001030002024,0x2230001001030002024,0x2230002002140103035,0x2230002002140103035,0x2230002002140103035,
  0x2230002002140103035,0x2230002002140103035,0x2230002002140103035,0x2230002002140103035,0x2230002002140103035,
  0x3341103002240103035,0x3341103002240103035,0x3341103002240103035,0x3341103002240103035,0x103341103002240113035,
  0x103341103002240113035,0x103341103002240113035,0x103341103003250214046,0x103341103003250214046,0x103341103003250214046,
  0x103341103003250214046,0x103341103003250214046,0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,
  0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,
  0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x204452214103350224046,
  0x204452214103350224046,0x204452214103350224046,0x204452214103350224046,0x204452214103350224046,0x204452214103350224046,
  0x204452214103350224046,0x204452214103350224046,0x214452214113350224246,0x214452214113350224246,0x214452214113350224246,
  0x214452214113350224246,0x214452214113350224246,0x214452214113350224246,0x214452214114360325257,0x214452214114360325257,
  0x214452214114360325257,0x214452214114360325257,0x214452214114360325257,0x225452214214361335257,0x225452214214361335257,
  0x225452214214361335257] : Array ℕ)[i]?.getD 0)

def rowProfile (i : ℕ) : Profile := unpack ((#[
  0x2230002002140103035,0x225400200214001335000,0x204452214103350000000,0x103341103003250214046,0x104341103103250224046,
  0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x104341103103250224046,0x204452214103350224046,
  0x204452214103350224046,0x204452214103350224046,0x214452214103350224146,0x214452214113350224246,0x214452214113350224246,
  0x214452214114360325257,0x214452214114360325257,0x225452214214361335257,0x225452214214361335257] : Array ℕ)[i]?.getD 0)

def EqOK (n : ℕ) (D : Profile) :=
  let m := (splitPair n).1
  let s := (splitPair n).2
  (∀ j, convProfile n j ≤ D j) ∧ ProdOK (coordProfile m) (convProfile s) D ∧
  ProdOK (coordProfile s) (convProfile m) D ∧ ProdOK (convProfile m) (convProfile s) D

set_option maxRecDepth 8192 in
private theorem convProfile_le (i n : ℕ) (hi : 0 < i) (hin : i < n) (hn : n ≤ 70) :
    ∀ j, coordProfile i j ≤ convProfile n j := by
  have up : ∀ n : Fin 70, ∀ j, convProfile n j ≤ convProfile (n.val+1) j := by decide
  have now : ∀ i : Fin 70, 0 < i.val → ∀ j, coordProfile i j ≤ convProfile (i.val+1) j := by decide
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst n
      exact now ⟨i, by omega⟩ hi
    · exact fun j => (ih (by omega) (by omega) j).trans (up ⟨n, by omega⟩ j)

def InProfile (u v : R) (b : ℕ → PolyBCD R) (n : ℕ) :=
  ∀ i, i ≤ n ∨ i = 7 → HasProfile u v (coordProfile i) (b i)

theorem profile_equation (u v lam : R) (y : ℕ → R) (b : ℕ → PolyBCD R) (n hi : ℕ) (D : Profile)
    (hw : InProfile u v b hi) (hok : EqOK n D) (hn : n ≤ hi) (hl : hi ≤ 70)
    (hm : (splitPair n).1 ≤ hi) (hs : (splitPair n).2 ≤ hi) :
    HasProfile u v D (equation (scalar lam) (scalar ∘ y) b n) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hok
  have hc (t) (ht : t ≤ hi) : HasProfile u v (convProfile t) (convolution (scalar ∘ y) b t) := by
    apply profile_sum
    intro i hi'
    obtain ⟨hp,hq⟩ := Finset.mem_Ico.mp hi'
    exact ((hw i (Or.inl (by omega))).mono (convProfile_le i t hp hq (by omega))).scale _
  have last := ((hc _ hm).mul (hc _ hs) h₃).scale lam
  simpa only [equation, mul_assoc] using
    ((((hc n hn).mono h₀).sub ((hw _ (Or.inl hm)).mul (hc _ hs) h₁)).sub
        ((hw _ (Or.inl hs)).mul (hc _ hm) h₂)).sub last

def Block.ProfileCheck (q : Block) :=
  (∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 → 1 < (splitPair i).2 →
    ProdOK (coordProfile (splitPair i).1) (coordProfile (splitPair i).2) (coordProfile i)) ∧
  (∀ j k, EqOK (q.rows j) (coordProfile (q.holes k)))

private theorem profile_base (q : Block) (shape : q.Shape)
    (chk : ∀ i : Fin (q.hi+1), q.lo < i.val → i.val ≠ 7 → 1 < (splitPair i).2 →
      ProdOK (coordProfile (splitPair i).1) (coordProfile (splitPair i).2) (coordProfile i))
    (u v : R) (old : ℕ → PolyBCD R) (hw : InProfile u v old q.lo) :
    InProfile u v (q.base old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  intro i hi
  by_cases h : i ≤ q.lo ∨ i = 7
  · simpa only [Block.base, if_pos h] using hw i h
  · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
    simp only [Block.base, if_neg h]
    split
    · rename_i hs
      have h₀ : q.lo < i := by omega
      have h₇ : i ≠ 7 := fun h₇ => h (Or.inr h₇)
      rcases hc ⟨i, by omega⟩ h₀ h₇ with hj | hm
      · obtain ⟨j,hj⟩ := hj
        change q.holes j = i at hj
        rw [← hj, (hh j).2.2] at hs
        omega
      · exact (hw _ (Or.inl hm.2.1)).mul (hw _ (Or.inl hm.2.2)) (chk ⟨i,by omega⟩ h₀ h₇ hs)
    · exact profile_zero u v _ 

theorem profile_step (q : Block) (shape : q.Shape) (chk : q.ProfileCheck)
    (u v lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → PolyBCD R) (hw : InProfile u v old q.lo) :
    InProfile u v (q.step (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old) q.hi := by
  have hb := profile_base q shape chk.1 u v old hw
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  have hsolve (k : Fin q.size) : HasProfile u v (coordProfile (q.holes k))
      (q.solve (scalar lam) (scalar ∘ y) (scalar i₁) (scalar i₂) (scalar i₃) old k) := by
    have ha := (scalar (R := R)).map_adjugate (q.mat y)
    rw [map_mat] at ha
    have hentry (i j) : scalar ((q.mat y).adjugate i j) = (q.mat (scalar ∘ y)).adjugate i j :=
      congrFun (congrFun ha i) j
    have hi : scalar (q.inverse i₁ i₂ i₃) = q.inverse (scalar i₁) (scalar i₂) (scalar i₃) := by
      simp only [Block.inverse, apply_ite (scalar (R := R)), map_one]
    unfold Block.solve
    rw [← hi]
    apply HasProfile.scale
    change HasProfile _ _ _ (∑ j, _)
    apply profile_sum
    intro j _
    dsimp only
    rw [← hentry k j]
    obtain ⟨hn,hs,hm,hj⟩ := hr j
    obtain ⟨hp,hq,hn',_⟩ := splitPair_spec _ (hn.trans hl) hs
    have h₁ := (Nat.le_mul_of_pos_right (splitPair (q.rows j)).1 hq).trans (hn'.le.trans hn)
    have h₂ := (Nat.le_mul_of_pos_left (splitPair (q.rows j)).2 hp).trans (hn'.le.trans hn)
    exact (profile_equation u v lam y (q.base old) _ _ _ hb (chk.2 j k) hn hl h₁ h₂).neg.scale _
  intro i hi
  apply (hb i hi).add
  apply profile_sum
  intro j _
  split
  · rename_i h
    rw [← h]
    exact hsolve j
  · exact profile_zero u v _

noncomputable def afterSeven (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  (skipBlock 7).step lam y i₁ i₂ i₃ ((unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d))

noncomputable def afterFifteen (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) : ℕ → PolyBCD R :=
  let f := scalar (R := R)
  block1.step (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (afterSeven (f lam) (f ∘ y)
    (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0)
    (MvPolynomial.X 1) (MvPolynomial.X 2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem profile_from_fifteen (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (seed : InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15) :
    InProfile (y 2) (y 3) (polyResult lam y i₁ i₂ i₃).bVal 70 := by
  have next (q : Block) (s : q.Shape) (c : q.ProfileCheck) {old : ℕ → PolyBCD R}
      (h : InProfile (y 2) (y 3) old q.lo) :=
    profile_step q s c (y 2) (y 3) lam y i₁ i₂ i₃ old h
  have t4 := next (block2) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) seed
  have t5 := next (unitBlock 23) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t4
  have t6 := next (unitBlock 25) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t5
  have t7 := next (unitBlock 27) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t6
  have t8 := next (unitBlock 29) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t7
  have t9 := next (block3) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t8
  have t10 := next (skipBlock 35) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t9
  have t11 := next (skipBlock 36) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t10
  have t12 := next (unitBlock 37) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t11
  have t13 := next (skipBlock 39) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t12
  have t14 := next (skipBlock 40) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t13
  have t15 := next (unitBlock 41) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t14
  have t16 := next (unitBlock 43) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t15
  have t17 := next (skipBlock 45) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t16
  have t18 := next (skipBlock 46) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t17
  have t19 := next (unitBlock 47) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t18
  have t20 := next (unitBlock 49) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t19
  have t21 := next (skipBlock 51) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t20
  have t22 := next (skipBlock 52) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t21
  have t23 := next (unitBlock 53) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t22
  have t24 := next (skipBlock 55) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t23
  have t25 := next (skipBlock 56) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t24
  have t26 := next (skipBlock 57) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t25
  have t27 := next (skipBlock 58) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t26
  have t28 := next (unitBlock 59) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t27
  have t29 := next (unitBlock 61) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t28
  have t30 := next (skipBlock 63) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t29
  have t31 := next (unitBlock 64) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t30
  have t32 := next (skipBlock 66) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t31
  have t33 := next (unitBlock 67) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t32
  have t34 := next (skipBlock 69) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t33
  have t35 := next (skipBlock 70) (by unfold Block.Shape; decide) (by unfold Block.ProfileCheck EqOK ProdOK; decide) t34
  simp only [polyResult, runElim_eq]
  exact t35

def seedFive (lam : R) (y : ℕ → R) (a b c : R) : R :=
  a*(y 2+a)+b+lam*(y 2+a)-(y 5+y 4*a+y 3*b+y 2*c)

def earlySlots (a b c d e : R) : ℕ → R
  | 1 => 1
  | 2 => a
  | 3 => b
  | 4 => c
  | 5 => e
  | 6 => a*b
  | 7 => d
  | 10 => a*e
  | 12 => c*b
  | 14 => a*d
  | 15 => b*e
  | _ => 0

private theorem unit_step (n : ℕ) (lam : R) (y old : ℕ → R) (i₁ i₂ i₃ : R) (i : ℕ) :
    (unitBlock n).step lam y i₁ i₂ i₃ old i =
    (unitBlock n).base old i +
    (if n = i then -equation lam y ((unitBlock n).base old) (n+1) else 0) := by
  let q := unitBlock n
  let rhs : Fin 1 → R := fun j => -equation lam y (q.base old) (q.rows j)
  have he : (q.mat y).adjugate *ᵥ rhs = rhs :=
    (congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M *ᵥ rhs) (Matrix.adjugate_fin_one (q.mat y))).trans
      (Matrix.one_mulVec rhs)
  change q.base old i + ∑ j : Fin 1, (if n = i then 1 * ((q.mat y).adjugate *ᵥ rhs) j else 0) = _
  rw [Fin.sum_univ_one, he, one_mul]
  rfl

private theorem skip_step (n : ℕ) (lam : R) (y old : ℕ → R) (i₁ i₂ i₃ : R) (i : ℕ) :
    (skipBlock n).step lam y i₁ i₂ i₃ old i = (skipBlock n).base old i := by
  change _ + (∑ j : Fin 0, _) = _
  rw [Fin.sum_univ_zero, add_zero]

private theorem five_eq (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) :
    -equation lam y ((unitBlock 5).base (initial a b c d)) 6 = seedFive lam y a b c := by
  have e₂ : Finset.Ico 1 2 = {1} := by decide
  have e₃ : Finset.Ico 1 3 = {1,2} := by decide
  have e₆ : Finset.Ico 1 6 = {1,2,3,4,5} := by decide
  simp [equation, splitPair, convolution, e₂, e₃, e₆, Block.base, unitBlock, initial, hy, seedFive]
  ring

private theorem early_base (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ a b c d : R)
    (n : ℕ) (hn : n ≤ 15) :
    block1.base (afterSeven lam y i₁ i₂ i₃ a b c d) n =
    earlySlots a b c d (seedFive lam y a b c) n := by
  have hunit (i : ℕ) := unit_step 5 lam y (initial a b c d) i₁ i₂ i₃ i
  simp only [show 5+1 = 6 by decide, five_eq lam y hy] at hunit
  have hs (i : ℕ) : afterSeven lam y i₁ i₂ i₃ a b c d i =
      (if i ≤ 6 ∨ i = 7 then (unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d) i
       else (skipBlock 7).base ((unitBlock 5).step lam y i₁ i₂ i₃ (initial a b c d)) i) := by
    rw [afterSeven, skip_step]
    split <;> rename_i hh
    · exact if_pos hh
    · rfl
  change (if n ≤ 7 ∨ n = 7 then afterSeven lam y i₁ i₂ i₃ a b c d n else
    if 1 < (splitPair n).2 then afterSeven lam y i₁ i₂ i₃ a b c d (splitPair n).1 * afterSeven lam y i₁ i₂ i₃ a b c d (splitPair n).2 else 0) = _
  interval_cases n <;> simp only [splitPair] <;> simp only [hs, hunit] <;> norm_num [Block.base, unitBlock,
    splitPair, initial, earlySlots]


/-- Scalar generators for the first four residuals. Generator 10 retains
the coupled terms that cancel in the first two sheared columns. -/
def template (u v a b c d : R) : Fin 13 → R := ![
  1,a,a^2,a^3,b,a*b,c,a*c,d,b^2,-u*a^2*b-a*d+(u^2-v+1)*b*c,a^2*b,b*c]

def templateCoeffs (lam : R) (y : ℕ → R) : Fin 4 → List (R × Fin 13) := ![
  [((y 3) - (y 5) + 1,2),
   ((y 2) - (y 4),5),
   (1,7),
   (-(y 2)*(y 5) + (y 2) + (y 3)*lam - lam*(y 5) + lam + (y 4)*(y 5) - (y 8),1),
   ((y 2)*lam + (y 3)*(y 5) - (y 3) - (y 5) - (y 7) + 1,4),
   ((y 2)*(y 5) - (y 2) + lam - (y 6),6),
   (-(y 3),8),
   (-(y 2)*lam*(y 5) + (y 2)*lam + lam*(y 4) + (y 5)^2 - (y 5) - (y 9),0)],
  [(-(y 2),3),
   (-(y 2)^2 + (y 2)*(y 4) - (y 7),2),
   ((y 2)*(y 3) + lam - (y 6),5),
   ((y 2)^2 + 1,7),
   ((y 2)*(y 5) - (y 2)*(y 7) + (y 3)*lam - lam*(y 7) + (y 4)*(y 7) - (y 10),1),
   (1,9),
   ((y 2)*lam + (y 3)*(y 7) + (y 3) - (y 7) - (y 9),4),
   ((y 2)*(y 7) + (y 2) - (y 8),6),
   (-(y 5),8),
   ((y 2)*(y 3)*lam - (y 2)*lam*(y 7) + (y 5)*(y 7) - (y 11),0)],
  [((y 2) - (y 4),3),
   (1,11),
   ((y 2)^2 + 2*(y 2)*lam - 2*(y 2)*(y 4) - lam*(y 4) + (y 4)^2 + (y 5) - (y 9),2),
   (-(y 2)*(y 3) + (y 2) + (y 3)*(y 4) + lam - (y 8),5),
   (-(y 2)^2 + (y 2)*(y 4) + (y 3),7),
   (2*(y 2)^2*lam + (y 2)*lam^2 - 2*(y 2)*lam*(y 4) - (y 2)*(y 5) - (y 2)*(y 9) + lam*(y 5) - lam*(y 9) + (y 4)*(y 5) + (y 4)*(y 9) + (y 6) - (y 12),1),
   (-(y 2),12),
   (-(y 2)*(y 3)*lam + (y 2)*lam + (y 3)*(y 9) + lam*(y 4) - (y 9) - (y 11),4),
   (-(y 2)^2*lam + (y 2)*(y 9) + (y 3)*lam - (y 10),6),
   (-(y 7) + 1,8),
   ((y 2)^2*lam^2 - (y 2)*lam*(y 5) - (y 2)*lam*(y 9) + lam*(y 6) + (y 5)*(y 9) - (y 13),0)],
  [(1,10),
   (-(y 2)^2 + (y 2)*(y 4) - (y 5) + 1,3),
   (-(y 2)^3 - 2*(y 2)^2*lam + 2*(y 2)^2*(y 4) + (y 2)*lam*(y 4) - (y 2)*(y 4)^2 - 2*(y 2)*(y 5) + (y 2)*(y 9) + 2*(y 2) + (y 3)*lam - lam*(y 5) + lam + (y 4)*(y 5) - (y 4) - (y 10),2),
   ((y 2)^2*(y 3) - (y 2)^2 - (y 2)*(y 3)*(y 4) + (y 2)*(y 8) + (y 3)*(y 5) - (y 5) - (y 9) + 1,5),
   ((y 2)^3 - (y 2)^2*(y 4) - (y 2)*(y 3) + (y 2)*(y 5) - (y 2) + lam,7),
   (-2*(y 2)^3*lam - (y 2)^2*lam^2 + 2*(y 2)^2*lam*(y 4) + (y 2)^2*(y 5) + (y 2)^2*(y 9) + (y 2)^2 + (y 2)*(y 3)*lam - 2*(y 2)*lam*(y 5) + (y 2)*lam*(y 9) + 2*(y 2)*lam - (y 2)*(y 4)*(y 5) - (y 2)*(y 4)*(y 9) - (y 2)*(y 4) - (y 2)*(y 6) - (y 2)*(y 10) + (y 2)*(y 12) + lam*(y 4) - lam*(y 10) + (y 4)*(y 10) + (y 5)^2 - (y 5) - (y 13),1),
   ((y 2),9),
   ((y 2)^2*(y 3)*lam - (y 2)*(y 3)*(y 9) - (y 2)*(y 3) - (y 2)*lam*(y 4) + (y 2)*(y 9) + (y 2)*(y 11) + (y 2) + (y 3)*(y 10) + (y 4) - (y 10) - (y 12),4),
   ((y 2)^3*lam - (y 2)^2*(y 9) - (y 2)^2 - (y 2)*(y 3)*lam + (y 2)*lam + 2*(y 2)*(y 10) - (y 11),6),
   ((y 2)*(y 7) - (y 2) - (y 8),8),
   (-(y 2)^3*lam^2 + (y 2)^2*lam*(y 5) + (y 2)^2*lam*(y 9) + (y 2)^2*lam + (y 2)*lam*(y 4) - (y 2)*lam*(y 6) - (y 2)*lam*(y 10) - (y 2)*(y 5)*(y 9) - (y 2)*(y 5) + (y 2)*(y 13) + (y 5)*(y 10) - (y 14),0)]]

def mixedRhs (rhs : Fin 4 → R) (u : R) (k : Fin 4) :=
  if k = 3 then rhs 3 - u*rhs 2 else rhs k

set_option maxHeartbeats 1500000 in
private theorem early_expansion (lam : R) (y : ℕ → R) (hy : y 1 = 1) (a b c d : R) (k : Fin 4) :
    mixedRhs (fun j => -equation lam y (earlySlots a b c d (seedFive lam y a b c)) (block1.rows j))
      (y 2) k =
    ((templateCoeffs lam y k).map (fun t => t.1 * template (y 2) (y 3) a b c d t.2)).sum := by
  have e2 : Finset.Ico 1 2 = {1} := by decide
  have e3 : Finset.Ico 1 3 = {1,2} := by decide
  have e4 : Finset.Ico 1 4 = {1,2,3} := by decide
  have e5 : Finset.Ico 1 5 = {1,2,3,4} := by decide
  have e7 : Finset.Ico 1 7 = {1,2,3,4,5,6} := by decide
  have e10 : Finset.Ico 1 10 = {1,2,3,4,5,6,7,8,9} := by decide
  have e12 : Finset.Ico 1 12 = {1,2,3,4,5,6,7,8,9,10,11} := by decide
  have e14 : Finset.Ico 1 14 = {1,2,3,4,5,6,7,8,9,10,11,12,13} := by decide
  have e15 : Finset.Ico 1 15 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14} := by decide
  fin_cases k <;> simp +decide [mixedRhs, equation, splitPair, convolution, block1, templateCoeffs,
    earlySlots, seedFive, template, hy, e2,e3,e4,e5,e7,e10,e12,e14,e15] <;> ring

noncomputable def cell (j : Fin 16) (t : Polynomial R) : PolyBCD R :=
  MvPolynomial.monomial (columnIndex j) t

theorem cell_repr (j : Fin 16) (t : Polynomial R) :
    cell j t = MvPolynomial.C t * MvPolynomial.X 0 ^ (columnPowers j).1 *
      MvPolynomial.X 1 ^ (columnPowers j).2.1 * MvPolynomial.X 2 ^ (columnPowers j).2.2 := by
  simp only [cell, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul, mul_one]
  apply congrArg (fun m => MvPolynomial.monomial m t)
  ext i
  fin_cases i <;> simp +decide [columnIndex]

theorem cell_coeff (i j : Fin 16) (t : Polynomial R) :
    (cell i t).coeff (columnIndex j) = if i=j then t else 0 := by
  simp [cell, MvPolynomial.coeff_monomial, columnIndex_injective.eq_iff]

noncomputable def seedCells (u v : R) : Fin 13 → PolyBCD R :=
  let x := Polynomial.X
  ![cell 0 1,cell 0 x,cell 0 (x^2),cell 0 (x^3),cell 7 1,cell 7 x,cell 3 1,cell 3 x,
    cell 1 1,cell 12 1, cell 7 (-Polynomial.C u*x^2) + cell 1 (-x) +
    cell 9 (Polynomial.C (u^2-v+1)),cell 7 (x^2),cell 9 1]

theorem seedCells_eq (u v : R) (j : Fin 13) :
    seedCells u v j = template (scalar u) (scalar v) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) j := by
  fin_cases j <;> simp [template, seedCells, cell_repr, columnPowers, scalar]
  all_goals ring

def templateProfile (i : Fin 13) : Profile := unpack ((![0x1,
  0x2,
  0x3,
  0x4,
  0x10000000010000000,
  0x20000000020000000,
  0x1000,
  0x2000,
  0x1120000000000000010,
  0x1000000000000,
  0x1030000020,
  0x30000000030000000,
  0x2200000001000000000] : Fin 13 → ℕ) i)

private theorem short_succ {p : Polynomial R} {n : ℕ} (h : p.natDegree ≤ n) : Short (n+1) p :=
  fun _ => by omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedCells_profile [Nontrivial R] (u v : R) (i : Fin 13) :
    HasProfile u v (templateProfile i) (seedCells u v i) := by
  intro k
  fin_cases i <;> fin_cases k <;>
    simp +decide [feature, seedCells, cell_coeff, MvPolynomial.coeff_add, templateProfile, unpack,
      Nat.shiftRight_eq_div_pow] <;>
    first | exact short_zero _ | (apply short_succ; compute_degree!) |
      (convert (short_zero _ (R := R)) using 1; ring)

private theorem templateCoeffs_map (φ : R →+* S) (lam : R) (y : ℕ → R) (k : Fin 4) :
    templateCoeffs (φ lam) (φ ∘ y) k =
      (templateCoeffs lam y k).map (fun p => (φ p.1,p.2)) := by
  fin_cases k <;> simp [templateCoeffs, map_ofNat]

private theorem template_tags (lam : R) (y : ℕ → R) (k : Fin 4) (t : R × Fin 13)
    (ht : t ∈ templateCoeffs lam y k) : k = 2 ∨ t.2.val ≤ 10 := by
  let tags : Fin 4 → List (Fin 13) := ![[2,5,7,1,4,6,8,0],[3,2,5,7,1,9,4,6,8,0],[3,11,2,5,7,1,12,4,6,8,0],[10,3,2,5,7,1,9,4,6,8,0]]
  have eq : (templateCoeffs lam y k).map Prod.snd = tags k := by fin_cases k <;> rfl
  have hm := List.mem_map_of_mem (f := Prod.snd) ht
  rw [eq] at hm
  exact (by decide : ∀ i j, j ∈ tags i → i=2 ∨ j.val ≤ 10) k t.2 hm

private theorem early_rhs_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ : R) (k : Fin 4) :
    let f := scalar (R := R)
    let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    let rhs := fun j : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows j)
    HasProfile (y 2) (y 3) (coordProfile (if k=2 then 13 else 8)) (mixedRhs rhs (f (y 2)) k) := by
  let f := scalar (R := R)
  let a : PolyBCD R := MvPolynomial.C Polynomial.X
  let b : PolyBCD R := MvPolynomial.X 0
  let c : PolyBCD R := MvPolynomial.X 1
  let d : PolyBCD R := MvPolynomial.X 2
  let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) a b c d
  let rhs := fun j : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows j)
  change HasProfile _ _ _ (mixedRhs rhs _ k)
  have hy' : (f ∘ y) 1 = 1 := by simp [hy]
  let base := earlySlots a b c d (seedFive (f lam) (f ∘ y) a b c)
  have heb (i) (hi : i ≤ 15) : block1.base old i = base i :=
    early_base _ _ hy' _ _ _ _ _ _ _ i hi
  have hc' (i) (hi : i ≤ 15) : convolution (f ∘ y) (block1.base old) i = convolution (f ∘ y) base i :=
    conv_congr _ (fun j hj => heb j (by omega))
  have hrhs : rhs = fun j => -equation (f lam) (f ∘ y) base (block1.rows j) := by
    funext j
    have ch : ∀ j, block1.rows j ≤ 15 ∧ (splitPair (block1.rows j)).1 ≤ 15 ∧
        (splitPair (block1.rows j)).2 ≤ 15 := by decide
    obtain ⟨hl,hm,hs⟩ := ch j
    simp only [rhs, equation, hc' _ hl, hc' _ hm, hc' _ hs, heb _ hm, heb _ hs]
  rw [hrhs]
  change HasProfile _ _ _ (mixedRhs _ ((f ∘ y) 2) _)
  dsimp only [base]
  erw [early_expansion (f lam) (f ∘ y) hy' a b c d k]
  rw [templateCoeffs_map, List.map_map]
  let D := coordProfile (if k=2 then 13 else 8)
  have htag : ∀ (i : Fin 4) (t : Fin 13), (i=2 ∨ t.val ≤ 10) →
      ∀ j, templateProfile t j ≤ coordProfile (if i=2 then 13 else 8) j := by decide
  have hs (l : List (R × Fin 13)) (hl : ∀ t ∈ l, k=2 ∨ t.2.val ≤ 10) :
      HasProfile (y 2) (y 3) D ((l.map (fun t => f t.1 * seedCells (y 2) (y 3) t.2)).sum) := by
    induction l with
    | nil => exact profile_zero _ _ _
    | cons t l ih =>
      exact (((seedCells_profile _ _ _).mono (htag k t.2 (hl t (by simp)))).scale t.1).add
        (ih (fun t ht => hl t (by simp [ht])))
  simpa only [seedCells_eq, Function.comp_def, f, a, b, c, d, D] using hs _ (template_tags lam y k)

private theorem block1_column (y : ℕ → R) (hy : y 1 = 1) (j : Fin 4) :
    (block1.mat y).adjugate j (2 : Fin 4) + y 2 * (block1.mat y).adjugate j (3 : Fin 4) =
      if j=3 then (block1.mat y).det else 0 := by
  let A : Matrix (Fin 4) (Fin 4) R := block1.mat y
  have hm := congrFun (congrFun (Matrix.adjugate_mul A) j) (3 : Fin 4)
  have h0 : A 0 3 = 0 := by simp [A, Block.mat, block1, kernelCoeff]
  have h1 : A 1 3 = 0 := by simp [A, Block.mat, block1, kernelCoeff]
  have h2 : A 2 3 = 1 := by simpa [A, Block.mat, block1, kernelCoeff] using hy
  have h3 : A 3 3 = y 2 := by simp [A, Block.mat, block1, kernelCoeff]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, h0,h1,h2,h3,mul_zero,zero_add,mul_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite] at hm
  change A.adjugate j 2 + y 2 * A.adjugate j 3 = if j=3 then A.det else 0
  simpa [mul_comm] using hm

private theorem mix_dot (f : R →+* S) (c : Fin 4 → R) (v : Fin 4 → S) (u : R) :
    (∑ j, f (c j)*v j) =
    f (c 0)*mixedRhs v (f u) 0 + f (c 1)*mixedRhs v (f u) 1 +
    f (c 3)*mixedRhs v (f u) 3 + f (c 2+u*c 3)*mixedRhs v (f u) 2 := by
  simp +decide [Fin.sum_univ_four, mixedRhs]
  ring

private theorem profile_initial [Nontrivial R] (u v : R) :
    InProfile u v (initial (MvPolynomial.C Polynomial.X : PolyBCD R)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) 4 := by
  have ht (i) := seedCells_profile u v i
  simp only [seedCells_eq] at ht
  intro i hi
  rcases hi with hi | rfl
  · interval_cases i
    · exact profile_zero u v _
    · exact (ht 0).mono (by decide)
    · exact (ht 1).mono (by decide)
    · exact (ht 4).mono (by decide)
    · exact (ht 6).mono (by decide)
  · exact (ht 8).mono (by decide)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem afterFifteen_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1) (i₁ i₂ i₃ : R) :
    InProfile (y 2) (y 3) (afterFifteen lam y i₁ i₂ i₃) 15 := by
  let f := scalar (R := R)
  let u := y 2
  let v := y 3
  let old := afterSeven (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) (MvPolynomial.C Polynomial.X)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have st (q : Block) (s : q.Shape) (chk : q.ProfileCheck) {bs : ℕ → PolyBCD R}
      (h : InProfile u v bs q.lo) := profile_step q s chk u v lam y i₁ i₂ i₃ bs h
  have h5 := st (unitBlock 5) (by unfold Block.Shape; decide)
    (by unfold Block.ProfileCheck EqOK ProdOK; decide) (profile_initial u v)
  have h7 : InProfile u v old 7 := st (skipBlock 7) (by unfold Block.Shape; decide)
    (by unfold Block.ProfileCheck EqOK ProdOK; decide) h5
  have hb := profile_base block1 (by unfold Block.Shape; decide) (by unfold ProdOK; decide) u v old h7
  let rhs := fun k : Fin 4 => -equation (f lam) (f ∘ y) (block1.base old) (block1.rows k)
  have hr (k : Fin 4) : HasProfile u v (coordProfile (if k=2 then 13 else 8)) (mixedRhs rhs (f u) k) :=
    early_rhs_profile lam y hy i₁ i₂ i₃ k
  let A : Matrix (Fin 4) (Fin 4) R := block1.mat y
  have ha := f.map_adjugate (block1.mat y)
  rw [map_mat] at ha
  have hentry (i j : Fin 4) : f (A.adjugate i j) = (block1.mat (f ∘ y)).adjugate i j :=
    congrFun (congrFun ha i) j
  have hsol (j : Fin 4) : HasProfile u v (coordProfile (block1.holes j))
      (block1.solve (f lam) (f ∘ y) (f i₁) (f i₂) (f i₃) old j) := by
    change HasProfile _ _ _ (scalar i₁ * ∑ k : Fin 4, (block1.mat (f ∘ y)).adjugate j k * rhs k)
    apply HasProfile.scale
    simp only [← hentry, mix_dot f (A.adjugate j) rhs u]
    have hcol : A.adjugate j 2 + u*A.adjugate j 3 = if j=3 then A.det else 0 :=
      block1_column y hy j
    rw [hcol]
    have mono : ∀ j : Fin 4, ∀ k, coordProfile 8 k ≤ coordProfile (block1.holes j) k := by decide
    have common (k : Fin 4) (hk : k ≠ 2) : HasProfile u v (coordProfile (block1.holes j))
        (mixedRhs rhs (f u) k) := by
      have hk' := hr k
      rw [if_neg hk] at hk'
      exact hk'.mono (mono j)
    apply HasProfile.add
    · exact (((common 0 (by decide)).scale _).add ((common 1 (by decide)).scale _)).add
        ((common 3 (by decide)).scale _)
    · by_cases hj : j=3
      · subst j
        rw [if_pos rfl]
        exact (hr 2).scale _
      · simp only [if_neg hj, map_zero, zero_mul]
        exact profile_zero _ _ _
  intro i hi
  apply (hb i hi).add
  apply profile_sum
  intro j _
  split
  · rename_i h
    rw [← h]
    exact hsol j
  · exact profile_zero _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem polyRow_profile [Nontrivial R] (lam : R) (y : ℕ → R) (hy : y 1 = 1)
    (i₁ i₂ i₃ : R) (i : Fin 19) :
    HasProfile (y 2) (y 3) (rowProfile i) (polyRow lam y i₁ i₂ i₃ i) := by
  have hw := profile_from_fifteen lam y i₁ i₂ i₃ (afterFifteen_profile lam y hy i₁ i₂ i₃)
  have hchk : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70 ∧ EqOK (rowNumber i) (rowProfile (if i=1 ∨ i=2 then 0 else i.val)) := by
    unfold EqOK ProdOK
    decide
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hchk i
  have he := profile_equation (y 2) (y 3) lam y _ _ _ _ hw h₄ h₁ (by decide) h₂ h₃
  have init := profile_initial (y 2) (y 3)
  rw [polyRow_eq]
  unfold rowFactor
  by_cases hc : i=1
  · subst i
    rw [if_pos rfl]
    exact (init 4 (Or.inl (by decide))).mul he (by unfold ProdOK; decide)
  by_cases hb : i=2
  · subst i
    rw [if_neg hc, if_pos rfl]
    exact (init 3 (Or.inl (by decide))).mul he (by unfold ProdOK; decide)
  rw [if_neg hc, if_neg hb, one_mul]
  have hi : ¬(i=1 ∨ i=2) := not_or_intro hc hb
  rw [if_neg hi] at he
  exact he

end XiongElim

namespace XiongElim

open XiongDegree

def shearedSlot (j : Fin 16) : Fin 21 :=
  if j=7 then 16 else if j=9 then 17 else if j=10 then 19 else if j=11 then 20 else widen j

variable {K : Type*} [Field K]

private theorem sheared_entry (lam : K) (y : ℕ → K) (i₁ i₂ i₃ : K)
    (ix : Fin 16 → Fin 19) (i j : Fin 16) :
    sheared ((polyMatrix lam y i₁ i₂ i₃).submatrix ix id) (y 2) (y 3) i j =
    feature (y 2) (y 3) (polyRow lam y i₁ i₂ i₃ (ix i)) (shearedSlot j) := by
  fin_cases j <;>
    simp +decide [sheared, transform, scaleColumn, addColumn,
      Matrix.submatrix_apply, polyMatrix, feature, shearedSlot, widen, smul_eq_mul] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem polyMatrix_minor_degree (lam : K) (y : ℕ → K) (hy : y 1 = 1)
    (i₁ i₂ i₃ : K) (k : Fin 4) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows k) id).det.natDegree ≤ minorBound k := by
  apply minor_degree_of_entries _ (y 2) (y 3)
  intro i j
  rw [sheared_entry]
  intro hn
  have hp := polyRow_profile lam y hy i₁ i₂ i₃ (minorRows k i) (shearedSlot j) hn
  have ok : ∀ k i j, rowProfile (minorRows k i) (shearedSlot j) = 0 ∨
      (rowProfile (minorRows k i) (shearedSlot j) : ℤ)-1 ≤
        rowPotential k i + (colPotential k j + shift j) := by decide
  specialize ok k i j
  omega

theorem polyMatrix_minor_A (lam : K) (y : ℕ → K) (hy : y 1 = 1) (i₁ i₂ i₃ : K) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows 0) id).det.natDegree ≤ 23 :=
  polyMatrix_minor_degree lam y hy i₁ i₂ i₃ 0

theorem polyMatrix_minor_B (lam : K) (y : ℕ → K) (hy : y 1 = 1) (i₁ i₂ i₃ : K) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows 1) id).det.natDegree ≤ 23 :=
  polyMatrix_minor_degree lam y hy i₁ i₂ i₃ 1

theorem polyMatrix_minor_C (lam : K) (y : ℕ → K) (hy : y 1 = 1) (i₁ i₂ i₃ : K) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows 2) id).det.natDegree ≤ 23 :=
  polyMatrix_minor_degree lam y hy i₁ i₂ i₃ 2

theorem polyMatrix_minor_D (lam : K) (y : ℕ → K) (hy : y 1 = 1) (i₁ i₂ i₃ : K) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows 3) id).det.natDegree ≤ 24 :=
  polyMatrix_minor_degree lam y hy i₁ i₂ i₃ 3

end XiongElim

namespace XiongBridge

def Multiplicative (b : ℕ → ℂ) : Prop :=
  b 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → b (m*n) = b m * b n

noncomputable def product (k : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n + (XiongBernoulli.lamQ k : ℂ) * ∑ i ∈ Finset.Ico 1 n,
    (ArithmeticFunction.sigma (2*k-1) i : ℂ) * b (n-i)

end XiongBridge

namespace XiongBridge

open XiongBernoulli XiongTransfer

def sigmaField {p : ℕ} (k i : ℕ) : ZMod p := ArithmeticFunction.sigma (2*k-1) i

variable {p : ℕ} [Fact p.Prime]

theorem localize_modEq {q : ℚ} {r : ZMod p} (h : ModEqP p q r) :
    ∃ hq : q ∈ pIntSubring p, toZMod p ⟨q,hq⟩ = r := by
  obtain ⟨a,b,hb,hq,hr⟩ := h
  have hm : q ∈ pIntSubring p :=
    ⟨a,b,hb,by change q = (a : ℚ) * (b : ℚ)⁻¹; simpa only [div_eq_mul_inv] using hq⟩
  have hbq : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hb (e ▸ dvd_zero _))
  have hm' : (⟨q,hm⟩ : pIntSubring p) * (b : pIntSubring p) = (a : pIntSubring p) := by
    apply Subtype.ext
    exact (eq_div_iff hbq).1 hq
  refine ⟨hm, mul_left_cancel₀ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb) ?_⟩
  simpa only [map_mul,map_intCast,hr,mul_comm (toZMod p _)] using congrArg (toZMod p) hm'

theorem sigmaField_eq {k k0 : ℕ} (hk : 0 < k) (hk0 : 0 < k0)
    (he : 2*k ≡ 2*k0 [MOD p-1]) :
    sigmaField (p := p) k = sigmaField k0 := by
  funext i
  simp only [sigmaField, ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hz : (d : ZMod p) = 0
  · simp [hz,show 2*k-1 ≠ 0 by omega,show 2*k0-1 ≠ 0 by omega]
  have h : 2*k-1 ≡ 2*k0-1 [MOD p-1] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2*k),Nat.sub_add_cancel (by omega : 1 ≤ 2*k0)] using he
  rw [← pow_mod_orderOf,← pow_mod_orderOf (d : ZMod p) (2*k0-1)]
  exact congrArg _ (h.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)))

def lambdaField (p g k0 : ℕ) : ZMod p :=
  if 2*k0 = p-1 then 0 else
    -(2 : ZMod p)*((g : ZMod p)^(2*k0)-1)*(voronoiSum p g (2*k0))⁻¹

theorem weight_reduction {g k k0 : ℕ} (hp : 2 < p) (hg : 0 < g) (hgp : g < p)
    (hk : 0 < k) (hk0 : 0 < k0) (hle : 2*k0 ≤ p-1) (he : 2*k ≡ 2*k0 [MOD p-1])
    (huv : 2*k0 < p-1 → (g : ZMod p)^(2*k0)-1 ≠ 0 ∧ voronoiSum p g (2*k0) ≠ 0) :
    lamQ k ≠ 0 ∧ ∃ hm : lamQ k ∈ pIntSubring p,
      toZMod p ⟨lamQ k,hm⟩ = lambdaField p g k0 := by
  have H : bernoulli (2*k) ≠ 0 ∧ ModEqP p (lamQ k) (lambdaField p g k0) := by
    by_cases h : 2*k0 = p-1
    · have hd : p-1 ∣ 2*k := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq,h,Nat.mod_self] using he)
      simpa only [lambdaField,if_pos h] using lambda_mod_p_of_dvd hp hk hd
    · have ht := lt_of_le_of_ne hle h
      simpa only [lambdaField,if_neg h] using
        lambda_mod_p_of_not_dvd hg hgp hk hk0 ht he (huv ht).1 (huv ht).2
  exact ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (by exact_mod_cast hk.ne'))) H.1,
    localize_modEq H.2⟩

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongTransfer XiongElim XiongDegree Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def minorPoly (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (ix : Fin 4) :=
  ((polyMatrix lam y i₁ i₂ i₃).submatrix (minorRows ix) id).det

theorem map_minor (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (ix : Fin 4) :
    (minorPoly lam y i₁ i₂ i₃ ix).map φ =
    minorPoly (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) ix := by
  unfold minorPoly
  rw [← map_polyMatrix]
  exact (mapRingHom φ).map_det _

theorem map_block_det (φ : R →+* S) (q : Block) (y : ℕ → R) :
    φ (detEval (q.mat y)) = detEval (q.mat (φ ∘ y)) := by
  simp only [detEval_eq, RingHom.map_det, map_mat]

theorem minor_vanishes (φ : R →+* ℂ) (M : Matrix (Fin 19) (Fin 16) (Polynomial R))
    (ix : Fin 16 → Fin 19) (a : ℂ) (v : Fin 16 → ℂ) (hv : v 0 = 1)
    (h : M.map (atPoint φ a) *ᵥ v = 0) :
    (((M.submatrix ix id).det.map φ).eval a) = 0 := by
  change atPoint φ a _ = 0
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,fun hz => one_ne_zero (hv.symm.trans (congrFun hz 0)),?_⟩
  funext i
  exact congrFun h (ix i)

variable {p : ℕ} [Fact p.Prime]

noncomputable def sigLocal (p : ℕ) [Fact p.Prime] (k i : ℕ) : pIntSubring p :=
  (ArithmeticFunction.sigma (2*k-1) i : ℕ)

theorem sigLocal_one (k : ℕ) : sigLocal p k 1 = 1 := by simp [sigLocal]

theorem finite_sig {k k0 : ℕ} (hk : 0 < k) (hk0 : 0 < k0) (he : 2*k ≡ 2*k0 [MOD p-1]) :
    toZMod p ∘ sigLocal p k = sigmaField k0 := by
  rw [← sigmaField_eq hk hk0 he]
  funext i
  exact map_natCast _ _

noncomputable def blockInv (x : pIntSubring p) (h : toZMod p x ≠ 0) : pIntSubring p :=
  ↑(isUnit_of_toZMod_ne_zero p h).unit⁻¹

theorem blockInv_mul {x : pIntSubring p} (h : toZMod p x ≠ 0) : blockInv x h * x = 1 :=
  (isUnit_of_toZMod_ne_zero p h).unit.inv_mul

theorem blockInv_residue {x : pIntSubring p} (h : toZMod p x ≠ 0) :
    toZMod p (blockInv x h) = (toZMod p x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_one,map_mul] using congrArg (toZMod p) (blockInv_mul h)

theorem matrix_kernel {k : ℕ} (lam : pIntSubring p) (hlam : (lam : ℚ) = lamQ k)
    (hn : lamQ k ≠ 0) (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b)
    (hc : Multiplicative (product k b))
    (i₁ i₂ i₃ : pIntSubring p)
    (h₁ : i₁ * detBlock1 (sigLocal p k) = 1)
    (h₂ : i₂ * detBlock2 (sigLocal p k) = 1)
    (h₃ : i₃ * detBlock3 (sigLocal p k) = 1) :
    (polyMatrix lam (sigLocal p k) i₁ i₂ i₃).map (atPoint (toComplex p) (b 2))
      *ᵥ monomVec (b 3) (b 4) (b 7) = 0 := by
  let φ := toComplex p
  have H (q : Block) {z : pIntSubring p} (h : z * detEval (q.mat (sigLocal p k)) = 1) :
      φ z * detEval (q.mat (φ ∘ sigLocal p k)) = 1 := by
    simpa only [map_mul,map_one,map_block_det] using congrArg φ h
  have hl : φ lam = (lamQ k : ℂ) := by change ((lam : ℚ) : ℂ) = _; rw [hlam]
  have hy : φ ∘ sigLocal p k = fun i => (ArithmeticFunction.sigma (2*k-1) i : ℂ) := by
    funext i
    exact map_natCast _ _
  have cm : Multiplicative (fun n => b n + φ lam * ∑ i ∈ Finset.Ico 1 n,
      (φ ∘ sigLocal p k) i * b (n-i)) := by rw [hl,hy]; exact hc
  have hs := runElim_sound (φ lam) (φ ∘ sigLocal p k) b (φ i₁) (φ i₂) (φ i₃) h0 hb.1 hb.2 cm
    (hl ▸ (by exact_mod_cast hn)) (by change φ (sigLocal p k 1) = 1; rw [sigLocal_one,map_one]) (H block1 h₁) (H block2 h₂) (H block3 h₃)
  have he := polyMatrix_mulVec _ _ _ _ _ _ _ _ _ hs.2
  rw [← map_polyMatrix] at he
  exact he

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongElim Polynomial

theorem ofListMod_coeff (p : ℕ) (cs : List ℕ) (n : ℕ) :
    (ofListMod p cs).coeff n = ((cs[n]?.getD 0 : ℕ) : ZMod p) := by
  induction cs generalizing n with
  | nil => simp [ofListMod]
  | cons c cs ih =>
    cases n with
    | zero => simp [ofListMod]
    | succ n => simp [ofListMod, coeff_X_mul,ih]

theorem ofListMod_degree (p : ℕ) (cs : List ℕ) (d : ℕ) (h : cs.length ≤ d+1) :
    (ofListMod p cs).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [ofListMod_coeff,List.getElem?_eq_none (by omega : cs.length ≤ n)]

def listEqZeroPad : List ℕ → List ℕ → Bool
  | [], bs => bs.all (· == 0)
  | a::as, [] => a == 0 && listEqZeroPad as []
  | a::as, b::bs => a == b && listEqZeroPad as bs

theorem ofListMod_zero (p : ℕ) (cs : List ℕ) (h : cs.all (· == 0) = true) :
    ofListMod p cs = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [ofListMod,h.1,ih h.2]

theorem listEqZeroPad_sound (p : ℕ) {as bs : List ℕ} (h : listEqZeroPad as bs) :
    ofListMod p as = ofListMod p bs := by
  induction as generalizing bs with
  | nil => exact (ofListMod_zero p bs h).symm
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [listEqZeroPad,Bool.and_eq_true,beq_iff_eq] at h
      simpa only [ofListMod,h.1,Nat.cast_zero,C_0,zero_add,mul_zero] using
        congrArg (fun q => (X : Polynomial (ZMod p))*q) (ih h.2)
    | cons b bs =>
      simp only [listEqZeroPad,Bool.and_eq_true,beq_iff_eq] at h
      simp only [ofListMod,h.1,ih h.2]

def rootCoeffs (p : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | r::rs => mulListMod p [p-r%p,1] (rootCoeffs p rs)

theorem rootCoeffs_spec (p : ℕ) [NeZero p] (rs : List ℕ) :
    ofListMod p (rootCoeffs p rs) = (rs.map (fun r => X - C (r : ZMod p))).prod := by
  induction rs with
  | nil => simp [rootCoeffs,ofListMod]
  | cons r rs ih =>
    have h : r%p ≤ p := (Nat.mod_lt r (NeZero.pos p)).le
    simp [rootCoeffs,mulListMod_spec,ih,ofListMod,Nat.cast_sub h,ZMod.natCast_mod,sub_eq_add_neg,add_comm]

structure CaseData where
  p : ℕ
  k0 : ℕ
  g : ℕ
  m1 : Fin 4
  m2 : Fin 4
  d1 : List ℕ
  d2 : List ℕ
  u : List ℕ
  v : List ℕ
  roots : List ℕ
  deriving DecidableEq

def CaseData.arith (c : CaseData) : Prop :=
  (2*c.k0 < c.p-1 → (c.g : ZMod c.p)^(2*c.k0)-1 ≠ 0 ∧ voronoiSum c.p c.g (2*c.k0) ≠ 0) ∧
  detBlock1 (sigmaField (p := c.p) c.k0) ≠ 0 ∧ detBlock2 (sigmaField (p := c.p) c.k0) ≠ 0 ∧
  detBlock3 (sigmaField (p := c.p) c.k0) ≠ 0 ∧
  ((c.d1[23]?.getD 0 : ℕ) : ZMod c.p) ≠ 0 ∧ c.d1.length ≤ 24 ∧
  c.d2.length ≤ (if c.m2=3 then 25 else 24) ∧
  listEqZeroPad (addListMod c.p (mulListMod c.p c.u c.d1) (mulListMod c.p c.v c.d2))
    (rootCoeffs c.p c.roots)

theorem CaseData.bezout (c : CaseData) [NeZero c.p] (h : c.arith) :
    ofListMod c.p c.u * ofListMod c.p c.d1 + ofListMod c.p c.v * ofListMod c.p c.d2 =
    (c.roots.map (fun r => X - C (r : ZMod c.p))).prod := by
  rw [← rootCoeffs_spec, ← mulListMod_spec, ← mulListMod_spec, ← addListMod_spec]
  exact listEqZeroPad_sound c.p h.2.2.2.2.2.2.2

end XiongBridge

namespace XiongBridge

def case_71_1 : CaseData :=
  ⟨71,1,7,2,3,[30, 58, 48, 1, 57, 20, 57, 27, 22, 14, 43, 33, 55, 66, 57, 26, 68, 9, 20, 35, 67, 50, 12, 40],[15, 19, 55, 41, 52, 54, 54, 11, 47, 19, 28, 37, 11, 33, 63, 16, 61, 0, 68, 31, 55, 53, 16, 26],[39, 18, 57, 21, 63, 67, 4, 37, 39, 47, 31, 39, 11, 45, 38, 52, 59, 4, 27, 68, 14, 43],[23, 35, 41, 7, 21, 66, 21, 49, 21, 23, 1, 36, 54, 23, 57, 15, 70, 23, 27, 58, 51, 54],[47]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_1 : case_71_1.arith := by unfold CaseData.arith; decide

def case_71_2 : CaseData :=
  ⟨71,2,7,0,3,[34, 13, 4, 14, 38, 21, 9, 66, 2, 37, 35, 25, 35, 40, 26, 70, 4, 42, 43, 17, 43, 46, 45, 3],[35, 54, 55, 69, 1, 50, 35, 61, 44, 61, 56, 42, 58, 67, 66, 55, 67, 36, 21, 9, 54, 46, 23, 49],[2, 68, 59, 36, 21, 7, 16, 2, 40, 18, 52, 25, 23, 58, 3, 39, 56],[66, 4, 33, 49, 61, 22, 11, 59, 26, 23, 60, 8, 48, 70, 38, 19, 27],[47, 3, 40, 67, 63, 18]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_2 : case_71_2.arith := by unfold CaseData.arith; decide

def case_71_3 : CaseData :=
  ⟨71,3,7,0,3,[53, 0, 59, 29, 0, 1, 29, 44, 18, 23, 70, 10, 40, 22, 9, 40, 19, 24, 24, 64, 13, 42, 62, 1],[58, 55, 21, 65, 18, 34, 1, 64, 70, 10, 59, 2, 25, 39, 23, 14, 24, 44, 40, 30, 5, 41, 2, 2],[11, 36, 70, 42, 55, 36, 23, 19, 11, 59, 27, 20, 60, 12, 58, 61, 14, 46, 12, 70],[48, 27, 69, 28, 5, 31, 56, 60, 33, 22, 17, 65, 62, 3, 59, 43, 55, 35, 60, 36],[47, 3, 30]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_3 : case_71_3.arith := by unfold CaseData.arith; decide

def case_71_4 : CaseData :=
  ⟨71,4,7,0,3,[9, 57, 33, 26, 6, 33, 1, 29, 12, 51, 17, 59, 50, 34, 49, 46, 36, 58, 12, 9, 39, 68, 23, 8],[70, 54, 67, 17, 54, 1, 65, 24, 70, 27, 7, 17, 46, 65, 19, 44, 17, 52, 24, 17, 10, 41, 39, 46],[23, 46, 51, 41, 10, 69, 13, 52, 8, 63, 69, 23, 57, 30, 1, 50, 49, 6, 3, 8, 59],[31, 7, 46, 68, 4, 5, 3, 13, 23, 25, 15, 51, 68, 59, 10, 65, 11, 56, 2, 7, 70],[47, 40]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_4 : case_71_4.arith := by unfold CaseData.arith; decide

def case_71_5 : CaseData :=
  ⟨71,5,7,0,3,[23, 64, 66, 57, 61, 69, 7, 42, 27, 44, 0, 36, 51, 25, 62, 26, 30, 10, 60, 50, 16, 8, 28, 6],[31, 32, 34, 8, 67, 19, 27, 12, 64, 8, 60, 30, 30, 45, 53, 2, 28, 14, 40, 62, 55, 63, 68, 15],[34, 25, 25, 62, 48, 18, 53, 3, 14, 58, 53, 18, 61, 11, 28, 3, 36, 48, 8, 14, 46],[32, 69, 26, 24, 11, 6, 12, 62, 11, 20, 0, 22, 22, 29, 32, 13, 24, 14, 68, 62, 10],[47, 3]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_5 : case_71_5.arith := by unfold CaseData.arith; decide

def case_71_6 : CaseData :=
  ⟨71,6,7,0,3,[59, 28, 42, 24, 68, 27, 65, 62, 43, 2, 57, 49, 57, 31, 22, 34, 7, 51, 3, 53, 18, 28, 23, 28],[50, 48, 46, 5, 54, 29, 38, 45, 22, 51, 17, 45, 31, 44, 27, 17, 0, 28, 60, 18, 26, 51, 65, 53],[17, 11, 3, 36, 3, 66, 27, 48, 21, 29, 58, 34, 61, 38, 58, 45, 52, 29, 3, 12, 45, 19, 40],[68, 67, 38, 38, 21, 56, 40, 45, 66, 33, 38, 3, 20, 56, 52, 10, 18, 34, 55, 70, 24, 31, 7],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_6 : case_71_6.arith := by unfold CaseData.arith; decide

def case_71_7 : CaseData :=
  ⟨71,7,7,0,3,[1, 9, 38, 51, 25, 56, 67, 46, 67, 32, 4, 70, 31, 11, 7, 16, 35, 20, 19, 13, 55, 9, 26, 34],[26, 47, 20, 55, 17, 59, 9, 49, 42, 64, 21, 57, 19, 20, 40, 49, 62, 36, 46, 5, 17, 62, 45, 44],[0, 8, 44, 8, 20, 13, 35, 10, 7, 45, 49, 38, 1, 61, 37, 53, 3, 35, 16, 45, 39, 48],[61, 26, 60, 2, 64, 28, 24, 49, 0, 32, 9, 10, 61, 70, 36, 47, 35, 18, 47, 68, 12, 21],[47]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_7 : case_71_7.arith := by unfold CaseData.arith; decide

def case_71_8 : CaseData :=
  ⟨71,8,7,0,3,[63, 32, 50, 11, 13, 2, 20, 1, 64, 56, 45, 15, 29, 6, 11, 4, 22, 11, 31, 14, 18, 43, 60, 12],[11, 49, 58, 44, 3, 70, 27, 40, 53, 0, 42, 63, 27, 35, 0, 54, 64, 26, 21, 69, 56, 28, 0, 40],[9, 27, 67, 54, 30, 55, 52, 67, 58, 47, 38, 51, 17, 37, 48, 4, 50, 26, 65, 0, 6, 19, 53],[26, 39, 38, 47, 47, 22, 54, 6, 5, 6, 27, 1, 51, 66, 64, 4, 20, 65, 10, 2, 30, 0, 48],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_8 : case_71_8.arith := by unfold CaseData.arith; decide

def case_71_9 : CaseData :=
  ⟨71,9,7,0,3,[29, 7, 0, 0, 27, 41, 56, 11, 57, 69, 51, 24, 10, 37, 45, 53, 52, 53, 44, 48, 3, 6, 50, 14],[31, 57, 21, 55, 63, 58, 13, 52, 57, 17, 65, 36, 49, 10, 21, 12, 44, 5, 37, 34, 65, 51, 3, 28],[35, 49, 70, 70, 37, 52, 58, 5, 42, 29, 46, 0, 35, 14, 56, 23, 31, 64, 50, 21, 23, 54, 22],[36, 61, 48, 23, 66, 59, 64, 55, 56, 1, 19, 18, 9, 67, 69, 27, 43, 26, 21, 70, 34, 49, 60],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_9 : case_71_9.arith := by unfold CaseData.arith; decide

def case_71_10 : CaseData :=
  ⟨71,10,7,0,3,[21, 66, 36, 4, 18, 58, 16, 61, 60, 38, 33, 65, 56, 2, 0, 0, 57, 48, 55, 38, 38, 19, 2, 29],[11, 46, 29, 37, 62, 14, 46, 69, 39, 25, 3, 16, 29, 11, 16, 38, 60, 70, 0, 52, 11, 55, 25, 14],[26, 9, 17, 22, 22, 60, 63, 44, 16, 3, 50, 54, 42, 18, 5, 25, 56, 39, 15, 14, 44, 47, 21],[15, 61, 5, 69, 69, 61, 51, 56, 48, 28, 62, 17, 62, 40, 35, 58, 13, 9, 30, 13, 70, 61, 63],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_10 : case_71_10.arith := by unfold CaseData.arith; decide

def case_71_11 : CaseData :=
  ⟨71,11,7,0,3,[2, 59, 70, 9, 30, 18, 37, 40, 20, 19, 61, 30, 37, 9, 16, 3, 27, 69, 37, 19, 58, 52, 49, 9],[7, 18, 68, 48, 36, 70, 32, 52, 60, 2, 17, 17, 56, 65, 65, 49, 52, 5, 59, 1, 41, 31, 22, 60],[66, 25, 5, 54, 21, 25, 25, 55, 35, 25, 49, 35, 61, 61, 67, 9, 8, 25, 45, 41, 11, 28, 44],[32, 44, 63, 26, 37, 40, 53, 38, 32, 53, 34, 33, 28, 60, 10, 65, 63, 69, 2, 13, 31, 65, 36],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_11 : case_71_11.arith := by unfold CaseData.arith; decide

def case_71_12 : CaseData :=
  ⟨71,12,7,0,3,[34, 4, 41, 19, 56, 70, 37, 39, 2, 67, 65, 7, 6, 48, 47, 38, 28, 15, 34, 70, 10, 28, 41, 4],[5, 34, 70, 63, 14, 68, 57, 34, 11, 41, 43, 19, 21, 49, 17, 13, 16, 50, 26, 46, 22, 48, 69, 15],[24, 12, 43, 3, 54, 25, 51, 64, 45, 14, 46, 39, 32, 37, 46, 47, 23, 58, 19, 70, 22, 8, 39],[50, 42, 35, 32, 29, 42, 8, 70, 21, 28, 47, 19, 2, 0, 52, 16, 19, 48, 66, 30, 47, 12, 18],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_12 : case_71_12.arith := by unfold CaseData.arith; decide

def case_71_13 : CaseData :=
  ⟨71,13,7,0,3,[28, 57, 24, 70, 55, 41, 13, 26, 54, 69, 3, 16, 56, 15, 55, 29, 19, 31, 0, 0, 39, 41, 26, 52],[10, 46, 8, 31, 49, 22, 42, 29, 60, 25, 5, 29, 34, 49, 12, 4, 43, 35, 54, 2, 28, 64, 35, 30],[15, 51, 40, 58, 15, 40, 9, 14, 22, 22, 53, 48, 28, 63, 61, 27, 1, 19, 61, 54, 39, 0, 14],[22, 61, 37, 18, 60, 0, 13, 32, 32, 15, 15, 39, 59, 65, 10, 10, 44, 51, 19, 67, 22, 43, 42],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_13 : case_71_13.arith := by unfold CaseData.arith; decide

def case_71_14 : CaseData :=
  ⟨71,14,7,0,3,[47, 66, 24, 38, 70, 14, 26, 67, 30, 23, 55, 7, 47, 44, 27, 51, 62, 53, 5, 44, 64, 43, 30, 5],[10, 40, 70, 69, 6, 37, 66, 64, 2, 31, 48, 5, 46, 7, 35, 13, 4, 10, 18, 51, 32, 48, 63, 46],[30, 51, 20, 19, 8, 57, 6, 66, 13, 60, 36, 16, 27, 64, 29, 47, 69, 16, 68, 52, 2, 28, 8],[65, 62, 44, 60, 46, 4, 50, 46, 63, 39, 16, 6, 29, 17, 29, 8, 48, 20, 29, 13, 32, 34, 30],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_14 : case_71_14.arith := by unfold CaseData.arith; decide

def case_71_15 : CaseData :=
  ⟨71,15,7,0,3,[55, 67, 32, 36, 14, 20, 33, 27, 34, 50, 56, 51, 67, 48, 45, 52, 59, 37, 41, 0, 14, 70, 16, 55],[2, 58, 66, 17, 60, 14, 12, 10, 53, 9, 10, 69, 55, 13, 42, 48, 70, 31, 58, 18, 49, 67, 46, 26],[43, 9, 51, 66, 43, 16, 32, 55, 68, 48, 34, 28, 51, 31, 3, 4, 40, 8, 34, 23, 3, 27, 60],[25, 1, 20, 58, 37, 65, 35, 62, 52, 16, 57, 11, 37, 0, 65, 7, 22, 52, 52, 25, 66, 32, 26],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_15 : case_71_15.arith := by unfold CaseData.arith; decide

def case_71_16 : CaseData :=
  ⟨71,16,7,0,3,[42, 62, 52, 54, 49, 22, 18, 24, 42, 35, 56, 58, 23, 21, 67, 62, 54, 66, 37, 56, 34, 40, 36, 68],[43, 15, 39, 7, 55, 19, 19, 19, 22, 54, 39, 15, 13, 31, 7, 57, 0, 40, 25, 65, 51, 67, 49, 26],[42, 62, 65, 27, 5, 66, 43, 38, 27, 25, 13, 32, 59, 41, 51, 59, 48, 28, 26, 49, 41, 58, 17],[30, 55, 62, 44, 54, 45, 59, 2, 67, 35, 45, 30, 48, 41, 1, 3, 35, 23, 66, 7, 57, 43, 32],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_16 : case_71_16.arith := by unfold CaseData.arith; decide

def case_71_17 : CaseData :=
  ⟨71,17,7,0,3,[44, 41, 63, 28, 9, 30, 51, 34, 1, 61, 0, 19, 16, 61, 21, 13, 2, 17, 10, 31, 65, 56, 52, 35],[45, 0, 33, 10, 29, 43, 29, 43, 65, 21, 32, 24, 52, 14, 66, 2, 6, 17, 67, 18, 37, 42, 22, 44],[8, 60, 4, 6, 41, 51, 39, 3, 18, 38, 44, 34, 38, 31, 63, 24, 58, 68, 58, 48, 57, 31, 62],[49, 65, 0, 67, 69, 67, 16, 70, 38, 11, 15, 36, 36, 36, 49, 12, 12, 43, 64, 37, 66, 30, 12],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_17 : case_71_17.arith := by unfold CaseData.arith; decide

def case_71_18 : CaseData :=
  ⟨71,18,7,1,3,[67, 55, 37, 58, 59, 52, 31, 23, 24, 34, 61, 24, 10, 45, 56, 31, 28, 32, 15, 30, 50, 23, 3, 42],[47, 37, 37, 51, 63, 40, 46, 53, 41, 12, 25, 8, 35, 0, 4, 55, 70, 24, 69, 57, 35, 57, 17, 59],[45, 29, 60, 58, 5, 33, 63, 27, 44, 30, 34, 17, 48, 17, 62, 7, 16, 18, 11, 22, 7, 37, 43],[25, 54, 8, 4, 48, 33, 46, 63, 59, 9, 7, 57, 21, 64, 8, 8, 22, 67, 5, 47, 20, 31, 44],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_18 : case_71_18.arith := by unfold CaseData.arith; decide

def case_71_19 : CaseData :=
  ⟨71,19,7,0,3,[17, 38, 44, 9, 35, 54, 34, 11, 7, 30, 43, 6, 53, 22, 54, 3, 25, 52, 4, 46, 26, 15, 22, 26],[6, 68, 0, 41, 51, 47, 35, 3, 17, 41, 3, 33, 14, 28, 27, 59, 51, 43, 53, 16, 6, 62, 64, 3],[42, 67, 58, 29, 6, 26, 64, 19, 52, 34, 20, 41, 6, 15, 45, 6, 22, 66, 62, 35, 22, 61, 69],[35, 35, 32, 51, 32, 69, 9, 8, 50, 31, 65, 15, 32, 56, 28, 8, 51, 12, 22, 69, 2, 55, 41],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_19 : case_71_19.arith := by unfold CaseData.arith; decide

def case_71_20 : CaseData :=
  ⟨71,20,7,0,3,[46, 65, 2, 35, 26, 45, 46, 7, 68, 35, 46, 2, 50, 31, 58, 62, 40, 13, 44, 27, 6, 8, 39, 63],[20, 50, 17, 12, 34, 15, 17, 55, 68, 25, 31, 53, 70, 67, 11, 39, 69, 65, 29, 32, 45, 68, 44, 10],[11, 48, 5, 24, 19, 18, 66, 21, 49, 12, 57, 4, 32, 19, 56, 65, 59, 38, 21, 44, 44, 1, 30],[28, 43, 48, 40, 41, 61, 38, 12, 57, 57, 23, 65, 10, 27, 19, 68, 17, 44, 33, 43, 66, 48, 24],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_20 : case_71_20.arith := by unfold CaseData.arith; decide

def case_71_21 : CaseData :=
  ⟨71,21,7,0,3,[52, 23, 5, 47, 57, 49, 51, 25, 8, 64, 48, 28, 23, 21, 50, 35, 68, 56, 58, 59, 48, 17, 32, 8],[42, 2, 44, 36, 53, 35, 45, 43, 60, 43, 61, 64, 60, 36, 20, 68, 51, 44, 43, 3, 60, 32, 61, 14],[24, 67, 45, 8, 53, 48, 35, 7, 4, 21, 9, 49, 30, 5, 69, 58, 34, 14, 28, 60, 6, 24, 30],[43, 54, 38, 45, 11, 0, 58, 46, 34, 63, 43, 18, 23, 70, 24, 20, 28, 56, 23, 33, 56, 4, 64],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_21 : case_71_21.arith := by unfold CaseData.arith; decide

def case_71_22 : CaseData :=
  ⟨71,22,7,0,3,[34, 37, 62, 4, 62, 2, 39, 30, 32, 3, 31, 22, 4, 66, 15, 31, 10, 34, 12, 46, 7, 46, 57, 50],[56, 1, 57, 68, 23, 69, 51, 62, 62, 13, 35, 40, 9, 36, 43, 12, 47, 52, 44, 34, 16, 31, 22, 36],[22, 18, 33, 64, 38, 33, 7, 0, 26, 0, 47, 5, 9, 51, 48, 5, 26, 58, 23, 15, 62, 31, 28],[64, 52, 45, 7, 49, 48, 31, 13, 35, 1, 30, 57, 15, 10, 52, 3, 27, 19, 13, 57, 47, 42, 40],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_22 : case_71_22.arith := by unfold CaseData.arith; decide

def case_71_23 : CaseData :=
  ⟨71,23,7,0,3,[65, 67, 43, 16, 52, 50, 21, 68, 59, 9, 44, 19, 66, 1, 57, 51, 12, 30, 40, 17, 46, 39, 46, 51],[61, 33, 49, 1, 54, 25, 9, 40, 65, 54, 23, 44, 68, 18, 60, 61, 21, 65, 20, 28, 52, 56, 51, 45],[41, 61, 56, 31, 13, 44, 7, 9, 41, 51, 22, 21, 49, 61, 70, 38, 37, 59, 38, 54, 63, 17, 31],[25, 65, 8, 45, 37, 22, 3, 45, 17, 14, 16, 20, 28, 25, 70, 33, 28, 56, 26, 49, 47, 16, 69],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_23 : case_71_23.arith := by unfold CaseData.arith; decide

def case_71_24 : CaseData :=
  ⟨71,24,7,0,3,[29, 24, 47, 69, 36, 30, 66, 44, 39, 8, 61, 24, 17, 53, 19, 37, 41, 37, 18, 28, 62, 44, 20, 35],[3, 9, 32, 4, 25, 29, 37, 7, 1, 25, 60, 33, 5, 68, 69, 36, 69, 41, 33, 56, 1, 27, 58, 51],[56, 50, 69, 5, 68, 61, 9, 48, 35, 14, 52, 3, 3, 28, 65, 64, 42, 18, 51, 68, 48, 69, 18],[27, 29, 0, 36, 4, 65, 16, 24, 59, 40, 25, 28, 36, 68, 20, 2, 57, 62, 32, 1, 60, 10, 67],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_24 : case_71_24.arith := by unfold CaseData.arith; decide

def case_71_25 : CaseData :=
  ⟨71,25,7,0,3,[27, 20, 25, 22, 8, 0, 1, 18, 26, 28, 14, 49, 49, 9, 55, 48, 13, 43, 26, 56, 25, 39, 65, 23],[31, 48, 15, 25, 18, 67, 61, 70, 9, 20, 36, 47, 37, 19, 65, 48, 13, 25, 56, 11, 31, 17, 36, 38],[45, 6, 50, 11, 57, 70, 66, 66, 51, 65, 57, 12, 60, 10, 22, 39, 65, 49, 47, 22, 68, 16, 67],[41, 58, 54, 24, 12, 68, 50, 54, 24, 0, 37, 1, 64, 50, 27, 55, 36, 43, 50, 50, 28, 46, 51],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_25 : case_71_25.arith := by unfold CaseData.arith; decide

def case_71_26 : CaseData :=
  ⟨71,26,7,0,3,[50, 5, 10, 65, 11, 38, 14, 7, 24, 0, 66, 9, 53, 42, 46, 34, 63, 36, 45, 45, 47, 33, 5, 5],[48, 34, 70, 50, 2, 62, 19, 46, 53, 4, 25, 33, 63, 68, 3, 17, 44, 0, 20, 38, 37, 28, 62, 18],[39, 21, 43, 41, 24, 59, 50, 0, 25, 12, 56, 45, 27, 32, 68, 63, 35, 68, 70, 45, 13, 42, 64],[23, 48, 9, 29, 1, 69, 2, 7, 0, 10, 4, 49, 14, 1, 70, 7, 38, 0, 2, 50, 17, 9, 69],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_26 : case_71_26.arith := by unfold CaseData.arith; decide

def case_71_27 : CaseData :=
  ⟨71,27,7,0,3,[42, 43, 30, 60, 24, 38, 26, 11, 29, 3, 57, 54, 29, 48, 17, 29, 42, 6, 68, 4, 69, 30, 64, 42],[38, 38, 4, 38, 47, 61, 31, 38, 32, 35, 8, 19, 9, 64, 62, 46, 49, 43, 54, 22, 23, 61, 1, 61],[21, 60, 17, 31, 12, 57, 4, 31, 67, 70, 18, 58, 58, 47, 60, 46, 67, 15, 3, 28, 57, 60, 11],[31, 34, 65, 56, 65, 47, 35, 48, 42, 7, 37, 42, 47, 18, 38, 52, 1, 68, 34, 7, 35, 70, 32],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_27 : case_71_27.arith := by unfold CaseData.arith; decide

def case_71_28 : CaseData :=
  ⟨71,28,7,0,3,[7, 18, 17, 43, 63, 61, 67, 68, 70, 33, 41, 47, 28, 3, 45, 33, 0, 49, 25, 28, 12, 46, 20, 59],[32, 52, 4, 35, 25, 19, 19, 36, 7, 61, 21, 70, 44, 11, 30, 23, 4, 60, 62, 58, 21, 25, 25, 3],[69, 31, 35, 63, 19, 18, 53, 4, 22, 41, 66, 50, 50, 68, 1, 65, 14, 70, 14, 45, 39, 55, 22],[16, 46, 39, 17, 24, 69, 18, 65, 30, 59, 0, 11, 22, 68, 37, 19, 11, 24, 47, 36, 6, 50, 17],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_28 : case_71_28.arith := by unfold CaseData.arith; decide

def case_71_29 : CaseData :=
  ⟨71,29,7,0,3,[70, 9, 32, 24, 42, 38, 44, 19, 9, 29, 43, 34, 56, 68, 27, 13, 30, 52, 11, 40, 66, 42, 10, 57],[55, 63, 33, 50, 1, 27, 13, 48, 23, 40, 32, 24, 47, 31, 64, 19, 60, 63, 50, 5, 1, 16, 53, 70],[59, 68, 63, 1, 39, 13, 4, 44, 14, 10, 1, 22, 1, 8, 8, 7, 49, 64, 37, 58, 4, 54, 64],[14, 53, 26, 5, 4, 38, 44, 48, 39, 27, 6, 28, 32, 43, 54, 68, 64, 29, 10, 31, 27, 37, 27],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_29 : case_71_29.arith := by unfold CaseData.arith; decide

def case_71_31 : CaseData :=
  ⟨71,31,7,0,3,[13, 2, 15, 63, 41, 59, 23, 48, 69, 59, 64, 66, 69, 48, 25, 53, 42, 14, 26, 13, 49, 53, 1, 10],[48, 19, 2, 47, 64, 8, 6, 37, 58, 7, 58, 70, 48, 58, 47, 56, 56, 45, 69, 47, 23, 14, 44, 69],[61, 61, 55, 55, 36, 29, 25, 43, 10, 27, 56, 14, 25, 10, 25, 3, 43, 41, 8, 28, 29, 45, 49],[19, 3, 34, 29, 6, 60, 68, 25, 52, 34, 53, 62, 15, 17, 21, 61, 21, 23, 29, 46, 18, 66, 32],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_31 : case_71_31.arith := by unfold CaseData.arith; decide

def case_71_32 : CaseData :=
  ⟨71,32,7,0,3,[1, 7, 32, 47, 49, 44, 2, 42, 57, 49, 52, 55, 40, 45, 39, 9, 67, 40, 12, 53, 52, 39, 53, 1],[31, 43, 56, 41, 44, 47, 64, 23, 48, 29, 28, 12, 0, 36, 47, 67, 65, 44, 45, 64, 66, 37, 70, 55],[1, 19, 33, 69, 11, 27, 1, 32, 10, 69, 29, 64, 28, 39, 58, 68, 6, 28, 14, 22, 50, 53, 50],[0, 61, 51, 15, 10, 36, 43, 15, 33, 12, 63, 31, 33, 69, 4, 39, 27, 26, 25, 64, 13, 4, 12],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_32 : case_71_32.arith := by unfold CaseData.arith; decide

def case_71_33 : CaseData :=
  ⟨71,33,7,0,3,[51, 56, 21, 9, 37, 9, 7, 32, 67, 32, 37, 19, 23, 34, 62, 40, 46, 4, 49, 41, 47, 24, 65, 2],[44, 58, 20, 58, 7, 20, 48, 29, 39, 65, 43, 52, 15, 27, 9, 20, 48, 49, 61, 18, 29, 7, 25, 20],[33, 10, 31, 18, 1, 3, 40, 42, 64, 7, 55, 44, 53, 50, 27, 8, 8, 49, 13, 8, 8, 27, 48],[36, 70, 69, 50, 12, 26, 57, 21, 33, 4, 7, 57, 49, 32, 34, 3, 18, 2, 54, 0, 7, 39, 52],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_33 : case_71_33.arith := by unfold CaseData.arith; decide

def case_71_34 : CaseData :=
  ⟨71,34,7,0,3,[33, 49, 1, 7, 40, 6, 7, 59, 17, 66, 30, 15, 2, 52, 62, 22, 23, 15, 27, 62, 3, 30, 36, 17],[69, 62, 62, 63, 37, 38, 66, 68, 62, 21, 35, 65, 9, 67, 12, 1, 39, 24, 69, 54, 56, 12, 15, 18],[25, 59, 34, 64, 50, 41, 41, 51, 60, 16, 43, 70, 54, 64, 64, 68, 14, 2, 23, 55, 61, 62, 14],[57, 16, 22, 45, 7, 69, 10, 68, 45, 30, 62, 2, 60, 37, 5, 55, 24, 3, 32, 66, 59, 52, 42],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_34 : case_71_34.arith := by unfold CaseData.arith; decide

def case_71_35 : CaseData :=
  ⟨71,35,7,0,3,[3, 35, 63, 10, 59, 41, 37, 32, 61, 12, 44, 14, 49, 15, 59, 2, 28, 34, 13, 6, 54, 70, 16, 24],[44, 38, 21, 20, 2, 12, 58, 46, 55, 53, 17, 27, 30, 66, 21, 61, 66, 42, 56, 41, 29, 61, 67, 64],[43, 7, 21, 41, 5, 47, 68, 27, 23, 61, 44, 54, 1, 27, 50, 37, 46, 50, 25, 21, 37, 19, 46],[10, 18, 16, 58, 5, 42, 45, 44, 19, 33, 57, 1, 70, 14, 65, 60, 59, 54, 19, 47, 5, 28, 36],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_71_35 : case_71_35.arith := by unfold CaseData.arith; decide

def case_211_30 : CaseData :=
  ⟨211,30,2,0,3,[194, 93, 12, 108, 66, 119, 40, 181, 93, 33, 192, 85, 117, 12, 167, 49, 154, 108, 155, 104, 155, 70, 100, 177],[96, 165, 173, 133, 82, 120, 104, 138, 2, 179, 135, 3, 35, 37, 34, 77, 79, 39, 186, 52, 63, 178, 126, 77],[139, 179, 117, 150, 141, 152, 55, 76, 112, 10, 59, 206, 89, 88, 50, 57, 109, 101, 156, 30, 125, 192, 160],[51, 5, 191, 87, 158, 165, 64, 193, 195, 60, 165, 103, 139, 75, 98, 104, 145, 92, 202, 114, 185, 79, 183],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_211_30 : case_211_30.arith := by unfold CaseData.arith; decide

def case_211_65 : CaseData :=
  ⟨211,65,2,0,3,[127, 207, 206, 6, 21, 202, 183, 14, 205, 208, 55, 47, 37, 210, 118, 13, 91, 127, 98, 70, 23, 127, 72, 74],[57, 161, 117, 86, 96, 10, 199, 165, 191, 71, 180, 124, 142, 64, 56, 131, 92, 1, 152, 84, 203, 55, 141, 124],[124, 192, 135, 92, 126, 7, 167, 86, 203, 89, 54, 185, 27, 23, 152, 73, 155, 99, 154, 131, 183, 12, 141],[68, 144, 136, 155, 74, 167, 36, 169, 192, 128, 60, 82, 44, 31, 189, 185, 175, 69, 113, 107, 188, 35, 69],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_211_65 : case_211_65.arith := by unfold CaseData.arith; decide

def case_211_100 : CaseData :=
  ⟨211,100,2,0,3,[151, 208, 80, 48, 23, 52, 190, 158, 23, 65, 92, 197, 93, 168, 147, 95, 40, 143, 200, 7, 205, 157, 33, 70],[134, 102, 71, 161, 77, 67, 48, 57, 82, 67, 187, 23, 151, 112, 96, 135, 160, 106, 125, 75, 148, 100, 31, 195],[44, 181, 164, 92, 76, 199, 134, 38, 100, 206, 179, 186, 184, 171, 25, 173, 158, 146, 109, 132, 117, 101, 65],[163, 191, 84, 23, 16, 25, 105, 190, 48, 125, 167, 137, 30, 5, 116, 26, 55, 191, 31, 62, 56, 34, 47],[]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem arith_211_100 : case_211_100.arith := by unfold CaseData.arith; decide

def allCases : List CaseData := [case_71_1,case_71_2,case_71_3,case_71_4,case_71_5,case_71_6,case_71_7,case_71_8,case_71_9,case_71_10,case_71_11,case_71_12,case_71_13,case_71_14,case_71_15,case_71_16,case_71_17,case_71_18,case_71_19,case_71_20,case_71_21,case_71_22,case_71_23,case_71_24,case_71_25,case_71_26,case_71_27,case_71_28,case_71_29,case_71_31,case_71_32,case_71_33,case_71_34,case_71_35,case_211_30,case_211_65,case_211_100]

theorem allCases_arith {c : CaseData} (h : c ∈ allCases) : c.arith := by
  simp only [allCases,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact arith_71_1
  · exact arith_71_2
  · exact arith_71_3
  · exact arith_71_4
  · exact arith_71_5
  · exact arith_71_6
  · exact arith_71_7
  · exact arith_71_8
  · exact arith_71_9
  · exact arith_71_10
  · exact arith_71_11
  · exact arith_71_12
  · exact arith_71_13
  · exact arith_71_14
  · exact arith_71_15
  · exact arith_71_16
  · exact arith_71_17
  · exact arith_71_18
  · exact arith_71_19
  · exact arith_71_20
  · exact arith_71_21
  · exact arith_71_22
  · exact arith_71_23
  · exact arith_71_24
  · exact arith_71_25
  · exact arith_71_26
  · exact arith_71_27
  · exact arith_71_28
  · exact arith_71_29
  · exact arith_71_31
  · exact arith_71_32
  · exact arith_71_33
  · exact arith_71_34
  · exact arith_71_35
  · exact arith_211_30
  · exact arith_211_65
  · exact arith_211_100

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

theorem cover_weights (k : ℕ) :
    ∃ c ∈ allCases, 2*k ≡ 2*c.k0 [MOD c.p-1] := by
  have H : ∀ j : Fin 105, allCases.any (fun c =>
    decide ((c.p-1) ∣ 210 ∧ 2*j.val ≡ 2*c.k0 [MOD c.p-1])) = true := by decide
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (H ⟨k%105,Nat.mod_lt _ (by decide)⟩)
  obtain ⟨hp,hh⟩ := of_decide_eq_true h
  refine ⟨c,hc,Nat.ModEq.trans (?_ : 2*k ≡ 2*(k%105) [MOD c.p-1]) hh⟩
  apply Nat.ModEq.of_dvd hp
  exact Nat.ModEq.mul_left' 2 (Nat.mod_modEq k 105).symm

set_option maxRecDepth 8192 in
theorem caseFacts {c : CaseData} (hc : c ∈ allCases) :
    c.p.Prime ∧ 2<c.p ∧ 0<c.g ∧ c.g<c.p ∧ 0<c.k0 ∧ 2*c.k0≤c.p-1 ∧
    minorBound c.m1 = 23 ∧ minorBound c.m2 = (if c.m2=3 then 24 else 23) ∧ c.p<512 := by
  have H : allCases.all (fun c => decide (c.p.Prime ∧ 2<c.p ∧ 0<c.g ∧ c.g<c.p ∧ 0<c.k0 ∧
    2*c.k0≤c.p-1 ∧ minorBound c.m1 = 23 ∧ minorBound c.m2 = (if c.m2=3 then 24 else 23) ∧ c.p<512)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp H c hc)

noncomputable def caseMinor (c : CaseData) [Fact c.p.Prime] (ix : Fin 4) :=
  let y := sigmaField (p := c.p) c.k0
  minorPoly (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹ ix

theorem local_minors (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) :
    ∃ (lam i₁ i₂ i₃ : pIntSubring c.p),
      (lam : ℚ) = lamQ k ∧ toZMod c.p lam = lambdaField c.p c.g c.k0 ∧
      i₁ * detBlock1 (sigLocal c.p k) = 1 ∧ i₂ * detBlock2 (sigLocal c.p k) = 1 ∧
      i₃ * detBlock3 (sigLocal c.p k) = 1 ∧
      (polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (atPoint (toComplex c.p) (b 2))
         *ᵥ monomVec (b 3) (b 4) (b 7) = 0 ∧
      (∀ ix, let D := minorPoly lam (sigLocal c.p k) i₁ i₂ i₃ ix
             (D.map (toComplex c.p)).eval (b 2) = 0 ∧
             (D.map (toRat c.p)).natDegree ≤ minorBound ix ∧
             D.map (toZMod c.p) = caseMinor c ix) := by
  obtain ⟨_,hp,hg,hgp,hk0,hle,_⟩ := caseFacts hc
  obtain ⟨huv,h1,h2,h3,_⟩ := allCases_arith hc
  obtain ⟨hn,hm,hl⟩ := weight_reduction hp hg hgp hk hk0 hle he huv
  let lam : pIntSubring c.p := ⟨lamQ k, hm⟩
  let y := sigLocal c.p k
  let φ := toZMod c.p
  have hy : φ ∘ y = sigmaField c.k0 := finite_sig hk hk0 he
  have red (q : Block) : φ (detEval (q.mat y)) = detEval (q.mat (sigmaField c.k0)) := by
    rw [map_block_det,hy]
  have h₁ : φ (detBlock1 y) ≠ 0 := (red block1).trans_ne h1
  have h₂ : φ (detBlock2 y) ≠ 0 := (red block2).trans_ne h2
  have h₃ : φ (detBlock3 y) ≠ 0 := (red block3).trans_ne h3
  have ker := matrix_kernel lam rfl hn b h0 hb hprod _ _ _
    (blockInv_mul h₁) (blockInv_mul h₂) (blockInv_mul h₃)
  refine ⟨lam,_,_,_,rfl,hl,blockInv_mul h₁,blockInv_mul h₂,blockInv_mul h₃,ker,fun ix => ⟨?_,?_,?_⟩⟩
  · exact minor_vanishes _ _ (minorRows ix) _ _ (monomVec_zero ..) ker
  · rw [map_minor]
    apply polyMatrix_minor_degree
    simp [sigLocal,toRat]
  · change (minorPoly lam y _ _ _ ix).map φ = _
    rw [map_minor,hy,show φ lam = _ from hl]
    simp only [caseMinor,φ,blockInv_residue, detBlock1,detBlock2,detBlock3,red]

theorem reduced_factor (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1)
    (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2)
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) :
    ∃ F : Polynomial ℤ, FactorsAt c.p (b 2) F ∧ ¬ (c.p : ℤ) ∣ F.leadingCoeff ∧
      1 ≤ F.natDegree ∧
      F.map (Int.castRingHom (ZMod c.p)) ∣ (c.roots.map (fun r => X-C (r : ZMod c.p))).prod := by
  obtain ⟨lam,i₁,i₂,i₃,_,_,_,_,_,_,hm⟩ := local_minors c hc k hk he b h0 hb hprod
  obtain ⟨root1,deg1,red1⟩ := hm c.m1
  obtain ⟨root2,_,red2⟩ := hm c.m2
  have db := (caseFacts hc).2.2.2.2.2.2.1
  rw [db] at deg1
  have ht := (allCases_arith hc).2.2.2.2.1
  have lead : ((minorPoly lam (sigLocal c.p k) i₁ i₂ i₃ c.m1).map (toZMod c.p)).coeff 23 ≠ 0 := by
    rwa [red1,hD1,ofListMod_coeff]
  obtain ⟨F,_,_,hl,hd,hf,h1,h2⟩ := exists_primitive_minpoly_dvd c.p (b 2) _ _ 23 root1 root2 deg1 lead
  refine ⟨F,hf,hl,hd.trans (natDegree_map_le),?_⟩
  rw [red1,hD1] at h1
  rw [red2,hD2] at h2
  rw [← c.bezout (allCases_arith hc)]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

variable {K : Type*} [Field K]

def node (j : Fin 16) : K × K × K :=
  let (b,c,d) := columnPowers j
  (b,c,d)

def sampleColumns (K : Type*) [Field K] : Matrix (Fin 16) (Fin 16) K :=
  fun i j =>
    let (b,c,d) := node j
    let (u,v,w) := columnPowers i
    b^u*c^v*d^w

theorem monomVec_apply (b c d : K) (j : Fin 16) :
    monomVec b c d j = b^(columnPowers j).1*c^(columnPowers j).2.1*d^(columnPowers j).2.2 := by
  simp [monomVec,Fin.prod_univ_three,columnIndex,mul_assoc]

theorem eval_polyMatrix_row (lam : K) (y : ℕ → K) (i₁ i₂ i₃ a b c d : K) (i : Fin 19) :
    (((polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a)) *ᵥ monomVec b c d) i =
    rowFactor b c i * (runElim lam y i₁ i₂ i₃ a b c d).freeEq (rowNumber i) := by
  classical
  rw [← eval_polyRow, MvPolynomial.eval₂_eq']
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → K) k ^ e k
  change (∑ j, term (columnIndex j)) = ∑ e ∈ P.support, term e
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)]
  exact (Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term, MvPolynomial.notMem_support_iff.mp hₑ])).symm

def sampleColumn (lam : K) (y : ℕ → K) (i₁ i₂ i₃ a : K) (j : Fin 16) : Fin 19 → K :=
  let (b,c,d) := node j
  let eq := (runElim lam y i₁ i₂ i₃ a b c d).freeEq
  fun i => rowFactor b c i * eq (rowNumber i)

theorem sample_product (lam : K) (y : ℕ → K) (i₁ i₂ i₃ a : K) (rows : Fin 16 → Fin 19) :
    ((polyMatrix lam y i₁ i₂ i₃).submatrix rows id).map (Polynomial.eval a) * sampleColumns K =
      Matrix.of fun i j => sampleColumn lam y i₁ i₂ i₃ a j (rows i) := by
  funext i j
  have eq := eval_polyMatrix_row lam y i₁ i₂ i₃ a (node j).1 (node j).2.1 (node j).2.2 (rows i)
  simpa only [Matrix.of_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,sampleColumns,sampleColumn,
    monomVec_apply, Matrix.map_apply,Matrix.submatrix_apply,id_eq] using eq

def squareRows {p : ℕ} [NeZero p] (m : Matrix (Fin 16) (Fin 16) (ZMod p)) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun j => (m i j).val

theorem squareRows_spec {p : ℕ} [Fact p.Prime] (hp : p < 512)
    (M : Matrix (Fin 16) (Fin 16) (ZMod p)) :
    (detList p 16 (squareRows M) 1 : ZMod p) = M.det := by
  apply detList_eq_det hp
  intro i j
  simp only [entry,squareRows,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,ZMod.natCast_zmod_val]

theorem eval_minor_by_samples {p : ℕ} [Fact p.Prime] (hp : p < 512)
    (lam : ZMod p) (y : ℕ → ZMod p) (i₁ i₂ i₃ a : ZMod p) (ix : Fin 4) :
    (minorPoly lam y i₁ i₂ i₃ ix).eval a * (detList p 16 (squareRows (sampleColumns (ZMod p))) 1 : ZMod p) =
    (detList p 16 (squareRows (Matrix.of fun i j => sampleColumn lam y i₁ i₂ i₃ a j (minorRows ix i))) 1 : ZMod p) := by
  rw [squareRows_spec hp,squareRows_spec hp,← sample_product,Matrix.det_mul]
  congr 1
  exact (evalRingHom a).map_det _

end XiongBridge

namespace XiongBridge
open XiongElim Matrix

variable {R : Type*} [CommRing R]

def cached {T : Type*} (n : ℕ) (f : ℕ → T) : ℕ → T :=
  let vs := List.ofFn (fun j : Fin n => f j.val)
  fun i => vs[i]?.getD (f i)

theorem cached_eq {T : Type*} (n : ℕ) (f : ℕ → T) : cached n f = f := by
  funext i
  simp only [cached,List.getElem?_ofFn]
  split <;> rfl

def cachedFin {n : ℕ} {T : Type*} (f : Fin n → T) : Fin n → T :=
  let vs := List.ofFn f
  fun i => vs[i.val]'(by simpa only [vs,List.length_ofFn] using i.isLt)

theorem cachedFin_eq {n : ℕ} {T : Type*} (f : Fin n → T) : cachedFin f = f := by
  funext i
  simp only [cachedFin,List.getElem_ofFn]

def listStep (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → R) : ℕ → R :=
  let b := cached (q.hi+1) (q.base old)
  let rhs := cachedFin (fun j => -equation lam y b (q.rows j))
  let cof := adjEval (q.mat y)
  let x := cachedFin (fun k => q.inverse i₁ i₂ i₃ * (∑ j, cof k j * rhs j))
  cached (q.hi+1) (fun i => b i + q.correction x i)

theorem listStep_eq (q : Block) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (old : ℕ → R) :
    listStep q lam y i₁ i₂ i₃ old = q.step lam y i₁ i₂ i₃ old := by
  simp only [listStep,cached_eq,cachedFin_eq,adjEval_eq]
  rfl

def listElim (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) : ℕ → R :=
  let y := cached 71 y
  let v := schedule.foldl (fun old q => listStep q lam y i₁ i₂ i₃ old) (initial a b c d)
  equation lam y v

theorem listElim_eq (lam : R) (y : ℕ → R) (i₁ i₂ i₃ a b c d : R) :
    listElim lam y i₁ i₂ i₃ a b c d = (runElim lam y i₁ i₂ i₃ a b c d).freeEq := by
  simp only [listElim,cached_eq,listStep_eq,runElim_eq]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def fastInv {p : ℕ} (z : ZMod p) : ZMod p :=
  if z.val = 0 then 0 else (modInv p z.val : ℕ)

theorem fastInv_eq {p : ℕ} [Fact p.Prime] (hp : p < 512) (z : ZMod p) : fastInv z = z⁻¹ := by
  by_cases h : z.val = 0
  · have hz : z = 0 := by simpa [h] using (ZMod.natCast_zmod_val z).symm
    simp [fastInv,hz]
  · rw [fastInv,if_neg h]
    apply eq_inv_of_mul_eq_one_left
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
      modInv_mul_eq_one hp (a := z.val) (by rwa [Nat.mod_eq_of_lt (ZMod.val_lt z)])

def fastLam (c : CaseData) : ZMod c.p :=
  if 2*c.k0 = c.p-1 then 0 else
    -(2 : ZMod c.p)*((c.g : ZMod c.p)^(2*c.k0)-1)*fastInv (XiongBernoulli.voronoiSum c.p c.g (2*c.k0))

theorem fastLam_eq (c : CaseData) [Fact c.p.Prime] (hp : c.p < 512) :
    fastLam c = lambdaField c.p c.g c.k0 := by simp only [fastLam,lambdaField,fastInv_eq hp]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def sampleNorm (p : ℕ) [Fact p.Prime] := detList p 16 (squareRows (sampleColumns (ZMod p))) 1

end XiongBridge

namespace XiongBridge.QuickDet
open XiongDet

def combine (p c : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_ => []
  | n+1,a,b => ((a.headD 0 + (p - (c*b.headD 0%p)))%p) :: combine p c n a.tail b.tail

theorem at_combine (p c n : ℕ) (a b : List ℕ) (j : Fin n) :
    (combine p c n a b)[j.val]?.getD 0 =
      (a[j.val]?.getD 0 + (p - (c*b[j.val]?.getD 0%p)))%p := by
  induction n generalizing a b with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · cases a <;> cases b <;> rfl
    · simpa only [combine, Fin.val_succ,List.getElem?_cons_succ,List.getElem?_tail] using ih a.tail b.tail k

theorem length_combine (p c n : ℕ) (a b : List ℕ) : (combine p c n a b).length = n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp [combine,ih]

def next (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) : List (List ℕ) :=
  let pivot := rows[k]?.getD []
  List.ofFn fun i : Fin n =>
    let r := rows[if i.val<k then i.val else i.val+1]?.getD []
    combine p (r.headD 0*v%p) n r.tail pivot.tail

theorem head_eq (r : List ℕ) : r.headD 0 = r[0]?.getD 0 := by cases r <;> rfl

theorem next_eq (p n : ℕ) (rows : List (List ℕ)) (k v : ℕ) :
    next p n rows k v = elimRows p n rows k v := by
  unfold next elimRows
  apply congrArg List.ofFn
  funext i
  let r := rows[if i.val<k then i.val else i.val+1]?.getD []
  let t := rows[k]?.getD []
  let c := r.headD 0*v%p
  change combine p c n r.tail t.tail = _
  apply List.ext_getElem?
  intro j
  by_cases hj : j<n
  · have H := at_combine p c n r.tail t.tail ⟨j,hj⟩
    have hl : j < (combine p c n r.tail t.tail).length := by simpa only [length_combine] using hj
    rw [List.getElem?_eq_getElem hl] at H ⊢
    simpa only [elimRow,entry,List.getElem?_ofFn,dif_pos hj,Option.some.injEq,Option.getD_some,
      List.getElem?_tail,r,t,c,head_eq] using H
  · have hl : (combine p c n r.tail t.tail).length ≤ j := by simpa only [length_combine] using Nat.le_of_not_gt hj
    rw [List.getElem?_eq_none hl]
    simp only [elimRow,List.getElem?_ofFn,dif_neg hj]

def det (p : ℕ) : ℕ → List (List ℕ) → ℕ → ℕ
  | 0,_,acc => acc%p
  | n+1,rows,acc =>
    match findPivot p rows (n+1) with
    | none => 0
    | some k =>
      let a := entry rows k 0
      let sign := if k%2=0 then 1 else p-1
      det p n (next p n rows k (modInv p a)) (acc*sign*a%p)

theorem det_eq (p n : ℕ) (rows : List (List ℕ)) (acc : ℕ) : det p n rows acc = detList p n rows acc := by
  induction n generalizing rows acc with
  | zero => rfl
  | succ n ih =>
    rw [det,detList]
    cases findPivot p rows (n+1) with
    | none => rfl
    | some k => simp only [next_eq,ih]

end XiongBridge.QuickDet

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => if k=0 then [] else k%256 :: unpack n (k/256)

abbrev Grid := List (List ℕ)

def Grid.poly (g : Grid) (i : Fin 19) (j : Fin 16) := unpack 12 (entry g i j)

def Grid.eval (p : ℕ) (g : Grid) (x : ℕ) : Matrix (Fin 19) (Fin 16) (ZMod p) :=
  Matrix.of fun i j => (evalListMod p (Grid.poly g i j) x : ZMod p)

noncomputable def caseMatrix (c : CaseData) [Fact c.p.Prime] (x : ZMod c.p) :=
  let y := sigmaField (p := c.p) c.k0
  (polyMatrix (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹).map
    (Polynomial.eval x)

def Grid.detRows {n : ℕ} (p : ℕ) (g : Grid) (x : ℕ) (rows : Fin n → Fin 19) (cols : Fin n → Fin 16) :=
  QuickDet.det p n (List.ofFn fun i => List.ofFn fun j => evalListMod p (Grid.poly g (rows i) (cols j)) x) 1

theorem Grid.detRows_spec {n p : ℕ} [Fact p.Prime] (hp : p < 512) (g : Grid) (x : ℕ)
    (rows : Fin n → Fin 19) (cols : Fin n → Fin 16) :
    (Grid.detRows p g x rows cols : ZMod p) = ((Grid.eval p g x).submatrix rows cols).det := by
  rw [Grid.detRows,QuickDet.det_eq]
  apply detList_eq_det hp
  intro i j
  simp only [entry,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some]
  rfl

def Grid.detOK (c : CaseData) (g : Grid) (ix : Fin 4) (ds : List ℕ) :=
  (List.range (minorBound ix+1)).all (fun x => Grid.detRows c.p g x (minorRows ix) id == evalListMod c.p ds x)

theorem Grid.minor (c : CaseData) [Fact c.p.Prime] (g : Grid) (hG : ∀ x : ℕ,
    caseMatrix c (x : ZMod c.p) = Grid.eval c.p g x) (ix : Fin 4) (ds : List ℕ)
    (hbp : minorBound ix < c.p) (hp : c.p < 512) (hd : ds.length ≤ minorBound ix+1)
    (h : Grid.detOK c g ix ds) : caseMinor c ix = ofListMod c.p ds := by
  apply poly_eq_of_eval_range hbp
  · apply polyMatrix_minor_degree; simp [sigmaField]
  · exact ofListMod_degree _ _ _ hd
  · intro j
    have H := congrArg (fun t : ℕ => (t : ZMod c.p))
      (beq_iff_eq.mp (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)))
    rw [Grid.detRows_spec hp,← hG,evalListMod_spec] at H
    exact ((evalRingHom (j.val : ZMod c.p)).map_det _).trans H

end XiongBridge

namespace XiongBridge
open XiongElim Matrix
variable {R : Type*} [CommRing R]

private theorem unit_inverse (y : ℕ → R) (hy : y 1 = 1) (a b c : R) (i : ℕ) (hi : 0 < i) :
    (unitBlock i).inverse a b c * ((unitBlock i).mat y).det = 1 := by
  change 1 * _ = _
  rw [one_mul]
  exact (Matrix.det_fin_one ((unitBlock i).mat y)).trans (by simpa [unitBlock, Block.mat, kernelCoeff, hi] using hy)

private theorem skip_inverse (y : ℕ → R) (a b c : R) (i : ℕ) :
    (skipBlock i).inverse a b c * ((skipBlock i).mat y).det = 1 := by
  change 1 * Matrix.det (n := Fin 0) _ = 1
  rw [one_mul]
  exact Matrix.det_fin_zero

theorem runElim_finite (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ≤ 70, 1 < (splitPair n).2 → equation lam y b n = 0)
    (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    (∀ i ≤ 70, b i = e.bVal i) ∧ (∀ n ∈ freeIndices, e.freeEq n = 0) := by
  have t₀ : Agrees b (initial (b 2) (b 3) (b 4) (b 7)) 4 := by
    intro i hi
    rcases hi with hi | rfl
    · interval_cases i <;> simp [initial, h₀, h₁]
    · rfl
  have next (q : Block) (s : q.Shape) {old : ℕ → R} (h : Agrees b old q.lo)
      (u : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :=
    q.step_sound s lam y b old i₁ i₂ i₃ h hm he u
  have t1 := next (unitBlock 5) (by unfold Block.Shape; decide) t₀ (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t2 := next (skipBlock 7) (by unfold Block.Shape; decide) t1 (skip_inverse y i₁ i₂ i₃ _)
  have t3 := next (block1) (by unfold Block.Shape; decide) t2 (by change i₁ * (block1.mat y).det = 1; simpa only [detBlock1, detEval_eq] using hI₁)
  have t4 := next (block2) (by unfold Block.Shape; decide) t3 (by change i₂ * (block2.mat y).det = 1; simpa only [detBlock2, detEval_eq] using hI₂)
  have t5 := next (unitBlock 23) (by unfold Block.Shape; decide) t4 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t6 := next (unitBlock 25) (by unfold Block.Shape; decide) t5 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t7 := next (unitBlock 27) (by unfold Block.Shape; decide) t6 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t8 := next (unitBlock 29) (by unfold Block.Shape; decide) t7 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t9 := next (block3) (by unfold Block.Shape; decide) t8 (by change i₃ * (block3.mat y).det = 1; simpa only [detBlock3, detEval_eq] using hI₃)
  have t10 := next (skipBlock 35) (by unfold Block.Shape; decide) t9 (skip_inverse y i₁ i₂ i₃ _)
  have t11 := next (skipBlock 36) (by unfold Block.Shape; decide) t10 (skip_inverse y i₁ i₂ i₃ _)
  have t12 := next (unitBlock 37) (by unfold Block.Shape; decide) t11 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t13 := next (skipBlock 39) (by unfold Block.Shape; decide) t12 (skip_inverse y i₁ i₂ i₃ _)
  have t14 := next (skipBlock 40) (by unfold Block.Shape; decide) t13 (skip_inverse y i₁ i₂ i₃ _)
  have t15 := next (unitBlock 41) (by unfold Block.Shape; decide) t14 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t16 := next (unitBlock 43) (by unfold Block.Shape; decide) t15 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t17 := next (skipBlock 45) (by unfold Block.Shape; decide) t16 (skip_inverse y i₁ i₂ i₃ _)
  have t18 := next (skipBlock 46) (by unfold Block.Shape; decide) t17 (skip_inverse y i₁ i₂ i₃ _)
  have t19 := next (unitBlock 47) (by unfold Block.Shape; decide) t18 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t20 := next (unitBlock 49) (by unfold Block.Shape; decide) t19 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t21 := next (skipBlock 51) (by unfold Block.Shape; decide) t20 (skip_inverse y i₁ i₂ i₃ _)
  have t22 := next (skipBlock 52) (by unfold Block.Shape; decide) t21 (skip_inverse y i₁ i₂ i₃ _)
  have t23 := next (unitBlock 53) (by unfold Block.Shape; decide) t22 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t24 := next (skipBlock 55) (by unfold Block.Shape; decide) t23 (skip_inverse y i₁ i₂ i₃ _)
  have t25 := next (skipBlock 56) (by unfold Block.Shape; decide) t24 (skip_inverse y i₁ i₂ i₃ _)
  have t26 := next (skipBlock 57) (by unfold Block.Shape; decide) t25 (skip_inverse y i₁ i₂ i₃ _)
  have t27 := next (skipBlock 58) (by unfold Block.Shape; decide) t26 (skip_inverse y i₁ i₂ i₃ _)
  have t28 := next (unitBlock 59) (by unfold Block.Shape; decide) t27 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t29 := next (unitBlock 61) (by unfold Block.Shape; decide) t28 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t30 := next (skipBlock 63) (by unfold Block.Shape; decide) t29 (skip_inverse y i₁ i₂ i₃ _)
  have t31 := next (unitBlock 64) (by unfold Block.Shape; decide) t30 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t32 := next (skipBlock 66) (by unfold Block.Shape; decide) t31 (skip_inverse y i₁ i₂ i₃ _)
  have t33 := next (unitBlock 67) (by unfold Block.Shape; decide) t32 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t34 := next (skipBlock 69) (by unfold Block.Shape; decide) t33 (skip_inverse y i₁ i₂ i₃ _)
  have t35 := next (skipBlock 70) (by unfold Block.Shape; decide) t34 (skip_inverse y i₁ i₂ i₃ _)
  let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
  have hv : Agrees b e.bVal 70 := by
    simp only [e, runElim_eq]
    exact t35
  constructor
  · exact fun i hi => (hv i (Or.inl hi)).symm
  · intro n hn
    have checks : ∀ n ∈ freeIndices, n ≤ 70 ∧ 1 < (splitPair n).2 := by decide
    obtain ⟨hₙ,hs⟩ := checks n hn
    obtain ⟨hp,hq,hmul,_⟩ := splitPair_spec n hₙ hs
    have hp' : (splitPair n).1 ≤ 70 := le_trans (Nat.le_mul_of_pos_right _ hq) (hmul.le.trans hₙ)
    have hq' : (splitPair n).2 ≤ 70 := le_trans (Nat.le_mul_of_pos_left _ hp) (hmul.le.trans hₙ)
    have hc (i) (hi : i ≤ 70) : convolution y e.bVal i = convolution y b i :=
      conv_congr y (fun t ht => hv t (Or.inl (by omega)))
    change e.freeEq n = 0
    rw [show e.freeEq = equation lam y e.bVal from runElim_freeEq ..]
    simp only [equation, hc n hₙ, hc _ hp', hc _ hq', hv _ (Or.inl hp'), hv _ (Or.inl hq')]
    exact he n hₙ hs

def RefEq (lam : ℤ) (k : ℕ) (v : List ℤ) : Prop :=
  let b := fun i : ℕ => v[i]?.getD 0
  b 0 = 0 ∧ b 1 = 1 ∧ ∀ n : Fin 71, 1 < (splitPair n).2 →
    b n = b (splitPair n).1 * b (splitPair n).2 ∧
    equation lam (fun i => (ArithmeticFunction.sigma (2*k-1) i : ℤ)) b n = 0

theorem ref_free {lam : ℤ} {k : ℕ} {v : List ℤ} (h : RefEq lam k v)
    (i₁ i₂ i₃ : R)
    (h1 : i₁ * detBlock1 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1)
    (h2 : i₂ * detBlock2 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1)
    (h3 : i₃ * detBlock3 (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) = 1) :
    let b := fun i : ℕ => (v[i]?.getD 0 : ℤ)
    ∀ n ∈ freeIndices, (runElim (lam : R) (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) i₁ i₂ i₃
      (b 2 : R) (b 3 : R) (b 4 : R) (b 7 : R)).freeEq n = 0 := by
  let b := fun i : ℕ => (v[i]?.getD 0 : ℤ)
  let y := fun i => (ArithmeticFunction.sigma (2*k-1) i : ℤ)
  obtain ⟨h0,hb,H⟩ := h
  have E (n) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) := H ⟨n,by omega⟩ hs
  have he (n) (hn : n ≤ 70) (hs : 1 < (splitPair n).2) :
      equation (lam : R) (fun i => (ArithmeticFunction.sigma (2*k-1) i : R)) (fun i => (b i : R)) n = 0 := by
    have H' := congrArg (Int.castRingHom R) (E n hn hs).2
    simpa only [map_zero,map_equation,Function.comp_def,Int.coe_castRingHom,Int.cast_natCast,y,b] using H'
  apply (runElim_finite (lam : R) _ (fun i => (b i : R)) i₁ i₂ i₃ ?_ ?_ ?_ he (by simp) h1 h2 h3).2
  · rw [show b 0 = 0 from h0,Int.cast_zero]
  · rw [show b 1 = 1 from hb,Int.cast_one]
  · intro n hn hs
    exact_mod_cast congrArg (Int.castRingHom R) (E n hn hs).1

end XiongBridge

namespace XiongBridge

def refSeq0 : List ℤ := [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840, -52843168, -196706304, 134722224, 165742416, -80873520, 167282496, -182213314, -255874080, -145589976, 408038400, 308120442, 101267712, -17125708, -786948864, -548895690, -447438528, 2687348496, 248758272, -1696965207, 611981400, -1740295368, 850430336, -1596055698, 1758697920, 2582175960, -1414533120, 2686677840, -3081759120, -5189203740, -1791659520, 6956478662, 1268236032, 1902838392, 2699296768, -2790474540, -3233333376, -15481826884, 10165534848, 4698104544, 1940964480]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_1_0 : RefEq (-24) 1 refSeq0 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_0 : RefEq (240) 2 refSeq0 := by unfold RefEq; decide

def refSeq1 : List ℤ := [0, 1, 216, -3348, 13888, 52110, -723168, 2822456, -4078080, -3139803, 11255760, 20586852, -46497024, -190073338, 609650496, -174464280, -1335947264, 1646527986, -678197448, 1563257180, 723703680, -9449582688, 4446760032, 9451116072, 13653411840, -27802126025, -41055841008, 58552201080, 39198268928, -36902568330, -37684284480, 71588483552, -154934083584, -68924780496, 355650044976, 147078182160, -43605584064, -1033652081554, 337663550880, 636365535624, -212508748800, 1641974018202, -2041109860608, -492403109308, 285910200576, -163615134330, 2041441071552, -3410684952624, 4472751439872, 3218696361993, -6005259221400, -5512575697128, -2639738518144, 6797151655902, 12647275433280, 1072780857720, -11510201364480, -5233785038640, -7970954759280, 9858856815540, -2422959920640, 4931842626902, 15463112447232, -8861955816168, 10310557892608, -9904721643180, -14887752587136, -28837826625364, 22866980669568, -31642336609056, 31768887346560]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_1 : RefEq (240) 2 refSeq1 := by unfold RefEq; decide

def refSeq2 : List ℤ := [0, 1, -528, -4284, 147712, -1025850, 2261952, 3225992, -8785920, -110787507, 541648800, -753618228, -632798208, 2541064526, -1703323776, 4394741400, -14721941504, -5429742318, 58495803696, 1487499860, -151530355200, -13820149728, 397910424384, -317091823464, 37638881280, 289428769375, -1341682069728, 1027850138280, 476517730304, 2433410602590, -2320423459200, -8849722053088, 8924773220352, 3228500488752, 2866903943904, -3309383893200, -16364644233984, 12691652946662, -785399926080, -10885920429384, 9013036032000, 48864151002282, 7297039056384, -91019974317844, -111318455694336, 113651364055950, 167424482788992, -49304994276048, 63068797403136, -222223489603143, -152818390230000, 23261016090312, 375345723264512, 22940453195766, -542704873011840, 773099259193800, -28343307632640, -6372449400240, -1284840798167520, 32695090729980, 649156041676800, -1308285854869378, 4672653244030464, -357399611281944, -2782645943533568, -2606751043997100, -1704648258061056, 5196143861984132, -802038097276416, 1358421371719776, 1747354695609600]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_2 : RefEq (240) 2 refSeq2 := by unfold RefEq; decide

def refSeq3 : List ℤ := [0, 1, -288, -128844, -2014208, 21640950, 37107072, -768078808, 1184071680, 6140423133, -6232593600, -94724929188, 259518615552, -80621789794, 221206696704, -2788306561800, 3883087691776, 3052282930002, -1768441862304, -7920788351740, -43589374617600, 98962345937952, 27280779606144, -73845437470344, -152560531537920, -8506441300625, 23219075460672, 556597069939080, 1547070479704064, -4253031736469010, 803032289798400, 1900541176310432, -3601507547086848, 12204738776298672, -879057483840576, -16621955079987600, -12368089397873664, 22191429912035222, 2281187045301120, 10387633884218136, 25624436023296000, -20622803144546358, -28501155630130176, -193605854685795844, 190795710169903104, 132884590000096350, 21267485991459072, 146960504315611632, -500312550559186944, 31399191215416857, 2449855094580000, -393268341833177688, 162389053977393152, 2038267110310687206, -160299956142455040, -2049937456311048600, -909460364560957440, 1020546054391588560, 1224873140103074880, -5975882742742352820, 5616229383230054400, 6190617154478149262, -547355858777404416, -4716328880610265464, -7106190945422409728, -1744732121842464300, -3514964767574017536, 16961315295446680052, -6147932695873468416, 9514541545429002336, 4787123063036428800]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_3 : RefEq (240) 2 refSeq3 := by unfold RefEq; decide

def refSeq4 : List ℤ := [0, 1, -8, 12, 64, -210, -96, 1016, -512, -2043, 1680, 1092, 768, 1382, -8128, -2520, 4096, 14706, 16344, -39940, -13440, 12192, -8736, 68712, -6144, -34025, -11056, -50760, 65024, -102570, 20160, 227552, -32768, 13104, -117648, -213360, -130752, 160526, 319520, 16584, 107520, 10842, -97536, -630748, 69888, 429030, -549696, 472656, 49152, 208713, 272200, 176472, 88448, -1494018, 406080, -229320, -520192, -479280, 820560, 2640660, -161280, 827702, -1820416, -2075688, 262144, -290220, -104832, -126004, 941184, 824544, 1706880]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_4 : RefEq (240) 2 refSeq4 := by unfold RefEq; decide

def refSeq5 : List ℤ := [0, 1, 18, 84, 292, 630, 1512, 2408, 4680, 6813, 11340, 14652, 24528, 28574, 43344, 52920, 74896, 83538, 122634, 130340, 183960, 202272, 263736, 279864, 393120, 393775, 514332, 551880, 703136, 707310, 952560, 923552, 1198368, 1230768, 1503684, 1517040, 1989396, 1874198, 2346120, 2400216, 2948400, 2825802, 3640896, 3418844, 4278384, 4292190, 5037552, 4879728, 6291264, 5781657, 7087950, 7017192, 8343608, 7890534, 9933840, 9230760, 11269440, 10948560, 12731580, 12117420, 15452640, 13845902, 16623936, 16405704, 19173952, 18001620, 22153824, 20151188, 24393096, 23508576, 27306720]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_2_5 : RefEq (240) 2 refSeq5 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_3_0 : RefEq (-504) 3 refSeq0 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_3_1 : RefEq (-504) 3 refSeq1 := by unfold RefEq; decide

def refSeq6 : List ℤ := [0, 1, 456, 50652, -316352, -2377410, 23097312, -16917544, -383331840, 1403363637, -1084098960, -16212108, -16023861504, 50421615062, -7714400064, -120420571320, -8939761664, 225070099506, 639933818472, -1710278572660, 752098408320, -856907438688, -7392721248, 14036534788872, -19416524359680, -13421408020025, 22992256468272, 12212307114840, 5351898879488, 1137835269510, -54911780521920, -104626880141728, 196899752411136, -821175694416, 102631965374736, 40219938281040, -443956893292224, -169392327370594, -779887029132960, 2553955646120424, 911336949734400, -3309984750560838, -390749792041728, 1127913532193492, 5128732790016, -3336370744240170, 6400659863725632, 3498693987674256, -452816807804928, -11112691890381207, -6120162057131400, 11400250680177912, -15950978768093824, 29956294112980302, 5568812044367040, 38542827680280, 6485033269800960, -86629030262374320, 518852882896560, 58391397642732420, 38095288578224640, 23373685132672742, -47709857344627968, -23741466076947528, 94473296862773248, -119872851864549420, -374456116653696, -205102524257382244, -71201376118922112, 710978560125944544, 18340291856154240]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_3_2 : RefEq (-504) 3 refSeq6 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_4_0 : RefEq (480) 4 refSeq0 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_4_1 : RefEq (480) 4 refSeq2 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_5_0 : RefEq (-264) 5 refSeq0 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_5_1 : RefEq (-264) 5 refSeq1 := by unfold RefEq; decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem refEq_7_0 : RefEq (-24) 7 refSeq0 := by unfold RefEq; decide

end XiongBridge

namespace XiongBridge
open XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def universalFree (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R) (n : ℕ) :
    MvPolynomial (Fin 4) R :=
  (runElim (MvPolynomial.C lam) (MvPolynomial.C ∘ y) (MvPolynomial.C i₁) (MvPolynomial.C i₂)
    (MvPolynomial.C i₃) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).freeEq n

theorem universalFree_eval (φ : R →+* S) (lam : R) (y : ℕ → R) (i₁ i₂ i₃ : R)
    (v : Fin 4 → S) (n : ℕ) :
    MvPolynomial.eval v ((universalFree lam y i₁ i₂ i₃ n).map φ) =
    (runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (v 0) (v 1) (v 2) (v 3)).freeEq n := by
  let ψ := (MvPolynomial.eval v).comp (MvPolynomial.map φ)
  have he := congrFun (map_runElim ψ (MvPolynomial.C lam) (MvPolynomial.C ∘ y)
    (MvPolynomial.C i₁) (MvPolynomial.C i₂) (MvPolynomial.C i₃)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)).2 n
  simpa [ψ,universalFree,Function.comp_def] using he

theorem extract_free (lam : S) (y : ℕ → S) (i₁ i₂ i₃ a b c d : S)
    (h : (polyMatrix lam y i₁ i₂ i₃).map (Polynomial.eval a) *ᵥ monomVec b c d = 0)
    (n : ℕ) (hn : n ∈ freeIndices) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = 0 := by
  classical
  have H : ∀ n ∈ freeIndices, ∃ i : Fin 19, rowNumber i = n ∧ i ≠ 1 ∧ i ≠ 2 := by decide
  obtain ⟨i,rfl,hi,hj⟩ := H n hn
  have he := congrFun h i
  have hv := eval_polyRow lam y i₁ i₂ i₃ a b c d i
  rw [rowFactor,if_neg hi,if_neg hj,one_mul] at hv
  rw [← hv,MvPolynomial.eval₂_eq']
  let P := polyRow lam y i₁ i₂ i₃ i
  let term := fun e => (P.coeff e).eval a * ∏ k, (![b,c,d] : Fin 3 → S) k ^ e k
  change (∑ e ∈ P.support,term e) = 0
  change (∑ j,term (columnIndex j)) = 0 at he
  rw [← Finset.sum_image (g := columnIndex) (f := term) (fun _ _ _ _ h => columnIndex_injective h)] at he
  rw [← he]
  exact Finset.sum_subset (polyRow_support lam y i₁ i₂ i₃ i) (fun e _ hₑ => by
    change e ∉ P.support at hₑ
    simp [term,MvPolynomial.notMem_support_iff.mp hₑ])

theorem monomVec_coords (b c d : R) :
    monomVec b c d 7 = b ∧ monomVec b c d 3 = c ∧ monomVec b c d 1 = d := by
  simp [monomVec,Fin.prod_univ_three,columnIndex,columnPowers]

variable {p : ℕ} [Fact p.Prime]

theorem lift_free (lam : pIntSubring p) (y : ℕ → pIntSubring p) (i₁ i₂ i₃ : pIntSubring p)
    (b : ℕ → ℂ) (F : Polynomial ℤ) (hf : FactorsAt p (b 2) F)
    (a₀ b₀ c₀ d₀ : ZMod p) (rows : Fin 15 → Fin 19)
    (A : ∀ e : ℕ, 1 ≤ e → ZMod (p^e))
    (hA : ∀ e he, ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (A e he) = a₀)
    (hr : ∀ e he, (F.map (Int.castRingHom (ZMod (p^e)))).eval (A e he) = 0)
    (hM : let M := polyMatrix lam y i₁ i₂ i₃
          M.map (atPoint (toComplex p) (b 2)) *ᵥ monomVec (b 3) (b 4) (b 7) = 0)
    (hrk : (((polyMatrix lam y i₁ i₂ i₃).submatrix rows Fin.succ).map (atPoint (toZMod p) a₀)).det ≠ 0)
    (h0 : (polyMatrix lam y i₁ i₂ i₃).map (atPoint (toZMod p) a₀) *ᵥ monomVec b₀ c₀ d₀ = 0)
    (e : ℕ) (he : 1 ≤ e) :
    ∃ B C D : ZMod (p^e), let f := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
      f B = b₀ ∧ f C = c₀ ∧ f D = d₀ ∧
      ∀ n ∈ freeIndices, let φ := toZModPow p e
        (runElim (φ lam) (φ ∘ y) (φ i₁) (φ i₂) (φ i₃) (A e he) B C D).freeEq n = 0 := by
  let M := polyMatrix lam y i₁ i₂ i₃
  let v := monomVec (b 3) (b 4) (b 7)
  obtain ⟨L,T,_,_,_,_,H⟩ := cramer_lift_solution p M (b 2) v (monomVec_zero ..) hM F
    (fun P hP e _ => hf.reduce p hP (toZModPow p e)) a₀ A hA hr rows hrk
  obtain ⟨_,lift,base⟩ := H e he
  let u : Fin 16 → ZMod (p^e) := Fin.cons (1 : ZMod (p^e)) (fun j => atPoint (toZModPow p e) (A e he) (T j) *
    (atPoint (toZModPow p e) (A e he) L)⁻¹)
  have H₀ := base (monomVec b₀ c₀ d₀) (monomVec_zero ..) h0
  obtain ⟨hb,hc,hd⟩ := monomVec_coords b₀ c₀ d₀
  refine ⟨u 7,u 3,u 1,(H₀ 7).trans hb,(H₀ 3).trans hc,(H₀ 1).trans hd,?_⟩
  intro n hn
  apply (universalFree_eval (toZModPow p e) lam y i₁ i₂ i₃ ![A e he,u 7,u 3,u 1] n).symm.trans
  apply lift (6 : Fin 15) 2 0
  rw [universalFree_eval]
  obtain ⟨hb',hc',hd'⟩ := monomVec_coords (b 3) (b 4) (b 7)
  change (runElim _ _ _ _ _ (b 2) (v 7) (v 3) (v 1)).freeEq n = 0
  rw [show v 7 = _ from hb',show v 3 = _ from hc',show v 1 = _ from hd']
  apply extract_free _ _ _ _ _ _ _ _ _ _ n hn
  rw [← map_polyMatrix]
  exact hM

end XiongBridge

namespace XiongBridge
open XiongElim Matrix
variable {R : Type*} [CommRing R] {y z : ℕ → R}

def clip (y : ℕ → R) (n : ℕ) := if n ≤ 70 then y n else 0

theorem conv_y_congr (hy : ∀ i ≤ 70, y i = z i) (b : ℕ → R) (n : ℕ) (hn : n ≤ 70) :
    convolution y b n = convolution z b n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hy _ ((Nat.sub_le ..).trans hn)]

theorem eq_y_congr (hy : ∀ i ≤ 70, y i = z i) (lam : R) (b : ℕ → R) (n : ℕ) (hn : n ≤ 70) :
    equation lam y b n = equation lam z b n := by
  have H : ∀ i : Fin 71, (splitPair i).1 ≤ 70 ∧ (splitPair i).2 ≤ 70 := by decide
  obtain ⟨hl,hr⟩ := H ⟨n,by omega⟩
  simp only [equation,conv_y_congr hy b n hn,conv_y_congr hy b _ hl,conv_y_congr hy b _ hr]

theorem mat_y_congr (hy : ∀ i ≤ 70, y i = z i) (q : Block) (hq : ∀ j, q.rows j ≤ 70) :
    q.mat y = q.mat z := by
  funext i j
  simp [Block.mat,kernelCoeff,hy _ ((Nat.sub_le ..).trans (hq i))]

theorem run_y_congr (hy : ∀ i ≤ 70, y i = z i) (lam i₁ i₂ i₃ a b c d : R) (n : ℕ) (hn : n ≤ 70) :
    (runElim lam y i₁ i₂ i₃ a b c d).freeEq n = (runElim lam z i₁ i₂ i₃ a b c d).freeEq n := by
  have H : ∀ q ∈ schedule, ∀ j, q.rows j ≤ 70 := by decide
  have hs (q : Block) (hq : q ∈ schedule) (old : ℕ → R) :
      q.step lam y i₁ i₂ i₃ old = q.step lam z i₁ i₂ i₃ old := by
    have eq (j : Fin q.size) := eq_y_congr hy lam (q.base old) _ (H q hq j)
    have sol : q.solve lam y i₁ i₂ i₃ old = q.solve lam z i₁ i₂ i₃ old := by
      unfold Block.solve
      simp only [eq,mat_y_congr hy q (H q hq)]
    simp only [Block.step,sol]
  have fold (l : List Block) (hl : ∀ q ∈ l, q ∈ schedule) (old : ℕ → R) :
      l.foldl (fun u q => q.step lam y i₁ i₂ i₃ u) old =
      l.foldl (fun u q => q.step lam z i₁ i₂ i₃ u) old := by
    induction l generalizing old with
    | nil => rfl
    | cons q l ih => simp only [List.foldl_cons,hs q (hl q (by simp)),ih (fun u hu => hl u (by simp [hu]))]
  simp only [runElim_eq,fold schedule (fun _ h => h),eq_y_congr hy lam _ n hn]

end XiongBridge

namespace XiongBridge
open XiongDet XiongElim Matrix

abbrev Tangent (p : ℕ) := TrivSqZeroExt (ZMod p) (Fin 6 → ZMod p)

def tangentValue {p : ℕ} (u : Tangent p) (w : Fin 6 → ZMod p) := dotProduct u.snd w

def TaylorRel (p μ : ℕ) (w : Fin 6 → ZMod p) (x x₀ : ZMod (p^(μ+1))) (u : Tangent p) : Prop :=
  u.fst = reduceMod p μ x₀ ∧ HasDerivMod p μ x x₀ (tangentValue u w)

variable {p μ : ℕ} {w : Fin 6 → ZMod p}

theorem TaylorRel.zero : TaylorRel p μ w 0 0 0 := by
  simp only [TaylorRel,tangentValue,TrivSqZeroExt.fst_zero, map_zero,TrivSqZeroExt.snd_zero,
    zero_dotProduct,true_and]
  exact HasDerivMod.const _

theorem TaylorRel.one : TaylorRel p μ w 1 1 1 := by
  simp only [TaylorRel,tangentValue,TrivSqZeroExt.fst_one, map_one,TrivSqZeroExt.snd_one,
    zero_dotProduct,true_and]
  exact HasDerivMod.const _

variable {x x₀ y y₀ : ZMod (p^(μ+1))} {u v : Tangent p}

theorem TaylorRel.add (hu : TaylorRel p μ w x x₀ u) (hv : TaylorRel p μ w y y₀ v) :
    TaylorRel p μ w (x+y) (x₀+y₀) (u+v) := by
  exact ⟨by simp [hu.1,hv.1],by simpa [tangentValue,add_dotProduct] using hu.2.add hv.2⟩

theorem TaylorRel.neg (hu : TaylorRel p μ w x x₀ u) : TaylorRel p μ w (-x) (-x₀) (-u) := by
  exact ⟨by simp [hu.1],by simpa [tangentValue,neg_dotProduct] using hu.2.neg⟩

theorem tangentValue_mul (u v : Tangent p) (w : Fin 6 → ZMod p) :
    tangentValue (u*v) w = tangentValue u w * v.fst + u.fst * tangentValue v w := by
  simp [tangentValue,TrivSqZeroExt.snd_mul,add_dotProduct,smul_dotProduct,smul_eq_mul,
    mul_comm,add_comm]

theorem TaylorRel.mul (hm : 1 ≤ μ) (hu : TaylorRel p μ w x x₀ u) (hv : TaylorRel p μ w y y₀ v) :
    TaylorRel p μ w (x*y) (x₀*y₀) (u*v) := by
  exact ⟨by simp [hu.1,hv.1],by simpa only [tangentValue_mul,hu.1,hv.1] using hu.2.mul hm hv.2⟩

def tInv (z : Tangent p) (a : ZMod p) : Tangent p :=
  ⟨a, fun j => -z.snd j * a * a⟩

theorem TaylorRel.inv [Fact p.Prime] (hm : 1 ≤ μ) (hu : TaylorRel p μ w x x₀ u)
    (hn : u.fst ≠ 0) : TaylorRel p μ w x⁻¹ x₀⁻¹ (tInv u u.fst⁻¹) := by
  have hn' : reduceMod p μ x₀ ≠ 0 := hu.1 ▸ hn
  have hh := hu.2.inv hm hn'
  have hu₀ : IsUnit x₀ := by
    have huval := ZMod.natCast_zmod_val x₀
    rw [← huval] at hn' ⊢
    rw [map_natCast] at hn'
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
      (mt (ZMod.natCast_eq_zero_iff _ _).mpr hn')
  constructor
  · change u.fst⁻¹ = _
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,hu.1,← map_mul,ZMod.mul_inv_of_unit _ hu₀,map_one]
  · have H : tangentValue (tInv u u.fst⁻¹) w = -tangentValue u w * u.fst⁻¹ * u.fst⁻¹ := by
      change (∑ i, (-u.snd i * u.fst⁻¹ * u.fst⁻¹) * w i) = -(∑ i, u.snd i*w i)*u.fst⁻¹*u.fst⁻¹
      rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rwa [H,hu.1]

def taylorSubring (p μ : ℕ) (hm : 1 ≤ μ) (w : Fin 6 → ZMod p) :
    Subring (ZMod (p^(μ+1)) × ZMod (p^(μ+1)) × Tangent p) where
  carrier := {t | TaylorRel p μ w t.1 t.2.1 t.2.2}
  zero_mem' := TaylorRel.zero
  one_mem' := TaylorRel.one
  neg_mem' := TaylorRel.neg
  add_mem' := TaylorRel.add
  mul_mem' := TaylorRel.mul hm

def freeAt {A : Type*} [CommRing A] (a : Fin 8 → A) (y : ℕ → A) (n : ℕ) :=
  (runElim (a 0) y (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)).freeEq n

theorem map_freeAt {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : Fin 8 → A) (y : ℕ → A) (n : ℕ) :
    φ (freeAt a y n) = freeAt (φ ∘ a) (φ ∘ y) n :=
  congrFun (map_runElim φ (a 0) y (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)).2 n

theorem map_freeAt_of {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : Fin 8 → A) (y : ℕ → A) (b : Fin 8 → B) (z : ℕ → B) (n : ℕ)
    (ha : φ ∘ a = b) (hy : φ ∘ y = z) : φ (freeAt a y n) = freeAt b z n := by
  rw [map_freeAt,ha,hy]

theorem TaylorRel.congr {x' y' : ZMod (p^(μ+1))} {v' : Tangent p}
    (h : TaylorRel p μ w x y u) (hx : x = x') (hy : y = y') (hu : u = v') :
    TaylorRel p μ w x' y' v' := hx ▸ hy ▸ hu ▸ h

theorem freeAt_relation {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : A →+* C) (l : A →+* D) (P : B → C → D → Prop)
    (h : ∀ t, P (f t) (g t) (l t)) (X : Fin 8 → A) (Y : ℕ → A) (n : ℕ) :
    P (freeAt (f ∘ X) (f ∘ Y) n) (freeAt (g ∘ X) (g ∘ Y) n) (freeAt (l ∘ X) (l ∘ Y) n) := by
  rw [← map_freeAt,← map_freeAt,← map_freeAt]
  exact h _

theorem TaylorRel.run (hm : 1 ≤ μ)
    (a b : Fin 8 → ZMod (p^(μ+1))) (d : Fin 8 → Tangent p)
    (y z : ℕ → ZMod (p^(μ+1))) (dy : ℕ → Tangent p)
    (h : ∀ i, TaylorRel p μ w (a i) (b i) (d i))
    (hy : ∀ i, TaylorRel p μ w (y i) (z i) (dy i)) (n : ℕ) :
    TaylorRel p μ w (freeAt a y n) (freeAt b z n) (freeAt d dy n) := by
  let S := taylorSubring p μ hm w
  let X (i) : S := ⟨(a i,b i,d i),h i⟩
  let Y (i) : S := ⟨(y i,z i,dy i),hy i⟩
  let f := (RingHom.fst _ _).comp S.subtype
  let g := (RingHom.fst _ _).comp ((RingHom.snd _ _).comp S.subtype)
  let l := (RingHom.snd _ _).comp ((RingHom.snd _ _).comp S.subtype)
  have H (t : S) : TaylorRel p μ w (f t) (g t) (l t) := t.2
  have E := freeAt_relation f g l (TaylorRel p μ w) H X Y n
  have fa : f ∘ X = a := rfl
  have ga : g ∘ X = b := rfl
  have la : l ∘ X = d := rfl
  have fy : f ∘ Y = y := rfl
  have gy : g ∘ Y = z := rfl
  have ly : l ∘ Y = dy := rfl
  simpa only [fa,ga,la,fy,gy,ly] using E

end XiongBridge

namespace XiongBridge
open XiongDet XiongBernoulli XiongElim XiongTransfer Matrix

def jet {p : ℕ} (a : ZMod p) (j : Fin 6) (s : ZMod p) : Tangent p :=
  ⟨a, Pi.single j s⟩

theorem jet_apply {p : ℕ} (a : ZMod p) (j : Fin 6) (s : ZMod p) (w : Fin 6 → ZMod p) :
    tangentValue (jet a j s) w = s * w j := by
  simp [tangentValue,jet, dotProduct,Pi.single_apply,ite_mul]

def derivativeSigma (k i : ℕ) : ℤ :=
  ((ArithmeticFunction.sigma (2*k-1+70) i : ℤ) - ArithmeticFunction.sigma (2*k-1) i)/71

def refSigma (k : ℕ) (i : ℕ) : Tangent 71 :=
  if i ≤ 70 then jet (sigmaField k i) 5 (derivativeSigma k i : ZMod 71) else 0

def lambdaJet (k : ℤ) : Tangent 71 := jet (k : ZMod 71) 4 1

def refInputs (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) : Fin 8 → Tangent 71 :=
  let y := refSigma k
  let inv := fun z : Tangent 71 => tInv z (fastInv z.fst)
  ![lambdaJet lam, inv (detBlock1 y), inv (detBlock2 y), inv (detBlock3 y),
    jet (pt 0) 0 1, jet (pt 1) 1 1, jet (pt 2) 2 1, jet (pt 3) 3 1]

def jacRows : Fin 6 → ℕ := ![21,35,36,39,40,45]

noncomputable def jacMatrix (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) : Matrix (Fin 6) (Fin 6) (ZMod 71) :=
  Matrix.of fun i => (freeAt (refInputs k lam pt) (refSigma k) (jacRows i)).snd

def jacDet (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) :=
  let v := refInputs k lam pt
  let r := listElim (v 0) (refSigma k) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  detList 71 6 (List.ofFn (fun i => List.ofFn (fun j : Fin 6 => ((r (jacRows i)).snd j).val))) 1

theorem jacDet_spec (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) :
    (jacDet k lam pt : ZMod 71) = (jacMatrix k lam pt).det := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  apply detList_eq_det (by decide)
  intro i j
  simp only [entry,List.getElem?_ofFn,i.isLt,j.isLt,dif_pos,Option.getD_some,ZMod.natCast_zmod_val,
    listElim_eq,jacMatrix,Matrix.of_apply,freeAt]

theorem TaylorRel.det {μ : ℕ} (hm : 1 ≤ μ) (w : Fin 6 → ZMod 71)
    (y z : ℕ → ZMod (71^(μ+1))) (dy : ℕ → Tangent 71)
    (hy : ∀ i, TaylorRel 71 μ w (y i) (z i) (dy i)) (q : Block) :
    TaylorRel 71 μ w (detEval (q.mat y)) (detEval (q.mat z)) (detEval (q.mat dy)) := by
  let S := taylorSubring 71 μ hm w
  let Y (i) : S := ⟨(y i,z i,dy i),hy i⟩
  let f := (RingHom.fst _ _).comp S.subtype
  let g := (RingHom.fst _ _).comp ((RingHom.snd _ _).comp S.subtype)
  let l := (RingHom.snd _ _).comp ((RingHom.snd _ _).comp S.subtype)
  have H (r : S) : TaylorRel 71 μ w (f r) (g r) (l r) := r.2
  have E := H (detEval (q.mat Y))
  rw [map_block_det,map_block_det,map_block_det] at E
  exact E

theorem sigma_rel {k t μ : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hμ : μ ≤ 1+padicValNat 71 t) {w : Fin 6 → ZMod 71}
    (dz : HasDerivMod 71 μ ((71 : ZMod (71^(μ+1)))*t) 0 (w 5)) (i : ℕ) :
    TaylorRel 71 μ w
      (clip (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(μ+1)))) i)
      (clip (fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^(μ+1)))) i)
      (refSigma k i) := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  by_cases hi : i ≤ 70
  · simp only [clip,refSigma,if_pos hi]
    constructor
    · simp [jet,sigmaField]
    · rw [jet_apply]
      obtain ⟨d,hd,hd'⟩ := dz
      refine ⟨derivativeSigma k i * d,by simp [hd],?_⟩
      have h := sigma_perturbation (p := 71) (by decide) (by omega : i < 71) hk ht
      let f := ZMod.castHom (pow_dvd_pow 71 (Nat.add_le_add_right hμ 1)) (ZMod (71^(μ+1)))
      have H := congrArg f h
      change f (((ArithmeticFunction.sigma (2*(k+35*t)-1) i : ℤ) - ArithmeticFunction.sigma (2*k-1) i : ℤ) : ZMod _) =
        f ((71 * (t : ZMod _)) * (derivativeSigma k i : ZMod _)) at H
      simp only [Int.cast_sub,Int.cast_natCast,map_sub,map_natCast,map_mul,map_ofNat,map_intCast] at H
      rw [zero_add] at hd'
      rw [hd'] at H
      push_cast at H ⊢
      linear_combination H
  · simpa only [clip,refSigma,if_neg hi] using (TaylorRel.zero (p := 71) (μ := μ) (w := w))

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim Matrix

structure Reference where
  seq : List ℤ
  rows : Fin 15 → Fin 19

def Reference.pt (r : Reference) : Fin 4 → ℤ :=
  ![r.seq[2]?.getD 0,r.seq[3]?.getD 0,r.seq[4]?.getD 0,r.seq[7]?.getD 0]

def Reference.valid (r : Reference) (k : ℕ) (lam : ℤ) (g : Grid) : Prop :=
  RefEq lam k r.seq ∧ (jacDet k lam r.pt : ZMod 71) ≠ 0 ∧
  (Grid.detRows 71 g (r.pt 0 : ZMod 71).val r.rows Fin.succ : ZMod 71) ≠ 0

def CaseData.at71 (c : CaseData) : CaseData := {c with p := 71}

theorem inv_from_one {R : Type*} [Field R] {a b : R} (h : a*b = 1) : a = b⁻¹ :=
  eq_inv_of_mul_eq_one_left h

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim Matrix

theorem at_precision {p m L : ℕ} (hm : m ≤ L) (u : ZMod (p^(L+1))) {z : ℤ}
    (hu : (z : ZMod (p^(L+1))) = u) :
    (z : ZMod (p^(m+1))) = ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hm 1)) _ u := by
  rw [← hu,map_intCast]

theorem jac_action (k : ℕ) (lam : ℤ) (pt : Fin 4 → ℤ) (w : Fin 6 → ZMod 71) (j : Fin 6) :
    (jacMatrix k lam pt *ᵥ w) j = tangentValue (freeAt (refInputs k lam pt) (refSigma k) (jacRows j)) w := by
  simp only [Matrix.mulVec,dotProduct,jacMatrix,Matrix.of_apply,tangentValue]

set_option maxHeartbeats 1500000 in
theorem rigidity (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (lam : ℤ) (pt : Fin 4 → ℤ)
    (base : ∀ {μ : ℕ} (i₁ i₂ i₃ : ZMod (71^(μ+1))),
      let z := fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^(μ+1)))
      i₁ * detBlock1 z = 1 → i₂ * detBlock2 z = 1 → i₃ * detBlock3 z = 1 →
      ∀ n ∈ freeIndices, (runElim (lam : ZMod _) z i₁ i₂ i₃ (pt 0) (pt 1) (pt 2) (pt 3)).freeEq n = 0)
    (hB : let z := sigmaField (p := 71) k
      detBlock1 z ≠ 0 ∧ detBlock2 z ≠ 0 ∧ detBlock3 z ≠ 0)
    (hJ : (jacMatrix k lam pt).det ≠ 0)
    (L : ℕ) (hL : L = 1+padicValNat 71 t)
    (v : Fin 5 → ZMod (71^(L+1)))
    (hred : ∀ i, ZMod.castHom (dvd_pow_self 71 (by omega : L+1 ≠ 0)) (ZMod 71) (v i) =
      ((![pt 0,pt 1,pt 2,pt 3,lam] : Fin 5 → ℤ) i : ZMod 71))
    (i₁ i₂ i₃ : ZMod (71^(L+1)))
    (hI : let y := fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))
      i₁*detBlock1 y = 1 ∧ i₂*detBlock2 y = 1 ∧ i₃*detBlock3 y = 1)
    (heq : ∀ n ∈ freeIndices, (runElim (v 4) (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod _))
      i₁ i₂ i₃ (v 0) (v 1) (v 2) (v 3)).freeEq n = 0) : False := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  let v₀ : Fin 5 → ℤ := ![pt 0,pt 1,pt 2,pt 3,lam]
  choose lift hlift using fun i => ZMod.intCast_surjective (v i)
  let Δ : Fin 6 → ℤ := Fin.lastCases (71 * (t : ℤ)) (fun i => lift i - v₀ i)
  have hearly (i : Fin 5) : Δ i.castSucc = lift i - v₀ i := Fin.lastCases_castSucc .. 
  have hend : Δ 5 = 71 * (t : ℤ) := Fin.lastCases_last ..
  have hdvd (i : Fin 6) : (71 : ℤ) ∣ Δ i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (71 : ℤ) ∣ Δ 5
      rw [hend]; exact dvd_mul_right .. 
    · rw [hearly]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mp
      rw [Int.cast_sub,sub_eq_zero]
      have hh := congrArg (ZMod.castHom (dvd_pow_self 71 (by omega : L+1 ≠ 0)) (ZMod 71)) (hlift j)
      exact (map_intCast ..).symm.trans (hh.trans (hred j))
  have hend' : ¬ (71 : ℤ)^(L+1) ∣ Δ 5 := by
    rw [hend,pow_succ',Int.mul_dvd_mul_iff_left (by decide : (71 : ℤ) ≠ 0)]
    exact_mod_cast (show ¬ 71^L ∣ t from by rw [hL,Nat.add_comm]; exact pow_succ_padicValNat_not_dvd ht.ne')
  obtain ⟨μ,hm,hM,w,_,hw,hJw⟩ := rank_six_rigidity_contradiction 71 L (by omega) Δ hdvd hend'
  let Q := ZMod (71^(μ+1))
  let f := ZMod.castHom (pow_dvd_pow 71 (Nat.add_le_add_right hM 1)) Q
  have dv (j : Fin 5) : HasDerivMod 71 μ (f (v j)) (v₀ j : Q) (w j.castSucc) := by
    obtain ⟨d,hdr,hd⟩ := hw j.castSucc
    rw [hearly,Int.cast_sub] at hd
    refine ⟨d,hdr,?_⟩
    rw [← at_precision hM (v j) (hlift j)]
    linear_combination hd
  have dt : HasDerivMod 71 μ ((71 : Q)*t) 0 (w 5) := by
    obtain ⟨d,hd,hz⟩ := hw 5
    exact ⟨d,hd,by simpa only [hend,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,zero_add] using hz⟩
  let y (i : ℕ) : Q := ArithmeticFunction.sigma (2*(k+35*t)-1) i
  let z (i : ℕ) : Q := ArithmeticFunction.sigma (2*k-1) i
  have hy (i) : TaylorRel 71 μ w (clip y i) (clip z i) (refSigma k i) :=
    sigma_rel hk ht (hL ▸ hM) dt i
  have hdet (q : Block) (hq : ∀ j, q.rows j ≤ 70) :
      TaylorRel 71 μ w (detEval (q.mat y)) (detEval (q.mat z)) (detEval (q.mat (refSigma k))) := by
    have H := TaylorRel.det hm w _ _ _ hy q
    rwa [mat_y_congr (y := clip y) (z := y) (fun i hi => if_pos hi) q hq,
      mat_y_congr (y := clip z) (z := z) (fun i hi => if_pos hi) q hq] at H
  have hu (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      (detEval (q.mat (refSigma k))).fst ≠ 0 := by
    rw [(hdet q hq).1,map_block_det]
    have hz : reduceMod 71 μ ∘ z = sigmaField k := funext (fun i => map_natCast _ _)
    rwa [hz]
  have hinv (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      TaylorRel 71 μ w (detEval (q.mat y))⁻¹ (detEval (q.mat z))⁻¹
        (tInv (detEval (q.mat (refSigma k))) (fastInv (detEval (q.mat (refSigma k))).fst)) := by
    rw [fastInv_eq (by decide : 71 < 512)]
    exact (hdet q hq).inv hm (hu q hq hn)
  have unitZ (q : Block) (hq : ∀ j, q.rows j ≤ 70) (hn : detEval (q.mat (sigmaField (p := 71) k)) ≠ 0) :
      IsUnit (detEval (q.mat z)) := by
    let x := detEval (q.mat z)
    have h : reduceMod 71 μ x ≠ 0 := (hdet q hq).1 ▸ (hu q hq hn)
    rw [← ZMod.natCast_zmod_val x,map_natCast] at h
    rw [← ZMod.natCast_zmod_val (detEval (q.mat z))]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 71) (by omega)).2
      (mt (ZMod.natCast_eq_zero_iff _ _).mpr h)
  let va : Fin 8 → Q := ![f (v 4),(detBlock1 y)⁻¹,(detBlock2 y)⁻¹,(detBlock3 y)⁻¹,f (v 0),f (v 1),f (v 2),f (v 3)]
  let vb : Fin 8 → Q := ![(lam : Q),(detBlock1 z)⁻¹,(detBlock2 z)⁻¹,(detBlock3 z)⁻¹,(pt 0 : Q),(pt 1 : Q),(pt 2 : Q),(pt 3 : Q)]
  have coords (j : Fin 5) : TaylorRel 71 μ w (f (v j)) (v₀ j : Q) (jet (v₀ j) j.castSucc 1) := by
    exact ⟨by simp [jet],by simpa only [jet_apply,one_mul] using dv j⟩
  have ins (i) : TaylorRel 71 μ w (va i) (vb i) (refInputs k lam pt i) := by
    fin_cases i
    · exact coords 4
    · exact hinv block1 (by decide) hB.1
    · exact hinv block2 (by decide) hB.2.1
    · exact hinv block3 (by decide) hB.2.2
    · exact coords 0
    · exact coords 1
    · exact coords 2
    · exact coords 3
  have E (q : Block) {u : ZMod (71^(L+1))} (h : u * detEval (q.mat (fun i =>
      (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1))))) = 1) : f u = (detEval (q.mat y))⁻¹ := by
    have H := congrArg f h
    simp only [map_one,map_mul,map_block_det] at H
    have hy' : f ∘ (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))) = y :=
      funext (fun i => map_natCast f _)
    rw [hy'] at H
    rw [← mul_one (f u), ← ZMod.mul_inv_of_unit _ (isUnit_iff_exists_inv'.2 ⟨_,H⟩),← mul_assoc,H,one_mul]
  have baseEq := base (μ := μ) (detBlock1 z)⁻¹ (detBlock2 z)⁻¹ (detBlock3 z)⁻¹
    (by change (detBlock1 z)⁻¹ * detBlock1 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block1 (by decide) hB.1))
    (by change (detBlock2 z)⁻¹ * detBlock2 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block2 (by decide) hB.2.1))
    (by change (detBlock3 z)⁻¹ * detBlock3 z = 1; rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (unitZ block3 (by decide) hB.2.2))
  apply hJw _ hJ
  funext j
  let n := jacRows j
  have hn : n ∈ freeIndices := (by decide : ∀ j, jacRows j ∈ freeIndices) j
  have hn' : n ≤ 70 := (by decide : ∀ j, jacRows j ≤ 70) j
  have H := (TaylorRel.run hm va vb (refInputs k lam pt) (clip y) (clip z) _ ins hy n).2
  have clipEq (r : Fin 8 → Q) (s : ℕ → Q) :
      freeAt r (clip s) n = freeAt r s n :=
    run_y_congr (fun i hi => if_pos hi) _ _ _ _ _ _ _ _ n hn'
  rw [clipEq,clipEq,show freeAt vb z n = 0 from baseEq n hn] at H
  have mov : freeAt va y n = 0 := by
    have H' := congrArg f (heq n hn)
    have mapEq := congrFun (map_runElim f (v 4) (fun i =>
      (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod _)) i₁ i₂ i₃ (v 0) (v 1) (v 2) (v 3)).2 n
    change f _ = _ at mapEq
    rw [mapEq,map_zero] at H'
    have hfy : f ∘ (fun i => (ArithmeticFunction.sigma (2*(k+35*t)-1) i : ZMod (71^(L+1)))) = y :=
      funext (fun i => map_natCast f _)
    rw [hfy,E block1 hI.1,E block2 hI.2.1,E block3 hI.2.2] at H'
    exact H'
  rw [mov] at H
  exact (jac_action k lam pt w j).trans H.eq_zero_imp

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet XiongTransfer XiongElim XiongDegree Matrix Polynomial

theorem finite_inverse {p : ℕ} [Fact p.Prime] {k k0 : ℕ} (hk : 0<k) (hk0 : 0<k0)
    (he : 2*k ≡ 2*k0 [MOD p-1]) (q : Block) (s : pIntSubring p)
    (hs : s * detEval (q.mat (sigLocal p k)) = 1) :
    toZMod p s = (detEval (q.mat (sigmaField k0)))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_mul,map_one,map_block_det,finite_sig hk hk0 he] using congrArg (toZMod p) hs

theorem local_specialize (c : CaseData) [Fact c.p.Prime] (k : ℕ) (hk : 0<k) (hk0 : 0<c.k0)
    (he : 2*k ≡ 2*c.k0 [MOD c.p-1]) (lam i₁ i₂ i₃ : pIntSubring c.p)
    (hl : toZMod c.p lam = lambdaField c.p c.g c.k0)
    (h₁ : i₁ * detBlock1 (sigLocal c.p k) = 1) (h₂ : i₂ * detBlock2 (sigLocal c.p k) = 1)
    (h₃ : i₃ * detBlock3 (sigLocal c.p k) = 1) (x : ZMod c.p) :
    (polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (atPoint (toZMod c.p) x) = caseMatrix c x := by
  change ((polyMatrix lam (sigLocal c.p k) i₁ i₂ i₃).map (Polynomial.map (toZMod c.p))).map (Polynomial.eval x) = _
  rw [map_polyMatrix,hl,finite_sig hk hk0 he,finite_inverse hk hk0 he block1 _ h₁,
    finite_inverse hk hk0 he block2 _ h₂,finite_inverse hk hk0 he block3 _ h₃]
  rfl

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

local instance (c : CaseData) : Fact c.at71.p.Prime := ⟨by change Nat.Prime 71; decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem surviving_weight (c₀ : CaseData) (g : Grid) (refs : List Reference) (lam₀ : ℤ)
    (hmem : c₀.at71 ∈ allCases) (hk0 : c₀.k0 ≤ 7)
    (hD1 : caseMinor c₀.at71 c₀.m1 = ofListMod 71 c₀.d1)
    (hD2 : caseMinor c₀.at71 c₀.m2 = ofListMod 71 c₀.d2)
    (hG : ∀ x : ℕ, caseMatrix c₀.at71 (x : ZMod 71) = Grid.eval 71 g x)
    (hre : (c₀.roots.map (fun x => (x : ZMod 71))) = refs.map (fun r => (r.pt 0 : ZMod 71)))
    (hnodup : (refs.map (fun r => (r.pt 0 : ZMod 71))).Nodup)
    (hvalid : ∀ r ∈ refs, r.valid c₀.k0 lam₀ g)
    (hLam : fastLam c₀.at71 = (lam₀ : ZMod 71))
    (k : ℕ) (hk : 2≤k) (he : 2*k ≡ 2*c₀.k0 [MOD 70])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) : k = c₀.k0 := by
  by_contra hne
  have hres : k % 35 = c₀.k0 % 35 := by
    change 2*k % 70 = 2*c₀.k0 % 70 at he
    omega
  obtain ⟨t,ht,hk'⟩ : ∃ t, 0<t ∧ k=c₀.k0+35*t := by
    exact ⟨k/35,by omega,by omega⟩
  let c := c₀.at71
  let : Fact c.p.Prime := ⟨by change Nat.Prime 71; decide⟩
  have pos : 0<k := by omega
  have pos₀ : 0<c₀.k0 := (caseFacts hmem).2.2.2.2.1
  obtain ⟨F,hF,hL,hdeg,hGdiv⟩ := reduced_factor c hmem hD1 hD2 k pos he b h0 hb hprod
  have hdiv : F.map (Int.castRingHom (ZMod 71)) ∣
      ((refs.map (fun r => (r.pt 0 : ZMod 71))).map (fun r => X - C r)).prod := by
    rw [← hre,List.map_map]
    exact hGdiv
  obtain ⟨r,hr,_,_,liftA⟩ := simple_root_hensel_lift 71 F _ hnodup hL hdeg hdiv
  obtain ⟨ref,href,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hEq,hJac,hRank⟩ := hvalid ref href
  choose A hA hroot using liftA
  obtain ⟨lam,i₁,i₂,i₃,_,hmod,u₁,u₂,u₃,ker,_⟩ := local_minors c hmem k pos he b h0 hb hprod
  let Y := sigLocal 71 k
  let z := sigmaField (p := 71) c₀.k0
  let M := polyMatrix lam Y i₁ i₂ i₃
  have hLam' : lambdaField 71 c₀.g c₀.k0 = (lam₀ : ZMod 71) := (fastLam_eq c (by decide : 71 < 512)).symm.trans hLam
  have specialize (x : ZMod 71) : M.map (atPoint (toZMod 71) x) = caseMatrix c x :=
    local_specialize c k pos pos₀ he lam i₁ i₂ i₃ hmod u₁ u₂ u₃ x
  have B : detBlock1 z ≠ 0 ∧ detBlock2 z ≠ 0 ∧ detBlock3 z ≠ 0 := by
    have H := (allCases_arith hmem).2
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  let pt := ref.pt
  let r : ZMod 71 := pt 0
  have hrk : ((M.submatrix ref.rows Fin.succ).map (atPoint (toZMod 71) r)).det ≠ 0 := by
    change ((M.map (atPoint (toZMod 71) r)).submatrix ref.rows Fin.succ).det ≠ 0
    rw [specialize]
    have H := hG r.val
    rw [ZMod.natCast_zmod_val] at H
    rw [H,← Grid.detRows_spec (by decide : 71<512)]
    exact hRank
  have h0r : M.map (atPoint (toZMod 71) r) *ᵥ monomVec (pt 1) (pt 2) (pt 3) = 0 := by
    rw [specialize]
    change (polyMatrix (lambdaField 71 c₀.g c₀.k0) z _ _ _).map (Polynomial.eval r) *ᵥ _ = 0
    rw [hLam']
    apply polyMatrix_mulVec
    exact ref_free hEq _ _ _ (inv_mul_cancel₀ B.1) (inv_mul_cancel₀ B.2.1) (inv_mul_cancel₀ B.2.2)
  let L := 1+padicValNat 71 t
  let e := L+1
  have ep : 1 ≤ e := Nat.le_add_left 1 L
  obtain ⟨b₁,b₂,b₃,hb₁,hb₂,hb₃,hfree⟩ := lift_free lam Y i₁ i₂ i₃ b F hF
    r (pt 1) (pt 2) (pt 3) ref.rows A hA hroot ker hrk h0r e ep
  let φ := toZModPow 71 e
  have hσ : φ ∘ Y = fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^e)) := funext (fun i => map_natCast _ _)
  have heq' (q : Block) {u : pIntSubring 71} (hu : u*detEval (q.mat Y) = 1) :
      φ u * detEval (q.mat (fun i => (ArithmeticFunction.sigma (2*k-1) i : ZMod (71^e)))) = 1 := by
    simpa only [map_mul,map_one,map_block_det,hσ] using congrArg φ hu
  let v : Fin 5 → ZMod (71^e) := ![A e ep,b₁,b₂,b₃,φ lam]
  apply rigidity c₀.k0 t pos₀ ht lam₀ pt _ B _ L rfl v _ (φ i₁) (φ i₂) (φ i₃) _ _
  · intro μ a b' c' z₀ ha hb' hc'
    exact ref_free hEq a b' c' ha hb' hc'
  · exact (jacDet_spec c₀.k0 lam₀ pt).symm.trans_ne hJac
  · intro i
    fin_cases i
    · exact hA e ep
    · exact hb₁
    · exact hb₂
    · exact hb₃
    · exact (DFunLike.congr_fun (toZMod_compat 71 ep) lam).trans (hmod.trans hLam')
  · change _ ∧ _ ∧ _
    rw [← hk']
    exact ⟨heq' block1 u₁,heq' block2 u₂,heq' block3 u₃⟩
  · intro n hn
    rw [← hk']
    have H := hfree n hn
    change (runElim (φ lam) (φ ∘ Y) _ _ _ _ _ _ _).freeEq n = 0 at H
    rwa [hσ] at H

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Polynomial Matrix

variable {R : Type*} [CommRing R]

theorem eqn_agrees (lam : R) (z b c : ℕ → R) (n h : ℕ) (hn : n ≤ h)
    (hm : (splitPair n).1 ≤ h) (hs : (splitPair n).2 ≤ h) (hc : ∀ i ≤ h, b i = c i) :
    equation lam z b n = equation lam z c n := by
  have hh (i : ℕ) (hi : i ≤ h) : convolution z b i = convolution z c i :=
    conv_congr z (fun _ hj => hc _ (hj.le.trans hi))
  simp only [equation,hh _ hn,hh _ hm,hh _ hs,hc _ hm,hc _ hs]

end XiongBridge

namespace XiongBridge
open XiongElim XiongDegree XiongDet Matrix Polynomial

abbrev CellTable := ℕ → Fin 16 → List ℕ

end XiongBridge

namespace XiongBridge
def coordLayout : List (List ℕ) := [
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [3,0,0,49,0,0,0,65,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [4,66,0,98,0,0,0,131,0,177,0,0,193,0,0,0],
  [4,66,0,98,0,0,0,131,0,177,0,0,193,0,0,0],
  [4,0,0,66,0,0,0,98,0,0,0,0,0,0,0,0],
  [4,66,0,98,0,0,0,131,0,177,0,0,193,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [4,66,0,98,0,0,0,131,0,177,0,0,193,0,0,0],
  [0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,3,0,49,0,0,65,0,0,0],
  [5,83,0,131,0,177,0,196,257,274,0,0,306,0,0,0],
  [5,83,0,131,0,177,0,196,257,274,0,0,306,0,0,0],
  [5,83,0,131,0,0,0,180,0,242,0,0,274,0,0,0],
  [5,83,0,131,0,177,0,196,257,274,0,0,306,0,0,0],
  [0,0,0,3,0,49,0,0,0,65,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [5,83,0,131,0,0,0,180,0,242,0,0,274,0,0,0],
  [5,83,0,131,0,177,0,196,257,274,0,0,306,0,0,0],
  [0,0,0,0,0,0,0,4,66,98,0,0,131,0,177,193],
  [5,83,0,131,0,177,0,196,258,290,0,0,323,0,369,385],
  [5,83,0,131,0,0,0,180,0,242,0,0,274,0,0,0],
  [5,83,0,131,0,177,0,196,258,290,0,0,323,0,369,385],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [5,83,0,131,177,193,0,212,274,306,0,0,339,0,385,401],
  [0,0,0,0,0,0,0,4,0,66,0,0,98,0,0,0],
  [6,100,0,164,225,242,0,277,354,387,0,0,435,0,481,497],
  [6,100,0,164,225,242,0,277,354,387,0,0,435,0,481,497],
  [0,0,0,0,0,0,0,4,66,98,0,0,131,0,177,193],
  [6,100,0,164,0,226,0,261,338,371,0,0,419,0,0,0],
  [0,3,0,0,49,0,0,0,65,0,0,0,0,0,0,0],
  [0,0,0,4,66,98,0,0,0,131,0,177,0,0,193,0],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [6,100,0,164,0,226,0,261,338,371,0,0,419,0,0,0],
  [0,0,0,0,0,0,0,4,66,98,0,0,131,0,177,193],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [0,0,0,4,66,98,0,0,0,131,0,177,0,0,193,0],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [6,100,0,164,0,226,0,261,338,371,0,0,419,0,0,0],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [0,0,0,0,0,0,0,5,83,131,0,177,196,257,274,306],
  [6,100,0,164,226,258,0,293,371,419,0,465,484,545,562,594],
  [6,100,0,164,0,226,0,261,339,387,0,0,436,0,498,530],
  [0,0,0,0,0,0,0,5,83,131,0,177,196,257,274,306],
  [0,0,0,4,66,98,0,0,0,131,0,177,0,0,193,0],
  [6,100,0,164,226,258,0,293,371,419,0,465,484,545,562,594],
  [6,100,0,164,0,226,0,261,339,387,0,0,436,0,498,530],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [0,4,66,0,98,0,0,0,131,0,177,0,0,193,0,0],
  [0,0,0,0,0,0,0,5,83,131,0,177,196,257,274,306],
  [6,100,0,164,226,258,0,293,371,419,0,0,468,0,530,562],
  [6,100,162,196,258,290,0,325,403,451,497,513,532,593,610,642],
  [0,0,0,0,0,0,0,0,0,3,0,49,0,0,65,0],
  [6,100,162,196,258,290,0,325,403,451,497,513,532,593,610,642],
  [7,117,0,197,274,307,0,358,451,500,0,0,564,0,626,658],
  [0,4,66,0,98,0,0,0,131,0,177,0,0,193,0,0],
  [7,117,194,229,306,339,0,390,483,532,593,609,628,689,706,738],
  [6,100,0,164,226,258,0,293,370,403,0,449,467,0,513,529],
  [0,0,0,0,0,0,0,5,83,131,0,0,180,0,242,274],
  [7,117,194,229,307,355,401,422,515,564,625,642,676,737,754,786],
  [0,0,0,5,83,131,177,0,0,196,257,274,0,0,306,0],
  [0,0,0,0,0,0,0,5,83,131,0,177,196,257,274,306],
  [0,4,0,0,66,0,0,0,98,0,0,0,0,0,0,0]]

def unpackBase (p : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => if k=0 then [] else k%p :: unpackBase p n (k/p)

def decodeTable (p : ℕ) (data : List ℕ) : CellTable := fun n j =>
  let code := XiongDet.entry coordLayout n j
  if code=0 then [] else unpackBase p (code%16) ((data[n]?.getD 0) / p^(code/16))

end XiongBridge

namespace XiongPacked
open Polynomial

def powerBase : ℕ := 2^128

theorem eval_step (P : Polynomial ℕ) (x : ℕ) :
    P.eval x = P.coeff 0 + P.divX.eval x * x := by
  simpa only [eval_add,eval_mul,eval_C,eval_X,add_comm] using
    (congrArg (Polynomial.eval x) (divX_mul_X_add P)).symm

theorem digit_spec (P : Polynomial ℕ) (B : ℕ) (h : P.eval 1 < B) (i : ℕ) :
    (P.eval B / B^i) % B = P.coeff i := by
  have H := eval_step P 1
  simp only [mul_one] at H
  have hd : P.coeff 0 < B := by omega
  have ht : P.divX.eval 1 < B := by omega
  have hB : 0 < B := by omega
  induction i generalizing P with
  | zero => rw [pow_zero,Nat.div_one,eval_step,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]
  | succ i ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,eval_step,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt hd,zero_add]
    simpa only [coeff_divX] using ih P.divX ht (eval_step P.divX 1 |>.trans (by simp))
      (by have := eval_step P.divX 1; simp only [mul_one] at this; omega)
      (by have := eval_step P.divX 1; simp only [mul_one] at this; omega)

def equalDigits (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,a,b => a == b
  | k+1,a,b => if a=b then true else
    a%powerBase%p == b%powerBase%p && equalDigits p k (a/powerBase) (b/powerBase)

theorem equalDigits_spec (p k a b : ℕ) (h : equalDigits p k a b) (i : ℕ) :
    (a/powerBase^i)%powerBase%p = (b/powerBase^i)%powerBase%p := by
  induction k generalizing a b i with
  | zero => have he : a=b := beq_iff_eq.mp h; rw [he]
  | succ k ih =>
    by_cases he : a=b
    · rw [he]
    simp only [equalDigits,if_neg he,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa only [pow_succ',← Nat.div_div_eq_div_mul] using ih _ _ h.2 i

abbrev Value := ℕ × ℕ

def test (p : ℕ) (x y : Value) := x.2 < powerBase && y.2 < powerBase && equalDigits p 32 x.1 y.1

noncomputable def packHom : Polynomial ℕ →+* Value := (evalRingHom powerBase).prod (evalRingHom 1)

theorem agree_spec (p : ℕ) (P Q : Polynomial ℕ) (h : test p (packHom P) (packHom Q)) :
    P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p)) := by
  change ((decide (P.eval 1 < powerBase) && decide (Q.eval 1 < powerBase)) && _) = true at h
  simp only [Bool.and_eq_true] at h
  ext i
  have H := equalDigits_spec p _ _ _ h.2 i
  change (P.eval powerBase / _) % _ % p = (Q.eval powerBase / _) % _ % p at H
  rw [digit_spec _ _ (of_decide_eq_true h.1.1),digit_spec _ _ (of_decide_eq_true h.1.2)] at H
  simpa only [coeff_map,Nat.coe_castRingHom,ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod p)) H

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Polynomial Matrix

def monNat (k j : Fin 16) : ℕ :=
  let v := columnPowers j
  let e := columnPowers k
  v.1^e.1 * v.2.1^e.2.1 * v.2.2^e.2.2

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def horner (x : R) (cs : List ℕ) : R := cs.foldr (fun (a : ℕ) h => (a : R)+x*h) 0

def mixed (x : R) (cs : Fin 16 → List ℕ) (j : Fin 16) : R :=
  (List.ofFn fun k => horner x (cs k) * monNat k j).sum

theorem map_horner (φ : R →+* S) (x : R) (cs : List ℕ) :
    φ (horner x cs) = horner (φ x) cs := by
  induction cs with
  | nil => exact map_zero φ
  | cons a cs ih => change φ ((a : R)+x*horner x cs) = (a : S)+φ x*horner (φ x) cs
                    rw [map_add,map_mul,map_natCast,ih]

theorem map_mixed (φ : R →+* S) (x : R) (cs : Fin 16 → List ℕ) (j : Fin 16) :
    φ (mixed x cs j) = mixed (φ x) cs j := by
  simp [mixed,map_horner]

def conv (y b : ℕ → R) (n : ℕ) : R := ((List.range' 1 (n-1)).map (fun i => y (n-i)*b i)).sum

def rhs (lam : R) (b s : ℕ → R) (n : ℕ) : R :=
  let (m,k) := splitPair n
  b m * s k + b k * s m + lam * s m * s k

def nonprime := (List.range 71).filter (fun n => decide (1 < (splitPair n).2))
def solvedRows := schedule.flatMap fun q => List.ofFn q.rows

def constraints (x : R) (c : CaseData) (T : CellTable) (g : Grid) (j : Fin 16) : List (R × R) :=
  let y (i) := ((sigmaField (p := c.p) c.k0 i).val : R)
  let lam := ((fastLam c).val : R)
  let b := cached 71 (fun i => mixed x (T i) j)
  let s := cached 71 (conv y b)
  let r := cached 71 (rhs lam b s)
  let v := columnPowers j
  [(b 0,0),(b 1,1),(b 2,x),(b 3,v.1),(b 4,v.2.1),(b 7,v.2.2)] ++
    nonprime.map (fun n => (b n,b (splitPair n).1*b (splitPair n).2)) ++
    solvedRows.map (fun n => (s n, r n)) ++
    List.ofFn fun i : Fin 19 =>
      let f : R := if i=1 then v.2.1 else if i=2 then v.1 else 1
      (f*s (rowNumber i),mixed x (Grid.poly g i) j+f*r (rowNumber i))

theorem map_constraints (φ : R →+* S) (x : R) (c : CaseData) (T : CellTable) (g : Grid) (j : Fin 16) :
    (constraints x c T g j).map (fun t => (φ t.1,φ t.2)) = constraints (φ x) c T g j := by
  simp only [constraints,cached_eq,List.map_append,List.map_map,List.map_cons,List.map_nil,List.map_ofFn,
    Function.comp_def,map_zero,map_one,map_mul,map_add,map_natCast,map_mixed,
    conv,map_list_sum,List.map_map,rhs,apply_ite φ]

def checks (c : CaseData) (T : CellTable) (g : Grid) :=
  (List.finRange 16).all fun j => (constraints (powerBase,1) c T g j).all fun t => test c.p t.1 t.2

theorem reducedChecks (c : CaseData) (T : CellTable) (g : Grid) (h : checks c T g) (j : Fin 16) (x : ZMod c.p) :
    ∀ t ∈ constraints x c T g j, t.1 = t.2 := by
  let φ : Polynomial ℕ →+* ZMod c.p := (evalRingHom x).comp (mapRingHom (Nat.castRingHom _))
  have hφ : φ X = x := by simp [φ]
  have hB : packHom X = (powerBase,1) := by ext <;> simp [packHom]
  rw [← hφ,← map_constraints]
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  have H := List.all_eq_true.mp h j (List.mem_finRange _)
  rw [← hB,← map_constraints] at H
  have hh := List.all_eq_true.mp H _ (List.mem_map_of_mem (f := fun t => (packHom t.1,packHom t.2)) he)
  exact congrArg (Polynomial.eval x) (agree_spec c.p e.1 e.2 hh)

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Matrix Polynomial
variable {R : Type*} [CommRing R]

private theorem unit_inverse (y : ℕ → R) (hy : y 1 = 1) (a b c : R) (i : ℕ) (hi : 0 < i) :
    (unitBlock i).inverse a b c * ((unitBlock i).mat y).det = 1 := by
  change 1 * _ = _
  rw [one_mul]
  exact (Matrix.det_fin_one ((unitBlock i).mat y)).trans (by simpa [unitBlock, Block.mat, kernelCoeff, hi] using hy)

private theorem skip_inverse (y : ℕ → R) (a b c : R) (i : ℕ) :
    (skipBlock i).inverse a b c * ((skipBlock i).mat y).det = 1 := by
  change 1 * Matrix.det (n := Fin 0) _ = 1
  rw [one_mul]
  exact Matrix.det_fin_zero

theorem step_selected (q : Block) (shape : q.Shape) (lam : R) (y b old : ℕ → R)
    (i₁ i₂ i₃ : R) (hold : Agrees b old q.lo)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ j, equation lam y b (q.rows j) = 0)
    (hinv : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :
    Agrees b (q.step lam y i₁ i₂ i₃ old) q.hi := by
  obtain ⟨hl,hh,hinj,hc,hr⟩ := shape
  let x := fun j => b (q.holes j)
  let base := q.base old
  have hearly (i) (hi : i ≤ q.lo ∨ i = 7) : base i = b i := by
    simpa [base, Block.base, hi] using hold i hi
  have outside (i) (hi : ∀ j, q.holes j ≠ i) : q.correction x i = 0 := by
    simp [Block.correction, hi]
  have hfull (i) (hi : i ≤ q.hi ∨ i = 7) : base i + q.correction x i = b i := by
    by_cases h : i ≤ q.lo ∨ i = 7
    · rw [hearly i h, outside i]
      · simp
      · intro j hj
        rcases h with h | h <;> obtain ⟨h₁,h₂,_⟩ := hh j <;> omega
    · have hhi : i ≤ q.hi := hi.resolve_right (fun h₇ => h (Or.inr h₇))
      rcases hc ⟨i, by omega⟩ (by simp at h; exact h.1) (fun h₇ => h (Or.inr h₇)) with hj | hm'
      · obtain ⟨j,rfl⟩ := hj
        have huniq (l) : q.holes l = q.holes j ↔ l = j := ⟨hinj l j, congrArg _⟩
        simp [base, Block.base, h, (hh j).2.2, Block.correction, huniq, x]
      · obtain ⟨hs,h₁,h₂⟩ := hm'
        change 1 < (splitPair i).2 at hs
        rw [outside i (fun j hj => by rw [← hj, (hh j).2.2] at hs; omega), add_zero]
        simpa [base, Block.base, h, hs, hold _ (Or.inl h₁), hold _ (Or.inl h₂)] using
          (hm i (by omega) hs).symm
  have before (n) (hn : n ≤ q.lo) : convolution y base n = convolution y b n :=
    conv_congr y (fun i hi => hearly i (Or.inl (by omega)))
  have rows : (q.mat y) *ᵥ x = fun j => -equation lam y base (q.rows j) := by
    funext j
    obtain ⟨hn,hs,h₁,h₂⟩ := hr j
    have hc' := conv_correction q x y base (q.rows j)
    rw [conv_congr y (fun i (hi : i < q.rows j) => hfull i (Or.inl (by omega)))] at hc'
    have hz := he j
    simp only [equation] at hz ⊢
    rw [hearly _ (Or.inl h₁), hearly _ (Or.inl h₂), before _ h₁, before _ h₂]
    change (∑ l, kernelCoeff y (q.rows j) (q.holes l) * x l) = _
    linear_combination hz - hc'
  have hx : q.solve lam y i₁ i₂ i₃ old = x := by
    funext j
    unfold Block.solve
    change q.inverse i₁ i₂ i₃ * ((q.mat y).adjugate *ᵥ (fun i => -equation lam y base (q.rows i))) j = x j
    rw [← rows, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    change q.inverse i₁ i₂ i₃ * ((q.mat y).det * x j) = x j
    rw [← mul_assoc, hinv, one_mul]
  intro i hi
  simpa only [Block.step, hx] using hfull i hi

theorem runElim_candidates (lam : R) (y b : ℕ → R) (i₁ i₂ i₃ : R)
    (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (hm : ∀ n ≤ 70, 1 < (splitPair n).2 → b n = b (splitPair n).1 * b (splitPair n).2)
    (he : ∀ n ∈ solvedRows, equation lam y b n = 0)
    (hy : y 1 = 1) (hI₁ : i₁ * detBlock1 y = 1)
    (hI₂ : i₂ * detBlock2 y = 1) (hI₃ : i₃ * detBlock3 y = 1) :
    let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
    Agrees b e.bVal 70 := by
  have t₀ : Agrees b (initial (b 2) (b 3) (b 4) (b 7)) 4 := by
    intro i hi
    rcases hi with hi | rfl
    · interval_cases i <;> simp [initial, h₀, h₁]
    · rfl
  have next (q : Block) (s : q.Shape) (hr : ∀ j, q.rows j ∈ solvedRows) {old : ℕ → R} (h : Agrees b old q.lo)
      (u : q.inverse i₁ i₂ i₃ * (q.mat y).det = 1) :=
    step_selected q s lam y b old i₁ i₂ i₃ h hm (fun j => he _ (hr j)) u
  have t1 := next (unitBlock 5) (by unfold Block.Shape; decide) (by decide) t₀ (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t2 := next (skipBlock 7) (by unfold Block.Shape; decide) (by decide) t1 (skip_inverse y i₁ i₂ i₃ _)
  have t3 := next (block1) (by unfold Block.Shape; decide) (by decide) t2 (by change i₁ * (block1.mat y).det = 1; simpa only [detBlock1, detEval_eq] using hI₁)
  have t4 := next (block2) (by unfold Block.Shape; decide) (by decide) t3 (by change i₂ * (block2.mat y).det = 1; simpa only [detBlock2, detEval_eq] using hI₂)
  have t5 := next (unitBlock 23) (by unfold Block.Shape; decide) (by decide) t4 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t6 := next (unitBlock 25) (by unfold Block.Shape; decide) (by decide) t5 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t7 := next (unitBlock 27) (by unfold Block.Shape; decide) (by decide) t6 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t8 := next (unitBlock 29) (by unfold Block.Shape; decide) (by decide) t7 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t9 := next (block3) (by unfold Block.Shape; decide) (by decide) t8 (by change i₃ * (block3.mat y).det = 1; simpa only [detBlock3, detEval_eq] using hI₃)
  have t10 := next (skipBlock 35) (by unfold Block.Shape; decide) (by decide) t9 (skip_inverse y i₁ i₂ i₃ _)
  have t11 := next (skipBlock 36) (by unfold Block.Shape; decide) (by decide) t10 (skip_inverse y i₁ i₂ i₃ _)
  have t12 := next (unitBlock 37) (by unfold Block.Shape; decide) (by decide) t11 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t13 := next (skipBlock 39) (by unfold Block.Shape; decide) (by decide) t12 (skip_inverse y i₁ i₂ i₃ _)
  have t14 := next (skipBlock 40) (by unfold Block.Shape; decide) (by decide) t13 (skip_inverse y i₁ i₂ i₃ _)
  have t15 := next (unitBlock 41) (by unfold Block.Shape; decide) (by decide) t14 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t16 := next (unitBlock 43) (by unfold Block.Shape; decide) (by decide) t15 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t17 := next (skipBlock 45) (by unfold Block.Shape; decide) (by decide) t16 (skip_inverse y i₁ i₂ i₃ _)
  have t18 := next (skipBlock 46) (by unfold Block.Shape; decide) (by decide) t17 (skip_inverse y i₁ i₂ i₃ _)
  have t19 := next (unitBlock 47) (by unfold Block.Shape; decide) (by decide) t18 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t20 := next (unitBlock 49) (by unfold Block.Shape; decide) (by decide) t19 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t21 := next (skipBlock 51) (by unfold Block.Shape; decide) (by decide) t20 (skip_inverse y i₁ i₂ i₃ _)
  have t22 := next (skipBlock 52) (by unfold Block.Shape; decide) (by decide) t21 (skip_inverse y i₁ i₂ i₃ _)
  have t23 := next (unitBlock 53) (by unfold Block.Shape; decide) (by decide) t22 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t24 := next (skipBlock 55) (by unfold Block.Shape; decide) (by decide) t23 (skip_inverse y i₁ i₂ i₃ _)
  have t25 := next (skipBlock 56) (by unfold Block.Shape; decide) (by decide) t24 (skip_inverse y i₁ i₂ i₃ _)
  have t26 := next (skipBlock 57) (by unfold Block.Shape; decide) (by decide) t25 (skip_inverse y i₁ i₂ i₃ _)
  have t27 := next (skipBlock 58) (by unfold Block.Shape; decide) (by decide) t26 (skip_inverse y i₁ i₂ i₃ _)
  have t28 := next (unitBlock 59) (by unfold Block.Shape; decide) (by decide) t27 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t29 := next (unitBlock 61) (by unfold Block.Shape; decide) (by decide) t28 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t30 := next (skipBlock 63) (by unfold Block.Shape; decide) (by decide) t29 (skip_inverse y i₁ i₂ i₃ _)
  have t31 := next (unitBlock 64) (by unfold Block.Shape; decide) (by decide) t30 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t32 := next (skipBlock 66) (by unfold Block.Shape; decide) (by decide) t31 (skip_inverse y i₁ i₂ i₃ _)
  have t33 := next (unitBlock 67) (by unfold Block.Shape; decide) (by decide) t32 (unit_inverse y hy i₁ i₂ i₃ _ (by decide))
  have t34 := next (skipBlock 69) (by unfold Block.Shape; decide) (by decide) t33 (skip_inverse y i₁ i₂ i₃ _)
  have t35 := next (skipBlock 70) (by unfold Block.Shape; decide) (by decide) t34 (skip_inverse y i₁ i₂ i₃ _)
  let e := runElim lam y i₁ i₂ i₃ (b 2) (b 3) (b 4) (b 7)
  have hv : Agrees b e.bVal 70 := by
    simp only [e, runElim_eq]
    exact t35
  exact hv

end XiongPacked

namespace XiongPacked
open XiongBridge XiongElim XiongDegree XiongDet Matrix Polynomial

theorem conv_eq {R : Type*} [CommRing R] (y b : ℕ → R) (n) : conv y b n = convolution y b n := rfl

theorem rsub {K : Type*} [CommRing K] (l : K) (y b : ℕ → K) (n) :
    equation l y b n = convolution y b n - rhs l b (convolution y b) n := by
  simp only [equation,rhs]; ring

theorem numHorner (p x : ℕ) (cs : List ℕ) :
    horner (x : ZMod p) cs = (evalListMod p cs x : ZMod p) := by
  induction cs with
  | nil => simp [horner,evalListMod]
  | cons a cs ih =>
    change (a : ZMod p)+x*horner (x : ZMod p) cs = _
    simp [evalListMod,ZMod.natCast_mod,ih]

theorem numCol {p : ℕ} [Fact p.Prime] (k j : Fin 16) :
    (monNat k j : ZMod p) = sampleColumns (ZMod p) k j := by
  simp [monNat,sampleColumns,node]

theorem mix_grid {p : ℕ} [Fact p.Prime] (x : ℕ) (g : Grid) (i : Fin 19) (j : Fin 16) :
    mixed (x : ZMod p) (Grid.poly g i) j = (Grid.eval p g x * sampleColumns (ZMod p)) i j := by
  simp only [mixed,List.sum_ofFn,Matrix.mul_apply,Grid.eval,Matrix.of_apply,numHorner,numCol]

set_option maxRecDepth 8192 in
theorem sample_eq (c : CaseData) [Fact c.p.Prime] (hp : c.p<512) (T : CellTable) (g : Grid)
    (h : checks c T g) (j : Fin 16) (x : ZMod c.p) (i : Fin 19)
    (hUnits : let y := sigmaField (p := c.p) c.k0
      detBlock1 y ≠ 0 ∧ detBlock2 y ≠ 0 ∧ detBlock3 y ≠ 0) :
    let y := sigmaField (p := c.p) c.k0
    sampleColumn (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹ (detBlock3 y)⁻¹ x j i =
      mixed x (Grid.poly g i) j := by
  let lam := lambdaField c.p c.g c.k0
  let y := sigmaField (p := c.p) c.k0
  let b := fun n => mixed x (T n) j
  let s := convolution y b
  let v := node (K := ZMod c.p) j
  have H := reducedChecks c T g h j x
  simp only [constraints,cached_eq,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,List.forall_mem_map,List.forall_mem_ofFn_iff,
    ZMod.natCast_zmod_val,fastLam_eq c hp,conv_eq] at H
  obtain ⟨⟨⟨⟨h0,h1,h2,h3,h4,h7⟩,hm⟩,hs⟩,hf⟩ := H
  have hm' (n : ℕ) (hn : n ≤ 70) (hp : 1<(splitPair n).2) : b n = b (splitPair n).1*b (splitPair n).2 :=
    hm n (by simp [nonprime,hp]; omega)
  have he (n) (hn : n ∈ solvedRows) : equation lam y b n = 0 := by
    rw [rsub,sub_eq_zero]; exact hs n hn
  let A := (detBlock1 y)⁻¹
  let B := (detBlock2 y)⁻¹
  let D := (detBlock3 y)⁻¹
  have hv := runElim_candidates lam y b A B D h0 h1 hm' he
    (by simp [y,sigmaField]) (inv_mul_cancel₀ hUnits.1) (inv_mul_cancel₀ hUnits.2.1) (inv_mul_cancel₀ hUnits.2.2)
  change b 2 = x at h2
  change b 3 = v.1 at h3
  change b 4 = v.2.1 at h4
  change b 7 = v.2.2 at h7
  change Agrees b (runElim lam y A B D (b 2) (b 3) (b 4) (b 7)).bVal 70 at hv
  rw [h2,h3,h4,h7] at hv
  let n := rowNumber i
  have bounds : n ≤ 70 ∧ (splitPair n).1 ≤ 70 ∧ (splitPair n).2 ≤ 70 :=
    (by decide : ∀ i : Fin 19, rowNumber i ≤ 70 ∧ (splitPair (rowNumber i)).1 ≤ 70 ∧
      (splitPair (rowNumber i)).2 ≤ 70) i
  change rowFactor v.1 v.2.1 i * (runElim lam y A B D x v.1 v.2.1 v.2.2).freeEq n = _
  rw [runElim_freeEq,eqn_agrees _ _ _ b n 70 bounds.1 bounds.2.1 bounds.2.2 (fun t ht => hv t (Or.inl ht)),rsub,mul_sub]
  have eq := hf i
  change rowFactor v.1 v.2.1 i * s n = mixed x (Grid.poly g i) j + rowFactor v.1 v.2.1 i * rhs lam b s n at eq
  exact sub_eq_of_eq_add eq

theorem packedMatrix (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases) (T : CellTable) (g : Grid)
    (h : checks c T g) (hN : (sampleNorm c.p : ZMod c.p) ≠ 0) (x : ℕ) :
    caseMatrix c (x : ZMod c.p) = Grid.eval c.p g x := by
  have hp := (caseFacts hc).2.2.2.2.2.2.2.2
  let C := sampleColumns (ZMod c.p)
  have hu : IsUnit C := C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ((squareRows_spec hp C).symm.trans_ne hN))
  have hs : caseMatrix c (x : ZMod c.p) * C = Grid.eval c.p g x * C := by
    funext i j
    rw [← mix_grid]
    let y := sigmaField (p := c.p) c.k0
    let u := node (K := ZMod c.p) j
    have H := eval_polyMatrix_row (lambdaField c.p c.g c.k0) y (detBlock1 y)⁻¹ (detBlock2 y)⁻¹
      (detBlock3 y)⁻¹ (x : ZMod c.p) u.1 u.2.1 u.2.2 i
    have U := (allCases_arith hc).2
    have E := sample_eq c hp T g h j (x : ZMod c.p) i ⟨U.1,U.2.1,U.2.2.1⟩
    exact (by simpa only [caseMatrix,C,Matrix.mul_apply,Matrix.mulVec,dotProduct,sampleColumns,
      monomVec_apply,sampleColumn,y,u] using H : (caseMatrix c ↑x * C) i j = _).trans E
  obtain ⟨v,hv⟩ := hu
  have H := congrArg (fun m => m * (↑v⁻¹ : Matrix (Fin 16) (Fin 16) (ZMod c.p))) hs
  simpa only [← hv,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using H

end XiongPacked

namespace XiongBridge
section
local instance : Fact case_71_1.p.Prime := ⟨by decide⟩
def grid_71_1 : Grid := [
  [227704706082,3346486,0,144925,0,0,0,185862916,0,12586,0,0,4416,0,0,0],
  [0,0,0,227704706082,3346486,144925,0,0,0,185862916,0,12586,0,0,4416,0],
  [0,0,0,0,0,0,0,227704706082,3346486,144925,0,0,185862916,0,12586,4416],
  [35417290446354,941563409,0,1007630100,63,12856,0,112108767236,13059,1260855,0,0,1262659,0,60,11],
  [27737604358185,439553299,0,909319481,563,12823,0,30253853475,7171,4132929,0,59,2440507,0,62,34],
  [38483430228275,137625897,0,201604931,10541,529,0,103232583463,2870,274982,0,38,1576252,0,63,8],
  [7984447832121,214020,0,1158354732,11050,3358,0,673647872,6409,3801898,0,26,1711371,0,29,24],
  [69454925607450,155263247,0,623912498,8757,1815,0,116384410152,12855,3148057,0,9,596749,0,50,50],
  [26663627329329,18228224,0,470496533,4876,12836,0,13139579458,10240,3358976,0,28,3686683,0,52,30],
  [43126052567584,201664826,0,1144858370,7437,15163,0,164034325059,2110474,2497804,0,47,423371777,41,5431,7172],
  [74926527351846,168374306,0,154482242,14382,3609,0,8843313938,1781801,3161142,0,5,169755435,31,13086,17447],
  [17756355173676,273957,0,1093545264,11285,17189,0,275264645165,1311004,4079397,0,52,1007943735,25,5683,13622],
  [24215600435485,1024541491,70,405681470,7,11298,0,211430160907,804100,81182,0,26,605370899,12,17922,11783],
  [18739950259257,621495835,17728,891296256,10796,11839,0,69108513291,1655315,4210977,12,25,372193560,47,6915,9285],
  [30838842339644,774520365,16690,70989125,11037,14644,0,39530407469,2363171,2494487,36,68,335548420,33,8003,16647],
  [5376638369345336,86571886375,15130,288839188521,8992,328238,0,66117381394952,665107,373162265,1,57,877015838,66,580,9270],
  [0x2f2c462f124001,180524231178,7439,86319896614,7227,3025471,0,60568671632128,396866,537607180,39,66,758138166,59,4927,12353],
  [0x2801260b2c2936,4633067523,15638,296924099637,4526595,3097382,0,3488034392865,213256,994444830,60,3080,756224575,67,13360,5130],
  [0x3c04012f3f193e,287798788657,6914,129875121961,4466706,1382437,54,64927793419314,2102585,254415665,26,4665,322775316,64,12855,17181]]

def table_71_1 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1752340414,
  71,
  1,
  0x383af559ab42e63891b8,
  0x51a5f9cdd81738efe097,
  618590858945674,
  0x25b6b27d47f99af2820f,
  1,
  0xc4a8ac810f9bcd9a1d6e,
  71,
  1752340414,
  0x988790835c088d2f7658e225e682f1c6,
  0xf3db0034510c8375b1f2a184f1843535,
  0x950753934aa3f6214a17d815d1f9f,
  0x10c5d93b93f93d8fa65344140daa42631,
  1752340414,
  1,
  0x40da444add3abd1a4f6e3cca4b30b,
  0x1ba259c4ea7740697a8f6c3b2f44b2193,
  0x383af559ab42e63891b8,
  0x11bb80d63ad4ebd267cfa6a93b1834e918ce35f,
  0x16acbf7b50c744b049ec6fea4278ca,
  0x76fa08a931e736809c961c8d19679b5626a3d7,
  1,
  0xcb106d4acd60c71cc10f658457553afc7b840686,
  618590858945674,
  0x18cd8a304d6f44516788c5ec72ee984d7adffbdf875d002400,
  0x1b6d7cc8ecadc4afd7e143ed8cb792320f27029032478fa04c,
  0x25b6b27d47f99af2820f,
  0x22f3d745187bd32f945f21fa7d3e747b612f5f4644745,
  1752340414,
  0x51a5f9cdd81738efe097,
  0x1aaed53511593eec1232a4ba368c564e44b05bb0ebe18857b6935,
  0x267a68f1c8fe482739d0cd4c245d3e94eb988a029bf03,
  0xc4a8ac810f9bcd9a1d6e,
  0xb709402aeefd5344a6a9dddf191bc272e15c57e2f24459e7a0fa,
  0x11661e9a67f18d06084f791cb1df819abd1619adaa8b129802ff3,
  71,
  0x19589eff9c7c17f3bc15064ffe6878977b5b56c52ffbaa75ef20f,
  0x25b6b27d47f99af2820f,
  0x13a5c563f5b040bcddc6fb4d22f0907c08933a86db005a83a61f,
  0x3f626cb6724111b16b05ee207c9eea6c83f7d83292ecd,
  0x1b077a9bb2e874ea996a301271cd792a9fae383b22411c4a342bd,
  0x988790835c088d2f7658e225e682f1c6,
  0x61d0a6bb6c640eb994c6332a34af2868252c47bf29202fbe7e597251dd0c,
  0x3105ff7aeb5d74a4aa4ab002ae49ef6c0b89bddb84d25b26b9fe15,
  0xf3db0034510c8375b1f2a184f1843535,
  0xc4a8ac810f9bcd9a1d6e,
  0x29767ec99ae1fd394fb6af8dec39e4dbe367bda992c48e0927a186cb5126,
  0x1333e14e4190d37b80226e44c089aaf5e0b3dd14731c65fa59ae6f,
  0x13b5ebe1d641cc5afd127125e25f5d034b36f2fdfe7f30ad3ce90,
  0x383af559ab42e63891b8,
  0x10c5d93b93f93d8fa65344140daa42631,
  0x9d5e4bb78f22b0adc504f3dc90acbdfe39e0ca91ac45ec22d3da6a7b8,
  0x427acee2b05c8df9b6b88fd0c1d6b94ac2860e390fb4b3420cebadbfb360ae854,
  1752340414,
  0x23699f08c552a92d70e6ac513657f51ec9d828fcbf153a278e7188f887ebd659e,
  0x13402f55d1438f9b0e229e37fcdcfbc98148c43a31ddab1091c3b09ecda21b5d966,
  0x51a5f9cdd81738efe097,
  0x31ff961aa5318f47d5bff9a510a133c0ce307f5a634dbc290e2dc6b7057598a499ba190178,
  0x1605ac007efb7b47ee7c21fec50bea4133c00dae5d9067e76b362,
  0x40da444add3abd1a4f6e3cca4b30b,
  0x832651a5e0893dc07f85bf51d173f080ccc7d48d0af21a44ca1317f022618688fe3886909823e5,
  0xf3db0034510c8375b1f2a184f1843535,
  0x1ba259c4ea7740697a8f6c3b2f44b2193,
  618590858945674]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_1 : XiongPacked.checks case_71_1 table_71_1 grid_71_1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_1 (x : ℕ) : caseMatrix case_71_1 x = Grid.eval 71 grid_71_1 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_1 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_1_1 : caseMinor case_71_1 case_71_1.m1 = XiongDet.ofListMod 71 case_71_1.d1 := by
  apply Grid.minor _ _ matrix_71_1 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_1_2 : caseMinor case_71_1 case_71_1.m2 = XiongDet.ofListMod 71 case_71_1.d2 := by
  apply Grid.minor _ _ matrix_71_1 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_2.p.Prime := ⟨by decide⟩
def grid_71_2 : Grid := [
  [146451344685,2959368,0,2886449,0,13,0,840577338,52,14113,0,0,15114,0,0,0],
  [0,0,0,146451344685,2959368,2886449,13,0,0,840577338,52,14113,0,0,15114,0],
  [0,0,0,0,0,0,0,146451344685,2959368,2886449,0,13,840577338,52,14113,15114],
  [27621774656292,1024005915,0,907161362,44,14887,0,223373575434,2846,2825021,0,0,2179606,0,6,28],
  [71666580528958,906901050,0,692395039,11525,17205,0,258036090157,7956,2966551,0,55,4202782,0,37,55],
  [0x91c0d040633,990906172,0,67187256,12354,2838,0,146569109285,7682,993327,0,35,1059852,0,13,36],
  [8976486043441,104073536,0,154741544,10522,15363,0,232600442903,3335,2949376,0,58,2504724,0,61,27],
  [51901527827227,205131798,0,423764539,10761,9011,0,159736529985,17970,920123,0,4,2042921,0,2,45],
  [24482404182798,874780432,0,137758022,10784,9230,0,181313090584,10775,3621639,0,4,2561294,0,32,14],
  [62895954920206,504168716,0,775557393,15367,11782,0,253457015584,3604773,2964798,0,36,1158688311,40,3093,6692],
  [6614771636492,892863810,0,221713408,7200,13380,0,30133593860,3741445,3154970,0,47,270867472,63,11788,1329],
  [3453490832675,923805498,0,104861477,16940,9482,0,219079655730,663332,332576,0,66,321988915,45,7232,9525],
  [39878923783462,772413191,70,1175589683,3386,8497,0,52599990036,2504457,4134688,0,35,977540124,54,1812,6952],
  [0xc2644200e0a,189154840,6723,738669846,3858,17935,0,104138539050,1966352,67895,16,9,170985784,45,2883,3085],
  [49723526947640,756224293,5411,1043606786,3347,12858,0,77814761786,1512725,472128,2,39,1144260659,8,4634,10046],
  [0xd3b0d410a0f12,164034721086,3083,276005074748,1083,4276541,0,64055293523010,1902354,119676741,62,40,488711486,69,15130,10496],
  [4559796054279228,60535607305,9269,198072671779,8484,597772,0,60521242888466,1709088,421539617,44,28,707541052,6,538,8750],
  [619309088840741,236328387356,8514,189905642002,1712926,1328158,0,75970120386868,988935,554110476,64,4142,658193717,34,1091,11314],
  [0x453e33381a2d1f,168681943585,23,219195713573,3294765,603189,44,73929475427121,606506,808785191,34,17711,1160651074,54,3114,16417]]

def table_71_2 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1140311947,
  71,
  1,
  0x270590413b72745ac419,
  0x98d05b4e1abfb25c6514,
  400297149721537,
  0xb963c8b55b2da20b72a6,
  1,
  0xb8c77156b70adbc13d48,
  71,
  1140311947,
  0x1dfde4caea63ceeab1ba90d4a7b7950bb,
  0x13d39ceb62627fe91313430da34a4f2d7,
  0x1169f90a65878b8eb04eceda34c2d2,
  0x111233e1262d9db89091a5943e2bde4f5,
  1140311947,
  1,
  0x157574ab5c0f262fc2f956b8a6f882,
  0x9fd8046a54981aab1fa1893e55f59f55,
  0x270590413b72745ac419,
  0x21302a64dec4e71c4fd639d02758c018f198c74,
  0x1575357994bad7e49c1bd5b74fccc2,
  0x2782279dfb76959547a12d57102facf252a9a57,
  1,
  0x22804276cb293874536f16a5c9147d303af3f83e,
  400297149721537,
  0xcabcfe0073d1abf90cc0fe0e418526e388d018bcec099fd5c,
  0x8f8f25f48679b6ee4b62a03c48e70bd002d83751dc26fcb66,
  0xb963c8b55b2da20b72a6,
  0x2d7b4665adc0abc8183a5aad6bb30dd87d67e1c1e11c9,
  1140311947,
  0x98d05b4e1abfb25c6514,
  0x1bb3cfa9ee81a4c025e47508d8aa7179b425f0c6c5fd14b3f5410,
  0x27278ad88c458944ddd3ea60e05e0b912bc9ee9a772c7,
  0xb8c77156b70adbc13d48,
  0x1c1a1ba13fd7dab427e075a2dd588748f24f80f52b1d2e268b6c5,
  0x1834b5796494a50915908f55149edddf4b4291a3f7667600a36ec,
  71,
  0x142a895cd1717dc00c270e9e77ec1bc68b897898c9d4ea7755dff,
  0xb963c8b55b2da20b72a6,
  0x163d9273a528e9e956a259926920377411e5ae1b6fb66d6e05823,
  0x16e8f0b00ba14c5d9c9167beba7b297f5ec7c517d091f,
  0x136fba3c545c08b1cfbcb9faa589a6edd3eda03f399e09e20084d,
  0x1dfde4caea63ceeab1ba90d4a7b7950bb,
  0x7e1bf3c524676780b71e370000ca021e29a0836f8919c68f056441de4c95,
  0x5ba76cdc0101504608db526748ecd917fa99df735dd5807b410da8,
  0x13d39ceb62627fe91313430da34a4f2d7,
  0xb8c77156b70adbc13d48,
  0x8b8c239f55ffce5d4b424df9635bcab7e7c9a668de23ac97e4e1d77233d,
  0x6ecff17cac6b7ea2f99c1454479595817006dcf9b3f4ad0711bbc9,
  0x1ce31fe4ef3094b30d3f433e5ff1a948dc3d9438641571ea94c22,
  0x270590413b72745ac419,
  0x111233e1262d9db89091a5943e2bde4f5,
  0x1a3c2e69ebf9cdeaf82f113778c0d83149e7a7c79c7840f427eb8f0da,
  0x259ab5bcec10d28e626f35e81b8863092f5657147bdd940b0a197911b1e78061f,
  1140311947,
  0x2d729cfd8f23ce22d49ba96afb5f982afdcc232b23e1d99a20604f1bc6dfaaf43,
  0x9c766e542b63455b057261907b0dcdb9913b5a3157cf95818f6711312922bdcd92,
  0x98d05b4e1abfb25c6514,
  0x598355951d9d73c2207b09bcc30d3e413862de5629ba22cd3a7aa562cdcfb4ddf11a93e65e,
  0x1d2844ce9b25fa1c66eea49cf41432b08b7dd33bd0467891213b6,
  0x157574ab5c0f262fc2f956b8a6f882,
  0x23ad7f5af53484d15ab8e3b9cbf81293a13f965efe84902890cd91db17f1e4785a6c6c5ea345e31,
  0x13d39ceb62627fe91313430da34a4f2d7,
  0x9fd8046a54981aab1fa1893e55f59f55,
  400297149721537]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_2 : XiongPacked.checks case_71_2 table_71_2 grid_71_2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_2 (x : ℕ) : caseMatrix case_71_2 x = Grid.eval 71 grid_71_2 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_2 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_2_1 : caseMinor case_71_2 case_71_2.m1 = XiongDet.ofListMod 71 case_71_2.d1 := by
  apply Grid.minor _ _ matrix_71_2 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_2_2 : caseMinor case_71_2 case_71_2.m2 = XiongDet.ofListMod 71 case_71_2.d2 := by
  apply Grid.minor _ _ matrix_71_2 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_3.p.Prime := ⟨by decide⟩
def grid_71_3 : Grid := [
  [69192976398,3407931,0,1709850,0,59,0,204670254,49,7195,0,0,13080,0,0,0],
  [0,0,0,69192976398,3407931,1709850,59,0,0,204670254,49,7195,0,0,13080,0],
  [0,0,0,0,0,0,0,69192976398,3407931,1709850,0,59,204670254,49,7195,13080],
  [1121020756794,352989210,0,171840034,30,4384,0,231996802100,17966,3615550,0,0,3934510,0,20,45],
  [24228064204059,1094861080,0,639113022,1590,5916,0,65063498526,14642,1311502,0,36,2890253,0,28,44],
  [19916670700063,3682586,0,1091189002,9542,9523,0,942162988,3612,923410,0,9,4071438,0,15,14],
  [22067693159738,1157636375,0,1092239632,16440,12825,0,21844401976,6416,2693408,0,29,2631694,0,32,24],
  [61744889470212,991699761,0,1124675379,4910,7684,0,129118247734,13375,3810573,0,43,1780778,0,12,47],
  [41872006582561,692206340,0,286661632,9521,8722,0,17719505960,13613,3097924,0,9,2630452,0,65,2],
  [51866479955221,790116652,0,185015820,4374,3615,0,296657371182,4076824,4335132,0,49,974011914,33,4353,15903],
  [0xa0f332e4640,353778749,0,319295534,16677,15684,0,134171334209,3751227,466751,0,37,589773626,41,14865,14603],
  [23115668599808,1040923969,0,17374985,16405,7225,0,168076323619,2041618,4393520,0,7,489695273,40,11319,7967],
  [0xf2d41332735,792210481,70,403453735,9743,3100,0,91186468392,1125638,3935046,0,56,1074858514,14,7948,4369],
  [48667149998342,1027280671,16669,1144787224,7737,13863,0,47380833307,1903395,1187398,35,11,607789066,23,3396,3589],
  [62844719335448,537201214,3874,923346234,17675,6961,0,90414398783,1969452,1443364,19,29,1043275777,38,12800,8251],
  [0x38163d33460b0c,65299482667,10537,283535148614,11310,2695445,0,75875951586838,1917459,318911543,33,63,473697342,9,13851,4896],
  [0x3a161307034226,56591452441,13317,185138353730,12559,2951430,0,3389085057550,1444874,118892562,28,22,1178607116,32,15908,4908],
  [6269631076910387,210925848880,12326,253910847794,4273935,4136997,0,60641770088711,4138037,419772478,4,8964,302654006,17,10266,17968],
  [0x43393832062014,227938277950,825,154739947296,2625314,277765,21,49581994356793,1327922,87822099,21,6976,152109611,51,8220,16388]]

def table_71_3 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1055487045,
  71,
  1,
  0xe39743a1c39c4224ca2f,
  0xc523ee4337f250a83d33,
  372968487742295,
  0xdbca2f8b24379f19e64d,
  1,
  0x5b98946662f053dc134f,
  71,
  1055487045,
  0x113f9a20a270dce5b94e5d40702e62911,
  0x46ed32cb2e7b2ecd395bb9370423b2f8,
  0x16acf41a27485862447aadaf20820d,
  0xb34c8174658a27efb2f696550b94c25a,
  1055487045,
  1,
  0x1981b83f622e593d6add4363443feb,
  0x1eb4038efb5086ee0af47e5d99d62f89b,
  0xe39743a1c39c4224ca2f,
  0x2ad0a660943a18e6b15da63753681db2878de71,
  0xa872cbd2a6028121676ac07e4c5bd,
  0x2efabed3dc903bb26d3c9afd52ed5639e0f3e33,
  1,
  0xc1a54537f89fb88bc691ade5ed0d489a6fecd9d4,
  372968487742295,
  0x10a988f83f828f16874989cf7bf98527fbc62ddc9e8daf6fab,
  0x1617f00def9ba4396840f9c833b4bdd5265328925aba103bcb,
  0xdbca2f8b24379f19e64d,
  0xa28b60b188e6ec95f7674387e2c5759dcf93943eae42,
  1055487045,
  0xc523ee4337f250a83d33,
  0x152a4b0926680a6729715a3460b9ccaf90bd916276159b53fdfc5,
  0x19b1fa08d6b01664e70215de82689a732e945c7c0e694,
  0x5b98946662f053dc134f,
  0x1240380d46b166af1d941b0235fdd65836e606513556fbf1cb1c0,
  0x10380861c8cfc6460128d83e9ad35156da29b53c3ae4dd75f25cc,
  71,
  0x4d83d4651b441b81e6bbbcbab20cdafce5d736e0e50f528c03cb,
  0xdbca2f8b24379f19e64d,
  0xb87e34d038160e8334fea24d5252c67a97199d2b150c7befbce6,
  0x466f9b27adbc45917a0b30659062e7a56c936159d7219,
  0x15e461ef5a4b0257ef3d9af12e87398588afd5c7deea7b38cc931,
  0x113f9a20a270dce5b94e5d40702e62911,
  0x1b656d22232e62cc24efc7cc78647948c8eca1156812cf9874c535342ed7,
  0x7758ebe109beba93d726945e55626ad67510b9ffe66858cb156189,
  0x46ed32cb2e7b2ecd395bb9370423b2f8,
  0x5b98946662f053dc134f,
  0x1af105232b7084873efd555f61b5df2668d450f24c642a84ce9859aaeaaf,
  0x841e0f45693a8f6ba8570441cc2bb05a4ead95617e4d872b21bc3f,
  0xd3979f6a572f5cefeac8ae71ae29afe889bd3466e56c55b8b79d,
  0xe39743a1c39c4224ca2f,
  0xb34c8174658a27efb2f696550b94c25a,
  0x958203347382c7540e40ee4f2dd7710091878f342c0bc18f18f40e7e0,
  0x40f69ef467a001a619fdbd872b8f811d9bfbea95c26d99a7f4d36d59b27140352,
  1055487045,
  0x23f21b9c393685bb80bae8ec2fc263f84ecc88fb8812dfac05936eff851b7828c,
  0xcd5d18f0c7acf0c3c1d90bcb0d191d3e05cafcb5387bac07a575f08e558b089a6d,
  0xc523ee4337f250a83d33,
  0x855a70a6c0c499a8342fcb8588a5ab8d1c809bc1ea759436b39d3dcb43a33d0918e77d23f8,
  0xa67d31c840805e168b30a008f3991041c59b774617da6559f56,
  0x1981b83f622e593d6add4363443feb,
  0x2ef3c993d7aa8a40e6c731691da65451b5253bbd72f1ee748072dde58763e3baaf806998922dd8d,
  0x46ed32cb2e7b2ecd395bb9370423b2f8,
  0x1eb4038efb5086ee0af47e5d99d62f89b,
  372968487742295]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_3 : XiongPacked.checks case_71_3 table_71_3 grid_71_3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_3 (x : ℕ) : caseMatrix case_71_3 x = Grid.eval 71 grid_71_3 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_3 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_3_1 : caseMinor case_71_3 case_71_3.m1 = XiongDet.ofListMod 71 case_71_3.d1 := by
  apply Grid.minor _ _ matrix_71_3 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_3_2 : caseMinor case_71_3 case_71_3.m2 = XiongDet.ofListMod 71 case_71_3.d2 := by
  apply Grid.minor _ _ matrix_71_3 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_4.p.Prime := ⟨by decide⟩
def grid_71_4 : Grid := [
  [86621034789,2171965,0,1258789,0,39,0,1142958105,15,17217,0,0,9733,0,0,0],
  [0,0,0,86621034789,2171965,1258789,39,0,0,1142958105,15,17217,0,0,9733,0],
  [0,0,0,0,0,0,0,86621034789,2171965,1258789,0,39,1142958105,15,17217,9733],
  [25440252074008,974325031,0,939528502,65,7741,0,116689407251,2873,2370849,0,0,729122,0,33,49],
  [39695148855108,86378816,0,486614809,10247,545,0,26058298182,1579,3674121,0,64,1850948,0,38,27],
  [60620024457750,1109789997,0,18627398,17449,2352,0,280012403249,15382,2035226,0,52,4009256,0,61,34],
  [29811622544415,169084939,0,318772488,574,277,0,52095555630,1566,4013347,0,60,663357,0,3,54],
  [44097088063268,370295556,0,874909711,17160,6210,0,297175756072,280,132609,0,22,3943452,0,1,8],
  [40974864156727,843121195,0,1092626482,10004,8993,0,258640260919,3331,4591147,0,34,134695,0,63,57],
  [0xa371e0d0042,893337099,0,707669509,15664,10260,0,258353399064,3285539,3358986,0,8,1009128508,42,2313,285],
  [0xb09220f2218,187629830,0,1077742861,10033,4367,0,236897714458,2830090,1119510,0,12,155528984,52,3116,6468],
  [3501357466371,673386805,0,956370688,14896,6463,0,47900864258,1123622,2891521,0,30,1059529746,12,3334,8492],
  [72851239273012,742799651,70,370025734,3636,315,0,296741254933,1058352,855342,0,24,87820060,18,13825,1593],
  [35245577079090,34933529,7947,876753165,10790,13616,0,258186222630,2893613,4134445,7,13,187842595,12,15874,17938],
  [74836101175566,1010316339,5958,84082986,12300,7456,0,146335139372,1706523,1052224,51,37,589643834,48,5939,10811],
  [0x24053406260317,292982042420,13625,65502587651,16188,2892609,0,42971870148676,604960,874196760,28,64,184565313,6,7218,6975],
  [0x73143373c4524,125631798539,13589,292061850687,17152,3154736,0,54035203035458,345157,305609498,28,61,405473292,41,13629,2320],
  [5119404037583932,146182254357,7976,150629651242,2035781,2620,0,60610581236525,602436,826213128,7,1793,53089814,20,11027,1329],
  [7619650629146903,292260228118,7696,21730366743,3358780,2834451,39,43131171123256,4595004,470745098,63,10008,455616256,10,7716,17920]]

def table_71_4 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  360421471,
  71,
  1,
  0xc2f3d43719d3be7620e9,
  0x3f89861db3dab1ca03a5,
  0x73d42dbc1087,
  0xf1f18dc0096f719be205,
  1,
  0xb9171d963b510a5a3a4e,
  71,
  360421471,
  0x16a306c6fd5e4ed89a569dc3488033df7,
  0x10df10f339c69d122a318c4e1fe44cbe,
  0x749f20e3a6fcad9d93bf04a5866df,
  0x185a0dcd21594ac9b02cf2ad24ccb4eff,
  360421471,
  1,
  0x1bf01e968100b80935384459e1beef,
  0x14361347566c7c8e47ac7e0f6d4a5fccd,
  0xc2f3d43719d3be7620e9,
  0xdcc942c6446a0fda8d97ecd2f1d10536e1624d,
  0x15755514bee1013bf94df196784aae,
  0x33ca6f5a2b9b02c43a991a55ed2a2e3e9fec2a7,
  1,
  0x863a9fc37f05edba886a0e4d710779abbe25cf75,
  0x73d42dbc1087,
  0x148290e48b674aa21dfa0ad25a179bc642881e53517d82a8ab,
  0x1a30d49f0cbca1a8b220b86cf4960b87df67a0c5f483f159f1,
  0xf1f18dc0096f719be205,
  0x26a3dbfed19c8de85721d20b502cf2e7e5cfdacde9aa,
  360421471,
  0x3f89861db3dab1ca03a5,
  0x155d42a99db3e2400c00ec44877d06b721f035d1784fc25da7b32,
  0x37dda33b0494d651e69bf656525d9cdbf92d0de1dc851,
  0xb9171d963b510a5a3a4e,
  0x1bf43aa92a99ecea8b87b8ae5bffc02abc4d3c3623301ff19b2f,
  0x1667e324453bd83b1fedccd6754552fd58bf121bf18c1e3efe4dd,
  71,
  0xd2ad9230782193e71e0b0c153c10a653cb7e07d9ab1a59bc5919,
  0xf1f18dc0096f719be205,
  0x12d7f4b310ad107a48777c6daf979faec0469bb8929143e9f845e,
  0x2e5df25ed6c237be34e629fb0a544366bdb8f9eb5dfad,
  0x178af6e942f70db2988b7dcd3c098ce4aded3fbc60886ecfdabb1,
  0x16a306c6fd5e4ed89a569dc3488033df7,
  0x81a583d5ce54ddc8a38c7cdccc9f8cddf7f85d42dbce202606e2e734486,
  0x265cf010378e5659789c511a5ae96b3dff057c5c9b1285ead6fc7d,
  0x10df10f339c69d122a318c4e1fe44cbe,
  0xb9171d963b510a5a3a4e,
  0x85e15092375b195f97b5f2e6f94fd003d0242d0523090860676ee2dcd4ef,
  0x90e9e7ba789f4d7ebed9a16a612a4fe7b6cd73b60753efed7b8c15,
  0x14ccc825f35bee7f131e7b63743540ff6a765be98e0e4b456119c,
  0xc2f3d43719d3be7620e9,
  0x185a0dcd21594ac9b02cf2ad24ccb4eff,
  0x68e633d0543a0fdb288c0d125694a402bba87c46226ef210ea22d64a5,
  0x297c15b2547eb55c641aca151db787521cfb8033b118677a818aa79f730f1be9a,
  360421471,
  0x13124834b02ca3e8e677533515183fb928c6ab2c0e22615b5854736a8ac9b1872,
  0xfe3d10727d4bffdd1f77e972d50a45e47ba63bb5da82e7ebab188a14860ce56aeb,
  0x3f89861db3dab1ca03a5,
  0x68784af2b67b8f6cf071cf37c081d38f9437d051ebcf20a8298dea9d816621b6d556cc4c70,
  0xf7d262fcb32e778f28dbf03a3077d80e278f82de058d917c189f,
  0x1bf01e968100b80935384459e1beef,
  0x17d52893323a90f7af399c3882b4a8c884fe0c6653b755e2e509751482c7eee1d6610199bece28b,
  0x10df10f339c69d122a318c4e1fe44cbe,
  0x14361347566c7c8e47ac7e0f6d4a5fccd,
  0x73d42dbc1087]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_4 : XiongPacked.checks case_71_4 table_71_4 grid_71_4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_4 (x : ℕ) : caseMatrix case_71_4 x = Grid.eval 71 grid_71_4 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_4 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_4_1 : caseMinor case_71_4 case_71_4.m1 = XiongDet.ofListMod 71 case_71_4.d1 := by
  apply Grid.minor _ _ matrix_71_4 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_4_2 : caseMinor case_71_4 case_71_4.m2 = XiongDet.ofListMod 71 case_71_4.d2 := by
  apply Grid.minor _ _ matrix_71_4 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_5.p.Prime := ⟨by decide⟩
def grid_71_5 : Grid := [
  [74158055464,3736622,0,3613971,0,70,0,1008476453,41,5919,0,0,4638,0,0,0],
  [0,0,0,74158055464,3736622,3613971,70,0,0,1008476453,41,5919,0,0,4638,0],
  [0,0,0,0,0,0,0,74158055464,3736622,3613971,0,70,1008476453,41,5919,4638],
  [63866970912806,674111513,0,354422320,20,6432,0,4882828321,10773,3676697,0,0,4529923,0,17,0],
  [26465706851384,136131852,0,725616651,9477,2323,0,245853537039,5898,1385758,0,66,2232366,0,63,49],
  [22012513169459,574822144,0,570822918,3900,7730,0,202807129622,5682,2112277,0,21,4603651,0,47,66],
  [36571899181095,18486558,0,637862941,828,9251,0,69562218815,4403,1385030,0,61,1255477,0,4,15],
  [24426119050246,672340763,0,137891892,2322,6933,0,5406800431,10547,3815490,0,41,3159552,0,39,23],
  [67307121934907,658449686,0,103297856,11331,15147,0,241243402543,806,397634,0,19,4398865,0,27,57],
  [51849835853834,12050,0,607658289,8459,7237,0,86639841810,2696986,1840927,0,49,288900656,13,7460,15686],
  [75016083543581,422126618,0,624172822,15911,320,0,236627886653,331290,856106,0,6,154930481,20,1859,12587],
  [0xc213932271c,321787453,0,775042365,1552,16442,0,824051205,2755348,3818518,0,69,556476182,59,533,3618],
  [39720211975683,692334899,70,473903917,3098,5916,0,47900206352,3618595,1390658,0,64,473839932,26,1597,10808],
  [60491175237702,658318598,8752,620903453,1308,10757,0,120494768707,4528956,935190,5,21,1144129604,24,11537,7959],
  [18971576506652,1077150267,12090,403976451,17418,11523,0,99828116269,273178,1786436,9,44,520881989,7,8245,2817],
  [9329653521660211,245536795952,2060,155057728832,1546,3938858,0,66164374714408,3409193,389889538,68,19,605105152,52,7426,7970],
  [0x2a00121f27160e,35051478027,12849,86117585731,9734,3751432,0,62951842842627,2764094,1143672869,70,65,639910722,49,9731,15379],
  [0x7232625290d36,107392090919,7194,77645365305,2236936,3344130,0,49637577064457,2170145,188422188,25,1317,840963351,34,12589,3350],
  [0x2833333642342b,112122334253,16695,60718522658,1710861,2964783,19,67160707047687,1706011,1160185145,22,2056,169747714,52,9235,15168]]

def table_71_5 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1417333218,
  71,
  1,
  0x79e5f32d6b3c964a2b08,
  0x1eda9cb880f716890fa0,
  500330841727528,
  0x49a27114b9ed67ed7ccc,
  1,
  0x59e0ac7d087f66be6593,
  71,
  1417333218,
  0x1b93247e1778ec8ef6d1779686dbf63c,
  0x1d46c010dfbe4e486880cfafd99d15387,
  0x33e66b2645f20fae42de3acb376a6,
  0x4de4e8ceb634e433c0a6f9b7e8df78c2,
  1417333218,
  1,
  0x880b95d76e43986332f57cb3e6632,
  0x2352171c0507b4e6cf8c6c0f92ddea5f7,
  0x79e5f32d6b3c964a2b08,
  0x6b36aed8f4ccd775ed7f0f4a57c824b96c9388,
  0xa20462a28edddaa9898c2ecceb7f5,
  0xf3cc15dacdb612ede9d6d5588def19738ace37,
  1,
  0x8cf46e4ac5ac75736b57d5ede1f329e28c0ef40c,
  500330841727528,
  0x5c6905b7404a56c82b312354b8e331859f9177e97484068fd,
  0x1722c1176d9eab13a87ef7709ab87e9082d723d84097d7e00e,
  0x49a27114b9ed67ed7ccc,
  0x4326dba79c94cde14562b776e05f1cb9cc4760998000f,
  1417333218,
  0x1eda9cb880f716890fa0,
  0x1ec89db2bed5daad21123d1e259c0e778f092f6f1dff525e817ac,
  0xb283f6e880ba221676a7ee244319428788c9d5511220,
  0x59e0ac7d087f66be6593,
  0x4523071759cfc0be7fa5f0af8ba1c794f88e3fe393054f5df6cf,
  0x1af88be882f4354724e4345a1b27f38b76d71dec66a54c18d9407,
  71,
  0x11d58c68cedef13fa218e048693d9b6ec414fcc8a78674427d78c,
  0x49a27114b9ed67ed7ccc,
  0x6d5ada6036609f57a8f0c0e671eea698b7600bf2f5972ca1cac7,
  0x51078eafb846c0e980725b9548ec1c6bccd2145e883d9,
  0x731b86b85ac0c07a03cf963168e199208ec30e8e703950d3646e,
  0x1b93247e1778ec8ef6d1779686dbf63c,
  0xbb694ed1949a68fde0ea52fe7c66ae87267434e8663a60f590d4ac4171b9,
  0x11129bdea3047d7e3c566b5624de8a0db90c0bd137b83b21e5aa44,
  0x1d46c010dfbe4e486880cfafd99d15387,
  0x59e0ac7d087f66be6593,
  0x4004b2dbf33c26d546f1f445878beca9761af974ddd29c08bf8c41134ff9,
  0x2a9f27d19246a7d2ada69cbabf8adfd74a00d4e5ab507b12271bbb,
  0x94ad236a2392eef0482a0414adeeedec915b506e7ec54c9690d9,
  0x79e5f32d6b3c964a2b08,
  0x4de4e8ceb634e433c0a6f9b7e8df78c2,
  0x6e2502f5d15a1de1c6b908729e584c9feea67390a88c4bed5208a732a,
  0x2dda578c473049160b2339ef381b783c8e76bac2d76d8b65750f978c8d9e98353,
  1417333218,
  0x15d01205369e7cc33bd52edda24bbe0b846f85d86577bde28db390f2b30a0747,
  0x447e60ee528ae0858be009dc1cbda41392e02191c3992036e8d416a70d8826dcaf,
  0x1eda9cb880f716890fa0,
  0x52d01f32eadfea5b14446202a2778a3962c7ba929d996c52a4d273cdafb90a9ad000eec5c2,
  0xcc9b641b2592a6f1569fe29cd3ff34f6bd376879b1763ce7ff09,
  0x880b95d76e43986332f57cb3e6632,
  0x280a4f3c95fe95d3afdde031e7a05230ebb62af7eb475e6910c27907bea985cd333486328a644a3,
  0x1d46c010dfbe4e486880cfafd99d15387,
  0x2352171c0507b4e6cf8c6c0f92ddea5f7,
  500330841727528]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_5 : XiongPacked.checks case_71_5 table_71_5 grid_71_5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_5 (x : ℕ) : caseMatrix case_71_5 x = Grid.eval 71 grid_71_5 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_5 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_5_1 : caseMinor case_71_5 case_71_5.m1 = XiongDet.ofListMod 71 case_71_5.d1 := by
  apply Grid.minor _ _ matrix_71_5 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_5_2 : caseMinor case_71_5 case_71_5.m2 = XiongDet.ofListMod 71 case_71_5.d2 := by
  apply Grid.minor _ _ matrix_71_5 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_6.p.Prime := ⟨by decide⟩
def grid_71_6 : Grid := [
  [34746007823,142135,0,2361866,0,28,0,856305960,59,4361,0,0,4413,0,0,0],
  [0,0,0,34746007823,142135,2361866,28,0,0,856305960,59,4361,0,0,4413,0],
  [0,0,0,0,0,0,0,34746007823,142135,2361866,0,28,856305960,59,4361,4413],
  [41885209275419,940062736,0,285944097,16,16959,0,35115311423,2820,3288638,0,0,1972036,0,55,49],
  [1323453979671,557336081,0,993277200,14100,9781,0,107645764909,4886,3284514,0,6,343109,0,19,28],
  [0xb03081a3e22,1175591684,0,690433569,7480,17213,0,43792337725,4098,1379072,0,69,1651240,0,11,29],
  [75059773185547,1006898983,0,856362296,9516,12559,0,168142900037,17155,4537102,0,66,3285052,0,61,52],
  [44079773713423,1092695618,0,2167063,8990,6175,0,257800344383,5958,1645072,0,49,4004894,0,58,61],
  [8873839900686,1178678540,0,1111633680,16961,7746,0,43021255436,529,398903,0,64,4275227,0,3,60],
  [33076486876457,927142683,0,1127562762,13126,1040,0,26105485360,3540744,3683590,0,54,473641027,46,8507,15385],
  [7709922178344,721956674,0,138751017,23,6920,0,82376997183,536835,2563109,0,19,1042352193,32,17421,293],
  [0xd350c0e4338,303906838,0,772869397,12831,15,0,250166253364,3097889,1318413,0,64,455093536,23,2310,17477],
  [27715829959465,202916933,70,637807649,12068,4403,0,133634658372,593699,459071,0,28,874980101,18,10526,2619],
  [8908871439675,672931591,4165,640491839,4932,3884,0,86539509057,2367037,1120525,65,61,470360605,5,8483,15412],
  [9935064798503,1093415732,13588,185140492,12305,3095,0,5104742951,1452329,1379336,60,18,305409844,11,1566,17731],
  [0x251e071b462146,48321412669,7210,43002966081,10811,2826286,0,35235929529406,3550730,973553976,25,44,52307012,58,10038,7186],
  [9608653610029858,258872588590,6960,262782198280,7485,1839387,0,43181637046021,4132113,222430022,52,4,19085062,64,14594,2861],
  [0x2b4017180c2e37,237298133315,13107,77897144588,1064479,148033,0,19869240267019,17158,992101903,43,16657,708903943,39,16406,10048],
  [0x73a0b412d0d3b,262229136922,14632,237011872794,2233365,2102064,29,32040827094816,3545632,17039937,41,1308,805572671,4,17417,8742]]

def table_71_6 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1756990385,
  71,
  1,
  0xa2ae8264574f9579f07,
  0x460f159db4b474e9bf51,
  627581333597795,
  0xda4a0df63ee52d5cedb,
  1,
  0xa32f77b7ae0b0b78e80,
  71,
  1756990385,
  0x1a92f85414ac6b25aad70bacba8130585,
  0x1196fe8843aec406a5e41688fff03a002,
  0x8190aca8ede7e846ebf441ae36581,
  0x1159fd7bf85abc09c0b753bf3fa0fdca7,
  1756990385,
  1,
  0x138424bf527f5454e9d4038aca13f,
  0x1d3b7181f9efefedac7e9a99a3b8a02c4,
  0xa2ae8264574f9579f07,
  0xf37284130a832fe018c63fd3decd610c83d0ee,
  0xd0a37d55172ec8fa5cdeddb72c94,
  0x23553b48ed13b799b84256252a2c00cb0634b4,
  1,
  0x13673b4126d117e8ab4ac402c8e8ac025e833002,
  627581333597795,
  0x147f5d1fd3bc4dd609e732563ebe60566406ac8a8ef6b27e93,
  0x25e8e5d7a9bde069f14775e78fbe82e30160a8a62f5883bdb,
  0xda4a0df63ee52d5cedb,
  0x28588773992e28f3097aa9db6716208f239fd717c595e,
  1756990385,
  0x460f159db4b474e9bf51,
  0x1ecd8ebcaef711d70e12ae33eea45047cd6d98d63a39bab4f7c69,
  0x27cc667c0251b6e9d7377032f0ba8d9e1033e1b9197df,
  0xa32f77b7ae0b0b78e80,
  0x206471b0334442c4bc55d8af941f7865d53af99e18148745deee3,
  0x6ce8a4779d130f2674133be64fd3e1a856c9d21837f1573071f9,
  71,
  0x1c493b76bcc645acbb8715d84c95c88a1b0b663df43b64eb9da41,
  0xda4a0df63ee52d5cedb,
  0xf21ae79037aa5717bbb4397cc36bcff01027ed8dffbd338e19d7,
  0x430e1ca71f2fab3b30804bbe0b238c3a5ef6584d31fa6,
  0x68c46cdafc89b3238c9dc3040a97341375a0a72e1b66f0e55cfd,
  0x1a92f85414ac6b25aad70bacba8130585,
  0x7164ae5c39f7974a21842f48b30412c4cf18fb390bab795d7c5507f349d6,
  0x2a9ef06486cb2a0fc410c914363ce4b285f88a0b32e5b2e1d2beaa,
  0x1196fe8843aec406a5e41688fff03a002,
  0xa32f77b7ae0b0b78e80,
  0xdc901504665a66b3ef905e0793ec52c7a82a32ecb4ccd0abbe9909cc107b,
  0x44a027628fbe4292aeab865e974a483cb2e262808d6f4ed1467c0,
  0x1f7fe9832bd3ee6c95d88ee8b2cba4b08137499e384d900d91cae,
  0xa2ae8264574f9579f07,
  0x1159fd7bf85abc09c0b753bf3fa0fdca7,
  0xd24268110540e5f60ee3582bc23954747c1c7b712042df6e473431fc,
  0x19a5eb0c958646fa7d9b76c19961665d5f078a2f4dcfc56d7cd2070090da9aabc,
  1756990385,
  0x157a22275e9d879ee22f608044decac1f9a1b571dc64de0858fe9aedcb832a6c3,
  0xfe3c9118218f75b98cecabd624a2e74c7e54bc8b9524da04be6faa64289e6d9e63,
  0x460f159db4b474e9bf51,
  0x18ae25d7e1d5b1248dafcd3d84aae7153117b243ea75373e39bb929679d9d2a1ad53e11ec1,
  0x206082745460ed7400f7cd98ad70e900a4054d6d3ce7c160d1393,
  0x138424bf527f5454e9d4038aca13f,
  0x1749082b8dba9b6a5ec75b527d421e9e702f17502b1193dd246ef20cad3b882e032d85eb7d27ee4,
  0x1196fe8843aec406a5e41688fff03a002,
  0x1d3b7181f9efefedac7e9a99a3b8a02c4,
  627581333597795]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_6 : XiongPacked.checks case_71_6 table_71_6 grid_71_6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_6 (x : ℕ) : caseMatrix case_71_6 x = Grid.eval 71 grid_71_6 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_6 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_6_1 : caseMinor case_71_6 case_71_6.m1 = XiongDet.ofListMod 71 case_71_6.d1 := by
  apply Grid.minor _ _ matrix_71_6 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_6_2 : caseMinor case_71_6 case_71_6.m2 = XiongDet.ofListMod 71 case_71_6.d2 := by
  apply Grid.minor _ _ matrix_71_6 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_7.p.Prime := ⟨by decide⟩
def grid_71_7 : Grid := [
  [69495237424,138525,0,1197109,0,37,0,940249357,60,7686,0,0,9752,0,0,0],
  [0,0,0,69495237424,138525,1197109,37,0,0,940249357,60,7686,0,0,9752,0],
  [0,0,0,0,0,0,0,69495237424,138525,1197109,0,37,940249357,60,7686,9752],
  [0xc1746181016,1008019976,0,103817509,51,1810,0,202536862979,10787,3161615,0,0,2885174,0,51,19],
  [46312938483265,152251715,0,134809614,15635,10022,0,167908348735,15165,4472128,0,63,4330816,0,24,0],
  [60726830441522,893589567,0,17909257,16401,8484,0,275097074713,791,2033217,0,37,3150111,0,23,34],
  [47310240891947,505822218,0,909457466,9752,14351,0,254561168454,554,1513246,0,2,1970711,0,50,2],
  [38582548170802,1007361300,0,839784962,11533,6214,0,202705472275,24,1966646,0,36,1911586,0,45,2],
  [60662504698395,673070089,0,824770618,6672,5926,0,236727578137,17164,3283488,0,35,2295357,0,34,51],
  [45367742900770,893525817,0,1077362970,291,9764,0,90986974988,475145,4327956,0,60,908866571,25,8711,7700],
  [50813995328279,1111897926,0,305217090,1330,3894,0,39481119045,1981730,3675929,0,26,993264913,68,6149,4395],
  [43096441239555,302725423,0,1010631699,6414,7980,0,35267280938,2496566,4133182,0,11,1175596289,23,546,7944],
  [60520505087769,289619722,70,218701584,9267,12841,0,164118211122,4472625,3213105,0,35,973801514,56,6694,12294],
  [0xf0b18163928,168034628,2567,889535029,4637,5155,0,116688422671,1522722,803627,8,31,772607248,5,12866,16700],
  [36538280708359,606939702,17206,170788408,2100,9510,0,274932762904,3292477,1060137,11,7,1058092599,61,4109,8992],
  [0x331f15193b3801,284425521967,8714,60519431491,17422,3219767,0,2251454815024,3676466,1127093013,13,8,975898144,7,11293,837],
  [0x2c132a0c2d1011,47466949687,15382,112343459389,8511,1313845,0,26612036796997,2366257,390152492,48,49,824782362,64,12076,53],
  [0x3e1c4328280d28,220087265837,5143,43507531808,665402,3817536,0,8805322989862,1259798,856623401,16,2101,390400546,31,2050,11546],
  [5911069340286779,159216701200,3118,133683682871,4270355,800051,48,46361035020329,2562621,537660700,41,13346,404821054,46,38,9274]]

def table_71_7 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1362216349,
  71,
  1,
  0xb89b608c719ce162367f,
  0x1b4a08d0e2d12d385842,
  482118950759709,
  0x102f3e86b333f596ef8b,
  1,
  0x60e017e6396c26edb51c,
  71,
  1362216349,
  0x17d0d391d4c8feea52592334e9e00fef,
  0x221bae46141d55daca5cd5cf5130d5671,
  0x2d6b823b21ec4b0334da6a0efc2c8,
  0x197060253d52d609238f0fb2a438fe670,
  1362216349,
  1,
  0x19f82552a3365c5ad7e13b07f2959,
  0x20cf02bc8ad6f7f3bb2085450874875e,
  0xb89b608c719ce162367f,
  0x5ed397f4fdd7569eff6da017069c42b55dcf96,
  0xaef938335d690127b1ed627af6400,
  0x2c2a00b26ce67176a568cdcf2145dcd52a19df,
  1,
  0x9af64701adc1964f9a9502848a593ccdbdcfd2e6,
  482118950759709,
  0x158895f3959bf8398637cf2565bda843866aba8476b1635b86,
  0x22923f8af414d6d5bb059df13377731ca4efae8884e8d7bf3,
  0x102f3e86b333f596ef8b,
  0x4e3e8c8b5b872bb639f4cd6c017464340e522c9d8f879,
  1362216349,
  0x1b4a08d0e2d12d385842,
  0x17cfd0fdc10615af6efd83ee96ef59369363beb109eb8f4efdb78,
  0x3a5c77867766e560a71393e3ca16ff60dd8dc23671426,
  0x60e017e6396c26edb51c,
  0x133f0e81668b29305d4ea816f3289598f873619ae10b2e71667d5,
  0x21692203fafc532a17c90421bc3b0b51579c7f56d965339f90d9,
  71,
  0xc55815f43794278e6f1d813b892bd61a52746f17be7efb9b4037,
  0x102f3e86b333f596ef8b,
  0x7b3854f1646c5089f206a3c54697f27e641f3540ef0c6f293637,
  0x4b37de93fb5743e553fba17e4d7e713c0c98b3d526e2,
  0x1225ec126262ea7a8bad5e612577d6840838884ada61c0fb6fb58,
  0x17d0d391d4c8feea52592334e9e00fef,
  0xddd888f97d98bffac703c84f336173834371ce6e1b3a35d2de5b0dc3dced,
  0xef0e7c16f86f7241a9bad7383fae51357589fb4c4f8d7b6d4c758,
  0x221bae46141d55daca5cd5cf5130d5671,
  0x60e017e6396c26edb51c,
  0x69c254793e97e4d5f267c3400537d72d03f86239eb536a8a8ed5e72c0958,
  0x66970df95eab919b9334cfee2b1542eda72a66ade3dd0881c8199,
  0x21fbe9194a1505a0ea7c69281a8b91ba4b70cbe96e804f048d24c,
  0xb89b608c719ce162367f,
  0x197060253d52d609238f0fb2a438fe670,
  0x78a418a65fe345cefc34fb85cad2ed0526d551d76aa0c4a652639d088,
  0x45633e6700d59ee21e3a1942fcb4d61a4a6cdfd7d33bb4b8013c9341b1f1c952d,
  1362216349,
  0x446d0322956106e291511c47aeaf1d71e7d635c59d5febde4b01dfd55bc3fcfbd,
  0x10ce0b267b18968f266d6a56132adfb1b59d630dbc799945c3d0d8ca089b5a5b6e6,
  0x1b4a08d0e2d12d385842,
  0x22a161bd2599d1866f577c26909213c21dc398840706cb32af999b214e80b0018f4fb4f892,
  0x59709b54f6dd0c561681ff9a69ac62b636ca4d416d25726b4247,
  0x19f82552a3365c5ad7e13b07f2959,
  0x11e87edcb65a6ab9fb786194d8f8ad1238c592b4c953890d6e50e4ce59198a99faa399415013709,
  0x221bae46141d55daca5cd5cf5130d5671,
  0x20cf02bc8ad6f7f3bb2085450874875e,
  482118950759709]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_7 : XiongPacked.checks case_71_7 table_71_7 grid_71_7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_7 (x : ℕ) : caseMatrix case_71_7 x = Grid.eval 71 grid_71_7 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_7 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_7_1 : caseMinor case_71_7 case_71_7.m1 = XiongDet.ofListMod 71 case_71_7.d1 := by
  apply Grid.minor _ _ matrix_71_7 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_7_2 : caseMinor case_71_7 case_71_7.m2 = XiongDet.ofListMod 71 case_71_7.d2 := by
  apply Grid.minor _ _ matrix_71_7 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_8.p.Prime := ⟨by decide⟩
def grid_71_8 : Grid := [
  [219131349778,4076581,0,864546,0,3,0,218446644,70,9244,0,0,11048,0,0,0],
  [0,0,0,219131349778,4076581,864546,3,0,0,218446644,70,9244,0,0,11048,0],
  [0,0,0,0,0,0,0,219131349778,4076581,864546,0,3,218446644,70,9244,11048],
  [42972070689079,692192522,0,554648350,34,11068,0,287898145066,4161,3227717,0,0,2954534,0,68,48],
  [31959577145868,890050051,0,102319666,16386,2572,0,112508944385,14115,1259574,0,28,3147562,0,43,20],
  [38689202119981,893788673,0,235276868,4390,3089,0,111891521568,10011,533523,0,3,1524742,0,12,45],
  [29923712181544,588064525,0,524551711,5382,6956,0,223875181071,13335,1260560,0,58,3417860,0,12,43],
  [0xd0b3e124644,857089832,0,959317563,12811,11830,0,91170162191,3380,4136735,0,13,145210,0,42,60],
  [0xa3e43043518,171837965,0,20391999,4124,16155,0,107930919993,6403,10024,0,7,2967040,0,51,54],
  [62870135653138,370420007,0,168034333,6204,8964,0,279189796410,991788,2639140,0,42,37624072,25,2861,11588],
  [8887129222411,775291707,0,454764308,8494,10006,0,271172576786,1835015,4327192,0,12,1178744074,70,7708,3356],
  [37409685717793,739313152,0,272308801,2628,10558,0,95581053205,4260894,3538998,0,65,944046615,3,6158,13630],
  [38723947020582,776225297,70,822815551,9536,3337,0,108418834726,3674383,3488579,0,55,1159018300,52,15412,6660],
  [66095372108347,455677448,1807,808850229,1053,4659,0,214903030057,3752473,71459,43,43,169755182,48,14113,3085],
  [34274377206275,1142818616,13570,436477231,3883,822,0,112258652700,339970,3345187,1,53,910360875,6,3362,2068],
  [0x3c2614263d4141,81722094107,2336,202789093700,16146,3089670,0,0xc1337432913,330010,1108362304,35,45,185150729,29,7970,13885],
  [0x2e1132372e3729,296454210615,15369,43923603747,12073,664601,0,72834744792080,3556417,138225664,44,3,1175274301,36,16160,17169],
  [0x81d25242e2626,52365116957,17447,219550777628,472898,69688,0,33174380748848,476710,87894790,12,11061,671691043,51,11070,1092],
  [0x2e252c3e1b171a,220204042540,2605,21998276156,733249,2440227,68,23244617361964,1187360,17510977,32,6951,406329103,7,17724,5176]]

def table_71_8 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1307813135,
  71,
  1,
  0x4b1d27de9fddc7f7a3da,
  0xbf19dc809248798046b0,
  463910668096735,
  0xdb863f52766893897b8e,
  1,
  0xcbd54993de93c47788d4,
  71,
  1307813135,
  0x155793143ee00477ae292877a8788679b,
  0x1d447aabaa5987c5d0e8738920803e629,
  0x15de0acc9a11df57db773f1a6510a0,
  0x1676eb55e032bcc22e7a880543a501366,
  1307813135,
  1,
  0x19819de6683e3afd383f7d860050f8,
  0x93469eaf4d7326d920c3746c261aafb2,
  0x4b1d27de9fddc7f7a3da,
  0x2980dcd27bec3ed3f25c97f527f7cb9866a9765,
  0x177c1caa102aa3aae055f6f2177794,
  0x2eebf778181a8c2a85c50cd10167a7646a87b2d,
  1,
  0x1b70d0bada4e200020d66e3b32dad53cd7e89c62,
  463910668096735,
  0x16a4c4674319132d19378887b7913ff81aa743717edf5c71b3,
  0x6fb6e027a716baac636191504f26240127fc9928c6bc5f974,
  0xdb863f52766893897b8e,
  0x4322b89f4024d264bf8c7e6d97317f884c827f5a35cfb,
  1307813135,
  0xbf19dc809248798046b0,
  0x1d1abc256945aa743579e3b23505ea2a05b018a9f49f69c847e66,
  0x3388f4c1fcf9dfd39f291084e4a8ff3c125a9d23b5cb6,
  0xcbd54993de93c47788d4,
  0x331d8182bdb337c2628af3bfab21cb1d3ac21a118fd5a26f73c5,
  0x1f7b9a5ed4047532571b400e6c1a950d1091ef4236ad367a2d896,
  71,
  0x2ecf0ed12a437e220893e4cd28b91f43a01260be4fbf1dc05beb,
  0xdb863f52766893897b8e,
  0x1b12d03dc1ca8f68b99378a6afd57e016609f56a723adad9a4142,
  0x151b55d2387043e604ff7b590240bd532e9a47e59f388,
  0x94a96a64b7ca49f69c65dcc9e37f1e853300c4425f1cb098438f,
  0x155793143ee00477ae292877a8788679b,
  0xbc094acf9f01edc5e16a0e3f5917f01dc13e6046a4d0b290cc946c473e18,
  0x7317e532267733b1725f6952bccd97349b31fdc6bd8dc98df33f59,
  0x1d447aabaa5987c5d0e8738920803e629,
  0xcbd54993de93c47788d4,
  0x2401fcce7a868197989ba5193337940fb3a73db774d0d1bbcfd25d04d001,
  0x841d849809d67595f5ee1891f00ffafea127b2ee4c53056723448f,
  0x913817082b190d12048cb6f024695aa191695714b387710d1856,
  0x4b1d27de9fddc7f7a3da,
  0x1676eb55e032bcc22e7a880543a501366,
  0x14fc70928189a592a507118f9f036a546cf3bdb6931a9305c119fd176,
  0x2c3ff7f6f638ab82d7999865155ca68707647ae23003b27e59cddd93cf8377240,
  1307813135,
  0x274c677cfd9dde1b7b9b25af45b831546febf0d00a1cb44cebd148f3c741f5d0,
  0x11b884cfcd0fcec041a1d31ef7b87aa83b44cad4dd82720b8dd0feaa6363652cee5,
  0xbf19dc809248798046b0,
  0x2841c47077d0847ed764bc69668630159e43b155aed09d2702358e3b4a174268f494dc0fae,
  0x169223f2156d8a6c522986f216342148be70935b12fd13c7e4563,
  0x19819de6683e3afd383f7d860050f8,
  0x21219b150deaa9e6325fd307f28abe4e551d1194cbd715cd4249471ecdf5106ba8144b09dfb9de2,
  0x1d447aabaa5987c5d0e8738920803e629,
  0x93469eaf4d7326d920c3746c261aafb2,
  463910668096735]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_8 : XiongPacked.checks case_71_8 table_71_8 grid_71_8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_8 (x : ℕ) : caseMatrix case_71_8 x = Grid.eval 71 grid_71_8 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_8 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_8_1 : caseMinor case_71_8 case_71_8.m1 = XiongDet.ofListMod 71 case_71_8.d1 := by
  apply Grid.minor _ _ matrix_71_8 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_8_2 : caseMinor case_71_8 case_71_8.m2 = XiongDet.ofListMod 71 case_71_8.d2 := by
  apply Grid.minor _ _ matrix_71_8 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_9.p.Prime := ⟨by decide⟩
def grid_71_9 : Grid := [
  [77712671518,335674,0,2563598,0,42,0,591139860,10,4139,0,0,5434,0,0,0],
  [0,0,0,77712671518,335674,2563598,42,0,0,591139860,10,4139,0,0,5434,0],
  [0,0,0,0,0,0,0,77712671518,335674,2563598,0,42,591139860,10,4139,5434],
  [38732468781074,587930176,0,1092426553,67,5929,0,138515394869,7470,2698242,0,0,727050,0,32,28],
  [38534868703001,119423546,0,990134585,3600,15415,0,211009868297,13330,1390852,0,59,3482682,0,47,50],
  [0xe331f3f0944,924527401,0,270417454,3612,16414,0,129791831352,3637,4008199,0,59,3740714,0,45,28],
  [27655378637586,890315029,0,924793390,13355,1076,0,69863878952,12306,4260411,0,67,2957082,0,14,25],
  [70506655793716,637673227,0,1041439804,8005,15676,0,228527060757,568,797442,0,14,4140858,0,42,70],
  [50753999477009,842276373,0,471220485,12296,1062,0,283975095103,581,4604435,0,40,3211297,0,40,26],
  [51788919348282,539900164,0,941295396,13359,5401,0,120545480727,1578024,1194273,0,29,439232527,18,5180,16157],
  [25564167215917,941037371,0,171259955,810,17419,0,171950412853,1118522,2884384,0,38,809313086,7,6679,4622],
  [39612622045236,103097129,0,807616532,10780,9734,0,232599930161,1640498,3473471,0,32,557914429,57,2358,9984],
  [17760163533571,907424771,70,1043730196,47,307,0,116873964582,1712187,1918504,0,10,671562036,18,17706,3892],
  [69373051874309,657794085,14643,722091539,2857,801,0,142070135853,1120785,4140592,12,14,404043559,62,3362,2351],
  [51836465920267,71512836,11266,153953830,4887,17204,0,78454197010,3145734,4405540,13,17,436930564,38,5158,16179],
  [0xf13453d0a151d,73639672872,8251,180439037202,1552,3289922,0,52862947049275,7182,440682034,3,57,791951412,47,16940,16919],
  [8202546832482581,284274863888,12805,288485545796,5144,140319,0,39652312622883,796980,926036504,18,18,1178605632,53,9754,12046],
  [8451036427392819,146398002981,16943,146347933227,3753237,4538159,0,27647427290889,2167314,421932817,55,3097,237372481,16,11794,5171],
  [631218728087829,253958176069,2618,43640166212,2629142,3941391,30,64025346584110,2374179,958277154,29,14647,152113465,41,4162,10508]]

def table_71_9 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  861499589,
  71,
  1,
  0xb54fd5c1a8043b267196,
  0xda507ef23cba45263741,
  300254436460019,
  0x75bb5f28c0daed13b16d,
  1,
  0x39401b60bf09b9c6ebc9,
  71,
  861499589,
  0x108e92a5a200bb63e6e88cbc8c6a471c7,
  0x1144dbdc5a6c28e6e9572fda25d921fcc,
  0x191aebfcafd97a5ef69dc4094cfcf7,
  0x7fd3608d8a91f35f31c6f31a2859d86c,
  861499589,
  1,
  0xd5d6bc8226ff0c0f52b9a21908a59,
  0x1bdd27670a57a3a5e257ce86972ec347d,
  0xb54fd5c1a8043b267196,
  0x2f69e2473cc0e00495953936f145724d7cc8185,
  0x67aee6ea7609eaafb007dcaae76c9,
  0x18d0823f054ab36396af9e58d81b857715145ba,
  1,
  0xba1c20923f2af39465ddc07423a45cb6f436decd,
  300254436460019,
  0x4412f070e14a8dd098738c94778fc16dedd1706a96e1da85e,
  0xd76daaffa788c715117bcc1fd55dd560695af05e2afbc23c,
  0x75bb5f28c0daed13b16d,
  0x279af4be7b150de94d236be00f69452320d71abe11720,
  861499589,
  0xda507ef23cba45263741,
  0x1681b45102b06c179bc0f87e37204b790bf0c87c8b0232467b487,
  0x12524d1df3affecb3c0172b2338eb70d08416efad5db2,
  0x39401b60bf09b9c6ebc9,
  0x5fadd3f892d31c3a4c47a055c46e91ce48facde3a0206306bc98,
  0x18890166cbd8b458bc521a93a8db6860483431e1ae74ee4a09ee2,
  71,
  0x69215c2e7000f3b73a3754ca0e54b4389c8c3339103044445c39,
  0x75bb5f28c0daed13b16d,
  0x1c42e50f76681643075d8452fdba7821b8fb39d5e9d35bf8a3e8a,
  0x3fea6b3a58bb3ec4b7d3c6284e862fb429068d576024b,
  0xd1286210420b9d86d9db09b2c91c8913d02c9602f7eb73131c4d,
  0x108e92a5a200bb63e6e88cbc8c6a471c7,
  0x6f168c3086376384644cec4351ad3c2f396611a9cc29ed4c1fc23731d87e,
  0x84227efbdceff3576d9ace7157fc6efd1e50e8ca1fe365e0bc2a6d,
  0x1144dbdc5a6c28e6e9572fda25d921fcc,
  0x39401b60bf09b9c6ebc9,
  0x1b376857516f94aa76f5fe9db603c9d6f457356a02f52b3341481018c621,
  0x44364e820f28e85f81b885cfbd1a7cf2d9b60b9ac8d7bdbb2c547e,
  0xbcbbc0fcb86012fe74a8f031bb6e3bb26d1c2f38988f749cda40,
  0xb54fd5c1a8043b267196,
  0x7fd3608d8a91f35f31c6f31a2859d86c,
  0x9040f0655fc9ef349b0397862ac032d34aee418d4a97310c7837d1df1,
  0x726495ab50190c2cf580c96a0dda0a96143f492c831433ee25b40b9a654de510,
  861499589,
  0x3a70ca87c2f29acc2372bb8a21504e6751221bc46226bf5ca7e92954de329bad,
  0x30f25672e61302b031b80a6222187bb83f538c170cd548073a95b8942bc9c5d92e,
  0xda507ef23cba45263741,
  0x65845a55d9d11ab30bfa06d71f03109b5c0f0b07ac80f687502af13eaf7d61fc478108ce90,
  0xf41b91ce541af938af192e25d9eb03e89b7a7338fdfc74477a2e,
  0xd5d6bc8226ff0c0f52b9a21908a59,
  0x1b80969b267ec09371d5bfd3149e798ddae533023a3bd0035bbebc69706e2234f0c2f1f9670b46d,
  0x1144dbdc5a6c28e6e9572fda25d921fcc,
  0x1bdd27670a57a3a5e257ce86972ec347d,
  300254436460019]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_9 : XiongPacked.checks case_71_9 table_71_9 grid_71_9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_9 (x : ℕ) : caseMatrix case_71_9 x = Grid.eval 71 grid_71_9 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_9 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_9_1 : caseMinor case_71_9 case_71_9.m1 = XiongDet.ofListMod 71 case_71_9.d1 := by
  apply Grid.minor _ _ matrix_71_9 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_9_2 : caseMinor case_71_9 case_71_9.m2 = XiongDet.ofListMod 71 case_71_9.d2 := by
  apply Grid.minor _ _ matrix_71_9 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_10.p.Prime := ⟨by decide⟩
def grid_71_10 : Grid := [
  [193863893000,665877,0,2307904,0,27,0,623062337,49,2561,0,0,6718,0,0,0],
  [0,0,0,193863893000,665877,2307904,27,0,0,623062337,49,2561,0,0,6718,0],
  [0,0,0,0,0,0,0,193863893000,665877,2307904,0,27,623062337,49,2561,6718],
  [21015309335071,975442948,0,288631090,31,7691,0,129939808260,6925,3818033,0,0,3869990,0,12,40],
  [41962471831615,86901827,0,19596571,15404,9770,0,232684862225,17697,928005,0,60,3807279,0,9,1],
  [30803911588367,370621971,0,923281411,4619,10285,0,228677587516,11816,3021084,0,18,3158277,0,0,51],
  [3458305242694,722411322,0,1008868613,1033,5434,0,43387917851,15898,66363,0,4,533302,0,30,57],
  [52987417539868,1110254646,0,991051588,15369,9279,0,74092515881,4149,275982,0,60,1511198,0,70,28],
  [25473488602425,672994355,0,1158816770,8719,14389,0,26814252603,11312,2505265,0,34,2426934,0,3,27],
  [27539737032753,907031345,0,793126206,15621,1065,0,180845092902,3160371,998189,0,1,1075842323,41,12338,4105],
  [63918242531593,1040321798,0,1143079442,11299,0,0,263136944952,3222835,4007224,0,23,302792974,61,12602,10249],
  [40875895958053,739324973,0,774060862,9480,14599,0,180724239681,3021124,866094,0,0,239407397,42,11820,10040],
  [48594136475939,557319944,70,1177420091,16922,259,0,128952239157,4276272,4015414,0,24,1059012418,59,16692,17691],
  [44045077919234,205391930,2838,641547525,13868,13331,0,22031371538,1260041,1310741,11,0,1024397827,47,7199,8502],
  [74973100508174,2628164,15925,959596046,15428,3587,0,155459130641,4132892,132608,62,62,489044245,24,1069,6448],
  [0x38424611311840,103166186015,2368,146418961153,16906,2688804,0,35266416161085,4336903,407057409,9,66,488773413,7,17719,14887],
  [0x2e0c4607081c46,172556031259,1572,142808919829,4150,1392961,0,6735014995219,596773,672481072,6,55,807485956,17,6674,17167],
  [0x443d27112b3237,81991439430,15930,108132503566,733240,2952503,0,54044314967872,3481404,172174393,62,2864,438640690,27,12337,1814],
  [7626406028522034,228760954886,5392,241055050549,1053232,3483714,22,51888123164967,2294546,456531517,32,4152,555485443,31,1347,4117]]

def table_71_10 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  346822536,
  71,
  1,
  0xb1ccfbc5f4d687319b6e,
  0xadfa6e05b28dfda1b33,
  0x6b9c6b2b9c5c,
  0xcaf936144fda52849798,
  1,
  0xd2e0ae2be0c2cbed7c23,
  71,
  346822536,
  0x82c5af395efd806f410ed23153419404,
  0x34b097f5c28b324aa8b86163e6102ea8,
  0x1371b82e235d9f140063a0399c101,
  0x12bbeab807e715c90c714d7e125290180,
  346822536,
  1,
  0x177bc325accc14154ec471b5febcfe,
  0x14ac0d786850e8cecc1cdfd6c35b6d267,
  0xb1ccfbc5f4d687319b6e,
  0x25c913878d21f2eda64af199776762ab011c38,
  0x184b6f45a9ea024fc2326440851d55,
  0x2b53bc329d2bae3dd7f1bba6a90a78cbf827c81,
  1,
  0xa0dfb5d6a3c3bb3ff6190d28b5a4de8c8e990ecd,
  0x6b9c6b2b9c5c,
  0x18a7def50d665a7c6bb243e2a10cc048426b15de3cceab5264,
  0xe3dbd0f2da9694818d9fb52bc9394b49fc1ef884d871f138b,
  0xcaf936144fda52849798,
  0x78d00a3c313f7be61b0b330fdbefa158ba74b1b36772,
  346822536,
  0xadfa6e05b28dfda1b33,
  0x13a8c35a67ddc92a7e22f5d29a7c9dbd0671866ccb9129e552ff8,
  0x2af8567ca2bd26fa2618a1e577f45db81874d159c3154,
  0xd2e0ae2be0c2cbed7c23,
  0xb8d4f5ea17546f2fd34755ec823fe5628dcfd1019a4fc2775185,
  0x17a2b36ee1a4d765d1837322a1142496ca5e32ee32743fc82b723,
  71,
  0xa2751942933ba9184edbab4d84f0e0f71d05ba8d0f72062a1d88,
  0xcaf936144fda52849798,
  0x130348e6e865f2845ff8d360f1e1fc472ba36ae45f96c86ffbacd,
  0x2f69e238b2f3e6ccaaef957a69a461695b0ff7e5c9887,
  0x197263cd5b2ef9ddd506546922d25beef27bdbcf1f7247275c690,
  0x82c5af395efd806f410ed23153419404,
  0x13ec035eb6b472192b9a9f3e5619575351c32c525aae3e36b90dc5c9f137,
  0x6656fb590f7133ed1599b5e7d7283d943d322f6f3a1482a25dd88,
  0x34b097f5c28b324aa8b86163e6102ea8,
  0xd2e0ae2be0c2cbed7c23,
  0xaefa1409eaf9723b999f434bb57af3eab8aa7e9b2fdcd473395fac064117,
  0x7977eb94770a52dce215caa666ed1722dcc3b3afec20f88cc18cd7,
  0x158ed540d4bfecf9cc1c04983034ec27399f14ffc5742c20aacbf,
  0xb1ccfbc5f4d687319b6e,
  0x12bbeab807e715c90c714d7e125290180,
  0x7de0827ad7952b8ae35c9850048022abf5bab4f90b90a20983e04b08d,
  0x28a4e2f1b39320bd72b4998f299daedd6a0b6272e2935e5abc24dcf68f9b8550e,
  346822536,
  0x3ffa9c2eb03c26447ed7d26c63129c1a41eab6f0910dfc8a6386d568ca7bc1f15,
  0x133fc41a3123291041e4b813f2ee2ff1fdde99851285d29f89dec582ca3e7cf89f6,
  0xadfa6e05b28dfda1b33,
  0x28b25d36673cf9590102c48082161d41a68047e6ac6cea56156f1c5cf21ed6d9ccadf47907,
  0x21ee903def2a9e593c2eea50b62f1f116a803929ec3175025a0ae,
  0x177bc325accc14154ec471b5febcfe,
  0x279826a5be2555aef2f162bb1d349a69c20caa7e3e68eb9df3cf6a605d2854d943e3b38e100768e,
  0x34b097f5c28b324aa8b86163e6102ea8,
  0x14ac0d786850e8cecc1cdfd6c35b6d267,
  0x6b9c6b2b9c5c]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_10 : XiongPacked.checks case_71_10 table_71_10 grid_71_10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_10 (x : ℕ) : caseMatrix case_71_10 x = Grid.eval 71 grid_71_10 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_10 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_10_1 : caseMinor case_71_10 case_71_10.m1 = XiongDet.ofListMod 71 case_71_10.d1 := by
  apply Grid.minor _ _ matrix_71_10 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_10_2 : caseMinor case_71_10 case_71_10.m2 = XiongDet.ofListMod 71 case_71_10.d2 := by
  apply Grid.minor _ _ matrix_71_10 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_11.p.Prime := ⟨by decide⟩
def grid_71_11 : Grid := [
  [214802890786,2114100,0,2360893,0,57,0,856564236,40,10795,0,0,52,0,0,0],
  [0,0,0,214802890786,2114100,2360893,57,0,0,856564236,40,10795,0,0,52,0],
  [0,0,0,0,0,0,0,214802890786,2114100,2360893,0,57,856564236,40,10795,52],
  [63991892291633,857291575,0,405023772,40,8195,0,206951224840,10264,1784070,0,0,1641512,0,66,17],
  [42889912654119,1090585617,0,36189971,15925,1327,0,245419613703,15670,3352642,0,37,4013622,0,15,54],
  [24442709747503,339742471,0,1043007276,4675,4163,0,99273751362,6420,996157,0,68,3487517,0,44,45],
  [9088974065968,486947359,0,771824140,4905,780,0,189649980458,4369,270357,0,56,3940878,0,21,7],
  [56205087015950,237505321,0,539956012,564,15618,0,39780166147,15677,1707537,0,47,1380385,0,35,63],
  [77219385773855,1023418437,0,691418886,7457,17952,0,103617538573,3369,1458450,0,7,393767,0,56,41],
  [76042635251510,540614465,0,120866064,11821,4913,0,538712847,599056,2560801,0,33,356139803,63,8714,9742],
  [58321935017515,103817504,0,470091036,11566,8497,0,215070097196,2437389,4142118,0,46,658901547,37,13579,7739],
  [0xb193d343706,656358954,0,272172555,7462,13069,0,30183595304,2499113,2437439,0,66,1092424739,40,10541,12847],
  [68346604692527,154285103,70,773793545,2098,13588,0,108130150690,4131374,138307,0,8,84686359,69,6460,13582],
  [19912543640123,487277070,2340,186986251,15375,6195,0,13439405314,1771531,1851963,34,5,236471568,34,17964,12573],
  [75978526888489,607535913,5389,540753207,11559,771,0,13322035503,3286333,2895655,32,57,437463317,0,15166,5181],
  [0x453217333c0b0d,271023345165,16661,210675897399,16698,3163677,0,5708682957356,1910279,419824445,1,22,4400898,67,4912,1347],
  [0x320c463f131d1a,249460824065,7471,228522594619,14404,458811,0,18799880913152,3479844,235026498,7,32,1142227776,11,1810,10781],
  [0x2f402f31072010,197739414598,2088,137456193845,605696,1516095,0,66086662112307,4462645,622859827,46,8771,927077380,13,11277,16136],
  [7885883102859523,38858408449,11790,296925405959,3089715,2230791,57,23253676931376,4590595,824514821,56,1039,67517462,67,15366,5653]]

def table_71_11 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1185048418,
  71,
  1,
  0x85b9663118a57ccfdbed,
  0x16c5f222f9b234e95f7e,
  418456717968668,
  0x64b192799d279785e3ab,
  1,
  0x6cfdf370aa1a5aa6f4d1,
  71,
  1185048418,
  0x1c2d390aef65299c0b64aa1129c0709e6,
  0x165d9bdec480af6f2f81e7120493522b,
  0x26ea58c49611e81dc011ae1f837ca,
  0x15e7afd922397e737ad1c76068467ca8e,
  1185048418,
  1,
  0xb575c6648500ee43ab64df0d503a3,
  0x5b57b260cd3f939a4e756be9f3ef6fae,
  0x85b9663118a57ccfdbed,
  0x4f228919b58d7e6e8baf0302ec6a9ae0ee5a01,
  0xc8d60fc9e9a4a9ebc8b367518993d,
  0x151d2fcc6dbacadfb6117acc74413302a297fff,
  1,
  0xc1562ea95bc6c70106b0e41301b6ec7a67ee3880,
  418456717968668,
  0x9cb6f567876134d30f910c416c133aa23b7b00f8f86359198,
  0xb20108c96650c7e480cfd13f60105d8288b1a6e8bde202d83,
  0x64b192799d279785e3ab,
  0x33430f33db72aa4a2aa1927394a4eb76a726280c763f,
  1185048418,
  0x16c5f222f9b234e95f7e,
  0xefd369a4c63258a68fcb20e613b718e175b3845cd997031642fe,
  0x323f40510f4f53c698c586e59d5df484bd1a028c2c33e,
  0x6cfdf370aa1a5aa6f4d1,
  0x152ee496f2f17afe6a6d3ce1f27923904237e9ad86786a578351d,
  0x1c7a4d2b0f4e0006b7c684b7478a86f1d5bd9ea538d80f4976dc3,
  71,
  0x1ee787d314e08f81a217aed8b8071c6c232feada9dee1ee39555b,
  0x64b192799d279785e3ab,
  0x1e49a06d87bd9fc324a4559b85d2eae2400b597699bcd69004d0d,
  0xd16d0c8f3b33c69f053665e9468757beeca29861f6be,
  0x14dd0f2d0d9592c5fe6de6091577bb314f914ae1a38bb8952151d,
  0x1c2d390aef65299c0b64aa1129c0709e6,
  0x7c8337d0c736feb21792b528837b5d62eb753ed3f5a68cc22edccba3203,
  0xccd2523a5136333494ccb6ebc85f62c663aa3f72a4afc4503cd91,
  0x165d9bdec480af6f2f81e7120493522b,
  0x6cfdf370aa1a5aa6f4d1,
  0x64ccbbecd2e868e74ee954bd527dc7864006896feae0cebb17d50602d12,
  0x398fa07e4b8e8c226d98f16c8fa516f46fc5f6d05481d3e787fca3,
  0x5059ac52c9ff92b26fa3d9fd69a356c2d389bbf9b1a46e1de7fa,
  0x85b9663118a57ccfdbed,
  0x15e7afd922397e737ad1c76068467ca8e,
  0x958114c53335d41181f510d16da37d729dd48494b114bfb7f689824da,
  0x3886e3c81bc967d70df2ad9a1bc5171ad523973e7a32b162960a4297d6b1998e1,
  1185048418,
  0x92e68b690c7da3b53e6cbcb8e65b8f502521e53757b85c48fe8e367c20a85137,
  0x7a37dc5b1e4a0e379e96deb72b03c16bc6c08bb9d3619f2f8904ecd67d97d2531a,
  0x16c5f222f9b234e95f7e,
  0x77a22b091554eeb6747b42ce3e89f2b1206e2a1c8eb694767dcafff886a009dafe2cfde036,
  0x34a508c82ce444fa090aaa543df5a41547dd8923f2161cd08457,
  0xb575c6648500ee43ab64df0d503a3,
  0x3163a8b91dbbf3b747e50d913ada8323f178e7d491a6e156c844eda9a074e70f3ffe262269a5090,
  0x165d9bdec480af6f2f81e7120493522b,
  0x5b57b260cd3f939a4e756be9f3ef6fae,
  418456717968668]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_11 : XiongPacked.checks case_71_11 table_71_11 grid_71_11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_11 (x : ℕ) : caseMatrix case_71_11 x = Grid.eval 71 grid_71_11 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_11 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_11_1 : caseMinor case_71_11 case_71_11.m1 = XiongDet.ofListMod 71 case_71_11.d1 := by
  apply Grid.minor _ _ matrix_71_11 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_11_2 : caseMinor case_71_11 case_71_11.m2 = XiongDet.ofListMod 71 case_71_11.d2 := by
  apply Grid.minor _ _ matrix_71_11 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_12.p.Prime := ⟨by decide⟩
def grid_71_12 : Grid := [
  [177020543300,15909,0,2047240,0,15,0,3022340,30,18,0,0,17968,0,0,0],
  [0,0,0,177020543300,15909,2047240,15,0,0,3022340,30,18,0,0,17968,0],
  [0,0,0,0,0,0,0,177020543300,15909,2047240,0,15,3022340,30,18,17968],
  [33268903000087,202315033,0,825300998,53,14653,0,22599123218,10529,4269577,0,0,1770300,0,1,12],
  [67191056571945,286278961,0,1159478552,6451,3602,0,56206036532,9216,4395798,0,23,3616010,0,4,1],
  [46210427337525,940908803,0,707532339,5176,5701,0,202131910467,9523,272959,0,61,735769,0,50,30],
  [2216459179815,235408705,0,50346758,6196,14367,0,279542512941,12565,214045,0,59,2372379,0,25,45],
  [70493567337286,1040851779,0,874194463,16187,12559,0,60367970112,16395,857664,0,4,2439738,0,21,67],
  [2435601931548,940380432,0,689909265,12866,10013,0,202333236783,7719,3417141,0,46,2836005,0,37,30],
  [57376554100026,371074852,0,891823683,15360,14131,0,215892303878,4271166,3229197,0,26,553927202,41,781,16137],
  [41927977804049,557647170,0,926630976,14858,15618,0,56407962658,922672,3345703,0,10,1094912015,9,16413,16953],
  [42069276299807,671290138,0,68427327,4626,2624,0,129756837429,3551498,76312,0,33,973540413,43,11317,275],
  [61680733985081,151259669,70,486753807,7456,2623,0,34427308548,4523564,866845,0,70,185089084,61,308,5436],
  [74930405578523,285749012,11786,1006645256,16657,9477,0,5071111178,1581839,4015678,48,40,54922006,51,10030,9791],
  [60637339527442,1076824363,7952,168369695,2331,8207,0,48404511032,3866907,1065515,20,25,1160133677,46,11557,5647],
  [7349214153620012,104189470778,325,26861112125,16131,3946028,0,0xa18260c203f,1454093,991639588,35,38,438838272,49,16437,16396],
  [0xa3736430b3123,181161768764,526,198377220871,6204,2235951,0,58334869002250,2037288,841752902,70,52,957161244,10,3363,5408],
  [0x44304521172120,128935147587,14614,116283090992,3031570,1712950,0,52893213800513,1778214,269549888,7,12289,67183105,27,11028,9780],
  [6819424638547990,69392408900,16154,73385460767,2439744,2077,15,59537241349156,2567458,625230114,34,4356,642125342,56,13599,11299]]

def table_71_12 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1513969963,
  71,
  1,
  0x3305022f1fd49d96bc67,
  0x1763bf16ed92da2bdf03,
  536686063205203,
  0x2c95f664edbf4af66f96,
  1,
  0x414e2ab70a533e1a48f8,
  71,
  1513969963,
  0x845f15413396e4a0ca75d338e087e7aa,
  0xfa86906c226aa83aa16233de1b725469,
  0x26ee4c0468ef98f956c3c3bbd844d,
  0x1222be14ae729d9366128c8714856bcfb,
  1513969963,
  1,
  0x4dce1dbc867b41760a02308208c6c,
  0x1a4a21d83424b0dd0298a2421ea95e10c,
  0x3305022f1fd49d96bc67,
  0x5146de0b4e1ae603f236e46792185fc8fe12d6,
  0x74aaf8ac0ba3259f8038010e88fee,
  0x8edaff42ac723db1810c926373c3b6fcd1cd11,
  1,
  0x6889d39067f0abc6e52fc20ba8f6cc4a60677737,
  536686063205203,
  0x531024fb3f8964c7c401222776c940bd5745788e4e09e7ed3,
  0x7e3e5f6edc0e0cd8e10886a6100e49abdb6ae22ad74993d33,
  0x2c95f664edbf4af66f96,
  0x23eb18cc359e4ddfc936a2b92b43529301634f0acbc7d,
  1513969963,
  0x1763bf16ed92da2bdf03,
  0x14f90a43081480604f62b55a7c472b400957bd33ce5c57552943b,
  0x2999fe94700ab5bc3642142064543ebbd4446ff86d79b,
  0x414e2ab70a533e1a48f8,
  0x1614d829eef88e48120c14f19b1f779391a2387437461e7ed85be,
  0x4b00287ec2d8fe509b82d893b7e03e3eadb52cc41abadd75bda8,
  71,
  0x146f7911b8d26315b1a94528a5948f046ddf9302917d0f55c3277,
  0x2c95f664edbf4af66f96,
  0x22053d2946c4cb850232d993f95183bf95480594de384963013b0,
  0x3c4f2e7cd4fbf4b6a7d1d421baaf520a60fbbc57c7fae,
  0x685832fb761768777cad0107fa9e7db517e7c38b07a8f2d6eec4,
  0x845f15413396e4a0ca75d338e087e7aa,
  0x66f84f5d313affb3a733d9b394f8afb1bff23b220cadc797ca563ddde736,
  0xcce71caf46780965f5bb0470f66f07ab23bcbc75cdc82500bae80,
  0xfa86906c226aa83aa16233de1b725469,
  0x414e2ab70a533e1a48f8,
  0xd3cbf1d7f0e453f1150155ae2933592f1b7b0aa415a8c216d2d5e4d1dff1,
  0x1776a39c20a680b355c4f01bc9c9ff4ecc8b0d10e3e4f4c4be67b7,
  0x21321fcbb4ff37bfee881186f995a057dfa6c646970a27ad8d56d,
  0x3305022f1fd49d96bc67,
  0x1222be14ae729d9366128c8714856bcfb,
  0x514d7ce62d20c0ba7c44beebf6dbc83b401c405dea19996d37e8312c1,
  0xc0b1cf1e4dfdf9797ef92e7c5fca16867010ca05132e341b362ac95627c85cb4,
  1513969963,
  0x495b80c372dffa4fa55b783755c4dca579dc324b841b9a0c8334f8b3de28d5d56,
  0x3f91ffc2d9cecaa54be256c0032c9f5bb6af0a6852154e645572456525ff4b7fff,
  0x1763bf16ed92da2bdf03,
  0x8ef4fc0b61e8c3c757ccb24491ce085cf29881b3d8d1c7bd616d824ff36c2fb39f0712a5b4,
  0x2119a204b470eca80c3b98a33edb03f1df7c7be64272458057a1e,
  0x4dce1dbc867b41760a02308208c6c,
  0xf659f163386d546684b3feb67312c34006e0ed3bbd477d82e76dca2771c4c8780935475e3ca06e,
  0xfa86906c226aa83aa16233de1b725469,
  0x1a4a21d83424b0dd0298a2421ea95e10c,
  536686063205203]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_12 : XiongPacked.checks case_71_12 table_71_12 grid_71_12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_12 (x : ℕ) : caseMatrix case_71_12 x = Grid.eval 71 grid_71_12 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_12 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_12_1 : caseMinor case_71_12 case_71_12.m1 = XiongDet.ofListMod 71 case_71_12.d1 := by
  apply Grid.minor _ _ matrix_71_12 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_12_2 : caseMinor case_71_12 case_71_12.m2 = XiongDet.ofListMod 71 case_71_12.d2 := by
  apply Grid.minor _ _ matrix_71_12 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_13.p.Prime := ⟨by decide⟩
def grid_71_13 : Grid := [
  [154723891504,2108975,0,3475716,0,46,0,875832645,20,17960,0,0,15163,0,0,0],
  [0,0,0,154723891504,2108975,3475716,46,0,0,875832645,20,17960,0,0,15163,0],
  [0,0,0,0,0,0,0,154723891504,2108975,3475716,0,46,875832645,20,17960,15163],
  [68359354265876,252055359,0,422461470,49,14900,0,219398811408,8513,3606537,0,0,2638599,0,45,61],
  [38659657241096,926104633,0,1091702544,6441,527,0,193544919333,11842,3287360,0,68,934151,0,59,42],
  [57239501803844,338111749,0,152777229,4666,10533,0,292800047682,7470,147206,0,66,3877654,0,18,68],
  [75896938971685,472975151,0,790828599,792,16916,0,43035462674,5666,265999,0,11,2165527,0,16,23],
  [0xa402d060239,1026899770,0,520830252,14353,11012,0,159471713852,2109,466464,0,16,3487022,0,29,59],
  [3384653255681,1010311968,0,805323013,12595,8763,0,266724194616,12053,3941906,0,14,2175041,0,49,1],
  [53914893366318,588841542,0,604644416,2318,9523,0,177235051041,2765121,860942,0,30,252249143,45,3117,15622],
  [2302488944697,974923565,0,893452308,17702,3648,0,26460958262,3932447,1049389,0,6,1044332085,69,1854,1559],
  [7826000842555,1059402542,0,1057757224,1550,35,0,224178998843,3614230,207880,0,36,755830294,49,9231,10534],
  [0xe2e30390b38,254151487,70,605237830,3113,4672,0,116704284989,2371899,1053992,0,11,386609469,68,15627,8196],
  [9097378278411,605299247,11792,991570976,11840,4871,0,26726108419,4334592,1121074,3,35,993724459,5,8470,2112],
  [64892980048662,625224759,14618,151587840,13825,14606,0,292477413690,3287602,4395313,67,61,757216305,28,9228,10558],
  [0x30202f37433a22,288283298842,513,198694878021,14111,3344699,0,32041113430573,1522729,155599904,31,12,389363470,68,17188,10790],
  [7334004737713198,245857269515,6955,81874267706,10041,81935,0,72722570817831,2952457,1126971904,28,67,690160949,42,17451,14139],
  [0x2d1f240f144528,60315148358,16142,111974237199,3019333,3806014,0,5793962925856,1259581,1024796442,18,803,756487687,35,12332,14637],
  [0x3c3a3c2d040124,147089405724,13074,129386942758,2168336,3486005,22,2294221570308,333314,956639758,70,12848,322116397,36,822,10520]]

def table_71_13 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  872951709,
  71,
  1,
  0x72db952633be8afc8af7,
  0x9918459f3f75c481e23b,
  309279191600449,
  0xdc2cdb0e40a3b96ca8f7,
  1,
  0x91f60c1407a1ace5ff92,
  71,
  872951709,
  0x126ce75715e875ed418445bd3b703cc42,
  0x571c9f9f48d321a2bbebaddd9b189335,
  0x11d046f3ffcf44cc507c0d9fcfa889,
  0x20de67c2874f0a0fe26893b2865534a1,
  872951709,
  1,
  0x1981e25826c8da837b0aa3398e1961,
  0x18918c491790943b45ffa93af1efeef74,
  0x72db952633be8afc8af7,
  0x213fc4663263a5dd8bc321f7f55fb42fec91a4a,
  0x1100e9d4fcb229da0dfe364abc6440,
  0x2f102528bed0db4a78e95dc5ba9ad8fff750aee,
  1,
  0x20531d2dde78bc8c365cf49454025af46e1cac52,
  309279191600449,
  0x16f9d05056baa5553722450fe8dae717c80a64a07624bce06f,
  0xc0865310163272f43a07ff29e431184b789e02f676418c624,
  0xdc2cdb0e40a3b96ca8f7,
  0xc7a3783da9ca68ee8e4a9cbb5a4a3c359e6193d7917f,
  872951709,
  0x9918459f3f75c481e23b,
  0x1bbf382425e0f4f238997f92e415af724f74fa88cc588d68db151,
  0x4b385de2164168f517b591016cd4ba3d46d118deb265,
  0x91f60c1407a1ace5ff92,
  0x1b6715f451ebda986a513c2bf4fd02e7f9dd992464f65e939f239,
  0x177c7dbd84ecd2b0b41fdff2a4cb317cf2db6c59fdbace9fdb85a,
  71,
  0xb5ae76cb74ae0eccd1ab736534d4308f5f97ec58ef864f32784c,
  0xdc2cdb0e40a3b96ca8f7,
  0x298de239c72633b200dca1b89acd827ba80c9d8200bda42b71e2,
  0x385955a290bd02a5bda95cede93040f850d2abc22e10c,
  0x13c07a8e7f8c68631c636375c0ad3b01f2139b6708059a02d4133,
  0x126ce75715e875ed418445bd3b703cc42,
  0x210a2d2c400150b4ff4b91b68e7d98643f8188b2adff31d0c7d8dd03fdeb,
  0x5dc1e0e9b3f236f19f1b917174fbbb6b6cd474eb641b90484065fc,
  0x571c9f9f48d321a2bbebaddd9b189335,
  0x91f60c1407a1ace5ff92,
  0xb51102edd120292f8971bbad56a2a9bc2d28d3cb90690ae79ffc3a6d99c0,
  0x841eecd52762dbe1ed77b4f898dda34687d973e7744ee4c9dfa11c,
  0x5d6c718da5cd7c31a43efc8258aaabe2db2438780ac0f27bd71d,
  0x72db952633be8afc8af7,
  0x20de67c2874f0a0fe26893b2865534a1,
  0x17a02c0bc8a06464d310bf09df28de61d72d9a318546a3dc15e4292e2,
  0x3be7b251f5f1b2ca0ee00a9a7eabdd6c5c3495497d6776cbe98b515a47e87013b,
  872951709,
  0x13992d6857681d0f61a057000dd5730dfedd402e29064e04e72649ae929b8d30a,
  0x11b9732908a8eb38fa2115630041a7986eb6cfaffa91592a1d91ac301b94db65059,
  0x9918459f3f75c481e23b,
  0x4e0295a9a82c9df67e289a7d2346e766254badb9f14965371a46301813cf9461c6d934eaa7,
  0x4396ea9c626481d59f515e3758851b0d2d33a16b1dd1a3e7225d,
  0x1981e25826c8da837b0aa3398e1961,
  0x270a2b33ad7978cf6b13ce6321481155fa453d351fa02d67009b524da82a87f856041f69f5ae6d0,
  0x571c9f9f48d321a2bbebaddd9b189335,
  0x18918c491790943b45ffa93af1efeef74,
  309279191600449]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_13 : XiongPacked.checks case_71_13 table_71_13 grid_71_13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_13 (x : ℕ) : caseMatrix case_71_13 x = Grid.eval 71 grid_71_13 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_13 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_13_1 : caseMinor case_71_13 case_71_13.m1 = XiongDet.ofListMod 71 case_71_13.d1 := by
  apply Grid.minor _ _ matrix_71_13 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_13_2 : caseMinor case_71_13 case_71_13.m2 = XiongDet.ofListMod 71 case_71_13.d2 := by
  apply Grid.minor _ _ matrix_71_13 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_14.p.Prime := ⟨by decide⟩
def grid_71_14 : Grid := [
  [95143930672,4401215,0,1982732,0,42,0,959715609,66,16896,0,0,9018,0,0,0],
  [0,0,0,95143930672,4401215,1982732,42,0,0,959715609,66,16896,0,0,9018,0],
  [0,0,0,0,0,0,0,95143930672,4401215,1982732,0,42,959715609,66,16896,9018],
  [4665025505826,405414945,0,86054196,61,2608,0,56458936636,6467,1970704,0,0,4268553,0,4,30],
  [40802980407611,271395594,0,373568540,10517,14861,0,240705221891,13626,3739167,0,69,3547418,0,6,24],
  [67230247554326,892741160,0,840907568,7725,4875,0,35066752809,11289,3094833,0,2,2039853,0,22,21],
  [146415358218,874001415,0,54083899,3882,9515,0,171983972933,1605,730146,0,1,526917,0,21,59],
  [49642208044350,34800919,0,169740309,6175,9015,0,31072067363,15142,3348994,0,30,539204,0,2,8],
  [8900148136713,170530115,0,84482571,4632,3593,0,150713011233,9021,2634561,0,58,4461317,0,52,18],
  [47451924936761,621418018,0,185080619,12057,8458,0,146467535123,3739136,3811364,0,17,372181772,13,4658,14116],
  [0xd423a3a253f,890780719,0,303371541,7687,6152,0,301185117444,2297353,2432822,0,46,270351896,20,6696,10241],
  [35261734134789,204013866,0,654905889,13580,15623,0,275718804523,4208405,2824206,0,27,184549892,61,2341,16140],
  [76111453490491,977481994,70,356778499,7446,298,0,177253515309,1851925,4013376,0,2,453067272,63,9008,8238],
  [74991021398072,1076636224,7739,404559394,13881,14112,0,137879501584,4133180,2625581,2,57,1109991982,62,13870,5919],
  [77155264434961,152442115,8733,1110707745,16929,15679,0,95129648162,3346999,1444404,7,11,772157762,53,14636,11319],
  [7384543516241665,107496028195,8765,171967780157,1802,3490615,0,57196902499908,3556157,826027566,7,41,621025804,39,13589,14144],
  [0x460a3b29300336,171950023490,6952,275031737374,5689,1839634,0,75900901009970,2758675,842142516,16,58,506669886,61,12290,3841],
  [629175010988080,266491869481,6457,275414989067,1984036,3809059,0,4505943286586,1262863,88086834,49,528,423182891,5,16710,6165],
  [0x2a251f302a0032,227718738177,13082,124957177353,1520925,3220495,42,8920748465190,605724,974790726,41,2849,271133964,54,9020,4159]]

def table_71_14 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  570517436,
  71,
  1,
  0x30c5375ee51f43f2a4f8,
  0x4f98a207864da3f8db6a,
  0xb609244329c4,
  0x18e4d25988e5db5b3333,
  1,
  0x7e469adce0d64e903a26,
  71,
  570517436,
  0x15edbcca07cda5952ec91127ba6061820,
  0x17363e961cf6a2d24b6a2b33deb91867,
  0x8e969d1e3e0ed8aebb33b5c19ef02,
  0x1073abe8b2f1aefa67bb78d93685aad20,
  570517436,
  1,
  0x2d5b63e92bffab1ea3238b173cdd5,
  0x1ad6d37074b2bb1862a7c1e430f50b170,
  0x30c5375ee51f43f2a4f8,
  0x114962d3a84654d71c2ce249b095859412fe707,
  0xe938fe029854b37182e713423b6d4,
  0x4a6dc20eab4da2873879e7a5c2bf4746ff5a3a,
  1,
  0x3535855c37f463ecdfae0cac340ea62223233d5e,
  0xb609244329c4,
  0x10f2edcbd686d2ec216e2971ed3fd1dc1835d8b44849ef7fc2,
  0x16def14069178b42cae23e4ca17a08bba5e1e931eb8bfe5057,
  0x18e4d25988e5db5b3333,
  0x35112aa985014f0490f705b59892861082efc5b7e779,
  570517436,
  0x4f98a207864da3f8db6a,
  0x22161b68066a092b6a8ead8916ccb8ea8fdcba420425c18e1e325,
  0x25bcd5e45f777a7587c2aac010189427c7746bcd897da,
  0x7e469adce0d64e903a26,
  0xbf9cd110bc89a760f01984f3fd51a4351e781fa92ec8ee10ab12,
  0x1bf1b5f7f51aab89f22cf62a0c3ad64bb33025d1d8a078af6dfb,
  71,
  0x1b240e97356bea826987ba25da5140ce2b467da691597d0366313,
  0x18e4d25988e5db5b3333,
  0x1c36480bc31c53024697f94af1b213f4564a53037ee245518d179,
  0x3d90ad7092d261d9c854ec1e674d24d3e905d2f2f0f9a,
  0xb01167448bf4a360384224fb2af7049b725078969dd5bfc09e32,
  0x15edbcca07cda5952ec91127ba6061820,
  0x73725c43502097d9569224aa34def8eb54d67f4e95918078b45de585aa5,
  0x2ee7a615011cebba918a5d70e1782d81ee583ff3a600881f27aef5,
  0x17363e961cf6a2d24b6a2b33deb91867,
  0x7e469adce0d64e903a26,
  0xc07369a85df8770423a617d07b5e4e54287a998af1486d45e6ce7deaf20d,
  0xcca1d9de12b0c0bd023254b29cb67e98a7049c275ecd2304b9c08,
  0x60873946ce9c8a18e80a6f2821bed30e83891f666f47302cec70,
  0x30c5375ee51f43f2a4f8,
  0x1073abe8b2f1aefa67bb78d93685aad20,
  0x275e7742f9019002df53ed94742c450e8ac57475c67975566c98fcdb8,
  0x139332e6413144d668eface212db9ade30e3e0f1c0f45c74eae73728a837d505c,
  570517436,
  0x17e91a146dc0fa9531c22735013593eacc7392981c02498581e2aeb3a76e20a69,
  0xd23bd379c19830602bad921927a50c3175d12ba123bb84d4053e173509838587b6,
  0x4f98a207864da3f8db6a,
  0x9144318ffd2c90493fcf6b0fcd4cd00145aadf69d72b9bd5ef5d40ac426c0bb3928a2ee0ad,
  0x59abe76c7ab9d2d1812cb527229073337b8e4607e65487918d85,
  0x2d5b63e92bffab1ea3238b173cdd5,
  0x2b0de0afdbc8349a2bb500c478e7aeedc45dfb99daf128205829af919dedc605c52c3d9e23c599c,
  0x17363e961cf6a2d24b6a2b33deb91867,
  0x1ad6d37074b2bb1862a7c1e430f50b170,
  0xb609244329c4]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_14 : XiongPacked.checks case_71_14 table_71_14 grid_71_14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_14 (x : ℕ) : caseMatrix case_71_14 x = Grid.eval 71 grid_71_14 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_14 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_14_1 : caseMinor case_71_14 case_71_14.m1 = XiongDet.ofListMod 71 case_71_14.d1 := by
  apply Grid.minor _ _ matrix_71_14 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_14_2 : caseMinor case_71_14 case_71_14.m2 = XiongDet.ofListMod 71 case_71_14.d2 := by
  apply Grid.minor _ _ matrix_71_14 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_15.p.Prime := ⟨by decide⟩
def grid_71_15 : Grid := [
  [189921302085,2502426,0,4600109,0,53,0,1058810693,59,4885,0,0,5643,0,0,0],
  [0,0,0,189921302085,2502426,4600109,53,0,0,1058810693,59,4885,0,0,5643,0],
  [0,0,0,0,0,0,0,189921302085,2502426,4600109,0,53,1058810693,59,4885,5643],
  [0xd4021021a1b,774063666,0,36186432,43,8477,0,39816412953,12578,1510417,0,0,4404995,0,49,14],
  [74874165008154,806694469,0,742531629,10759,17951,0,134305940520,14112,3935813,0,21,4144394,0,20,6],
  [74913293737530,1127425540,0,805322752,13884,314,0,116000699176,11277,1573681,0,27,1714696,0,52,63],
  [27716163945759,404763429,0,134888242,11568,13373,0,219147672833,8716,666422,0,58,332868,0,2,52],
  [50771346008132,35595585,0,572794925,13361,6942,0,95312482070,4378,336435,0,26,3096646,0,43,11],
  [27496549330466,505809470,0,220472353,16412,2868,0,198593621533,7230,591668,0,32,3349029,0,11,31],
  [18958023343665,120001543,0,656753433,301,4400,0,262681536055,930565,340012,0,59,201660429,39,1858,306],
  [27603939361024,591729431,0,1040401687,9987,5161,0,228188498229,2572575,3804185,0,37,50607394,36,14087,4665],
  [31937461040693,856954653,0,604316932,15631,6183,0,99963247621,3213574,400385,0,1,706360370,15,15403,10036],
  [0xb0c1a414639,137833220,70,842664512,3883,10802,0,39145112132,81163,2441280,0,14,186131751,1,9223,16919],
  [210842364196,1174677801,7427,405145385,15682,12826,0,245652201532,337975,4264201,50,53,422132509,26,14348,2095],
  [0xc350a141215,50539331,8993,1128020769,4643,3880,0,163983406357,2759224,998169,53,52,1026631725,51,1606,2845],
  [7371302267991296,283887343914,9243,245840295710,14879,469776,0,17803681211668,4072717,556741157,18,48,655244087,42,5184,9260],
  [0xe3c4240381707,176279918123,13335,249933202750,3354,2756362,0,27784547287064,3347988,942476036,26,26,69086019,32,11587,11042],
  [8490600874850821,116955945238,4901,150360174659,1913904,1062412,0,0xd2b0f3b3531,4341007,222701852,45,12818,775631136,12,525,4628],
  [0x7421b33080618,185791429430,14129,279424795907,404025,4532753,69,51759541256491,3882025,875701784,38,797,705177912,16,11051,6157]]

def table_71_15 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1444534809,
  71,
  1,
  0xeec38e0166d2d358b437,
  0x7394b3ea3ebf111c808a,
  509434983057879,
  0x44b788a352610ca31599,
  1,
  0x3371617bfc341d48057c,
  71,
  1444534809,
  0x17d3ce247008dd1463b14b5005269c9a,
  0x16f8f28e74bc49d74c4134d7b4b129c9d,
  0xd5c8433d145ecab1aa7f0d6ad3f68,
  0xe6efc9a240d04f5e251df63aa4e82052,
  1444534809,
  1,
  0x7b24e4cd075f4b072619130af7959,
  0x1f62345701ba73a9784dafbe5d976ce22,
  0xeec38e0166d2d358b437,
  0x191a16e8926a55dda2e5d3bf07e3a5cd8738546,
  0x5ac249d797b4a4fe52d73cc984408,
  0xe2b584eb3f527a65bcc203935aab28e92aad89,
  1,
  0x67ad62bb45d189f7227cb575d8785a3f878a9aca,
  509434983057879,
  0x15181e9b59e188d0064dbb0f3a2e10549cfb6becaa92029900,
  0x9ea07a522d2dae1c3433109928d7d69e19662a674e6cf3b24,
  0x44b788a352610ca31599,
  0x34b1ba02e8f2d28dc7333a31c60922d076be36dff6d6d,
  1444534809,
  0x7394b3ea3ebf111c808a,
  0x21118bbcd9f8e27be028429314829cb6269b6055446d5d6c8c261,
  0x2119dd3bec28233a37a163f645c745eb3a7733cf67dd8,
  0x3371617bfc341d48057c,
  0x160b824bc369ea23d9e3d561a5b724e58ed14675304c51740bc7a,
  0x2188b32a916070937cb9bd94f0c571ecd4bed89fb35b5808bc391,
  71,
  0x1103eeaf52b95765f6beebb2ee03bf28bd5ff2ed5c8ec803951a6,
  0x44b788a352610ca31599,
  0x101a66261687e8c05546bfa7d9cfba052b036907b863ba9841b0,
  0x47ff63d9a491d397237bc3b5ef6d7b60c363acea36e22,
  0x1d77529ee3076e4898bcee36231f8c9f68556af6ce0745e85e8c7,
  0x17d3ce247008dd1463b14b5005269c9a,
  0x96f10fd173658013925af3bc4f85d6292c180f57b0b2b5c4a480e4990f2a,
  0x4653086b553caddade9d7e74d80eb45aff94aba8eaced2b8fb7994,
  0x16f8f28e74bc49d74c4134d7b4b129c9d,
  0x3371617bfc341d48057c,
  0xda443d37198c8fb0c7d3340751c88813874ab32bc7be4bc65cb7fb5e4ccb,
  0x2660b98f05c90f1e77a9e9676e6183dd0cc24c465297c523bef057,
  0x21d3a812094ebb128aaeae344c29d8f78e22505fd8245ea15ceb4,
  0xeec38e0166d2d358b437,
  0xe6efc9a240d04f5e251df63aa4e82052,
  0x4eb535143d5bf7a1494bc2803c0554b7448c87e46ffc8e5116080a826,
  0x24b6e83e79575f96c5c7409ced78bf8ed4477201e90560940272127b3848b42cd,
  1444534809,
  0xb735db0a8635f575024836f2e09264a9cc9ec4774b9ed0e37a4ba50fb39ec803,
  0x107fb0497b967113ade50f97c1bd3a88f027abe68a70f9c333934c07ccf7edfe6cc,
  0x7394b3ea3ebf111c808a,
  0x382cc74957cc596a99e70cf8b642998558a26abf5d3b9535caa3b109f0010bca9c7122d3b,
  0x1d359d76cf1212a88eb34be238fcf51982164bd2f2a929aa5055,
  0x7b24e4cd075f4b072619130af7959,
  0x16ea2b37f21cddaed2759238a158b0452ea72679b1eca955368ed2f36d32c5d56e0cc6b977572e3,
  0x16f8f28e74bc49d74c4134d7b4b129c9d,
  0x1f62345701ba73a9784dafbe5d976ce22,
  509434983057879]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_15 : XiongPacked.checks case_71_15 table_71_15 grid_71_15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_15 (x : ℕ) : caseMatrix case_71_15 x = Grid.eval 71 grid_71_15 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_15 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_15_1 : caseMinor case_71_15 case_71_15.m1 = XiongDet.ofListMod 71 case_71_15.d1 := by
  apply Grid.minor _ _ matrix_71_15 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_15_2 : caseMinor case_71_15 case_71_15.m2 = XiongDet.ofListMod 71 case_71_15.d2 := by
  apply Grid.minor _ _ matrix_71_15 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_16.p.Prime := ⟨by decide⟩
def grid_71_16 : Grid := [
  [69678796097,919588,0,2306840,0,31,0,104935438,6,2855,0,0,17985,0,0,0],
  [0,0,0,69678796097,919588,2306840,31,0,0,104935438,6,2855,0,0,17985,0],
  [0,0,0,0,0,0,0,69678796097,919588,2306840,0,31,104935438,6,2855,17985],
  [28741923776288,520752949,0,756368901,31,5385,0,275649856815,16194,4597541,0,0,2571813,0,36,1],
  [57436668504321,20590876,0,671502,17450,15624,0,176228205083,17200,2302235,0,23,1118766,0,43,38],
  [19864411771684,36188197,0,722277640,10022,15391,0,48188753687,13343,4533293,0,56,2172987,0,24,21],
  [33002782404878,1142305345,0,136845598,16911,13312,0,82614103557,2059,2039607,0,62,1845039,0,44,39],
  [34175693571127,1025116709,0,239023632,16153,14879,0,68840065585,2091,592658,0,14,138016,0,10,1],
  [62814752936230,386219330,0,319885359,8712,13337,0,86302462231,5918,3801157,0,47,2966321,0,52,42],
  [77185076766467,185799171,0,1124222480,4415,9271,0,39730622502,3225098,3752460,0,7,356599083,22,798,56],
  [36434932732694,774375210,0,573052161,17177,7704,0,275301412887,3556121,4523579,0,6,219164484,0,3077,40],
  [39875368600107,185473327,0,238227987,6193,2073,0,142171182349,4474408,1653264,0,49,320020480,38,5910,34],
  [0xa201800041b,105136957,70,37554493,8236,10535,0,301822193667,4330545,1115941,0,31,135206712,33,15920,61],
  [18902590044980,387923771,821,20648207,17155,1826,0,81944129304,2048564,2824,48,10,1040336433,49,4932,28],
  [37598311688243,287118089,13355,738932747,1350,14899,0,35167801364,662295,868635,51,19,738328900,45,14633,27],
  [7050335098181427,263053002007,14135,12953532462,5381,1851668,0,17618862359602,132868,890974511,28,1,237443358,35,522,6442],
  [8727958353093385,69744595732,2352,223591216922,13862,797991,0,18889403280923,333627,721889323,2,19,52643353,1,10555,7956],
  [7092035389634593,262076966963,4648,120545353759,202535,3484948,0,17665556947729,2172721,572138758,4,12319,136067596,50,15907,10500],
  [0x2d223b15381231,172069560847,6469,172959012104,132377,1652256,69,7743929861388,2231591,202059065,24,8251,674438420,24,6683,10295]]

def table_71_16 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  188625087,
  71,
  1,
  0x262b94a268fcdd348a3,
  0x106d46247b192a8ba8f,
  63719968414557,
  0x48068b79f9bb94bd9f8,
  1,
  0x17674748ffdbcc56349d,
  71,
  188625087,
  0x4ae90cf6f3f000d916823bc9a9230e8,
  0x1f3d631938aa1f63c93847c864c92e7,
  0x69566383393b9f47fa63967f05,
  0x1428dbd90e077fc208b181207ddff17,
  188625087,
  1,
  0x680d616bd74b489ab767e6259752,
  0x6683cc0f2be47e53b2c762cce0e4ee1,
  0x262b94a268fcdd348a3,
  0x3914d1eb65b63eeaf44e372d24e299e7fa480,
  0x26ee9f60a4226944560f1ea077d93,
  0x391552eaf4f4187a04e24d4b91c650e534c04,
  1,
  0x10bb290cb9adf306d08f9f0df2b73636919bbd2,
  63719968414557,
  0xa1d15e730c13618cc38be8084fa79637c4ff61a5195e4bf54,
  0xfb8d28965e11d9d44d7c02915315ffd815ce3eb8f43f7d81b,
  0x48068b79f9bb94bd9f8,
  0x4616953b95367c9ae0538d582159efe076fa220f163,
  188625087,
  0x106d46247b192a8ba8f,
  0x9f0d34b943c1700664730bf0373f54c8ff0ddae8cbf314623e45,
  0x2d5974b7d71c4ea7f7cc4b7449b3a7ba569f6adddb1,
  0x17674748ffdbcc56349d,
  0x5a453d66680eac857903674bdf181a8ece81350dba086c294b8,
  0x210b8dd2576d923e7a8562c4d50f81bd1269e38af2788f063276d,
  71,
  0x3d6baaa18937b48b1ae678b252b978d8b9e36f6f0354e7bb33d4,
  0x48068b79f9bb94bd9f8,
  0x78df669ebf620dcfe31de2ca7ab5d7b1d9356c91bb09c10cecb,
  0xeaedfb77ec67ea6dafd21686b258a7443478e48808d,
  0x1c82dad1da340f2dab5aa7b4184bf04ed8a33fec653e3462ad127,
  0x4ae90cf6f3f000d916823bc9a9230e8,
  0x2ca7078ee0509bab594fca9eaa4e78a4795f3cf114a2ff08654f80535b2,
  0x22a6ad73881ffcc1ddd812019f3356fb69c07df8c2bd8148882,
  0x1f3d631938aa1f63c93847c864c92e7,
  0x17674748ffdbcc56349d,
  0x2977afb6189972f213662ae35b010afa7b3a3eb4ea956612c6f743f09f5,
  0x22a6ae9b962169c494fada6e17c0fe4087563eec85542b10166,
  0x38e62b9adb51672366c00612465a0fd6dbea217ac0d2c7ec8bd1,
  0x262b94a268fcdd348a3,
  0x1428dbd90e077fc208b181207ddff17,
  0x2ee20729d7b00e11b64d26755d353dff81d12cfd63f7b058ca5ca8,
  0xfa506c9965e0bed1a2d1799f3029d448bcd94ecccfd6140c10b15b770fba8f0,
  188625087,
  0xc38d32458332524cc78b3e61da64d27c06c36ecc0cbb4145b9a3abade482034,
  0x7a464274f08f62776a3ca963c34c562291a033ea630f4762cc94ea6796a15b2620,
  0x106d46247b192a8ba8f,
  0x1151a92a7e89610164fbd40d86203eca7b974e81e9f031435375d8c00c8af7b7768a983f8e,
  0x147cf337b147839932bb79d44e95281ab905a9837914a67f6393a,
  0x680d616bd74b489ab767e6259752,
  0x7479aeb17cc1d24d1f9cb017daee0f41bcf2d06c4dd7c668ab54a9d8785be8fa34732e659acc18,
  0x1f3d631938aa1f63c93847c864c92e7,
  0x6683cc0f2be47e53b2c762cce0e4ee1,
  63719968414557]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_16 : XiongPacked.checks case_71_16 table_71_16 grid_71_16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_16 (x : ℕ) : caseMatrix case_71_16 x = Grid.eval 71 grid_71_16 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_16 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_16_1 : caseMinor case_71_16 case_71_16.m1 = XiongDet.ofListMod 71 case_71_16.d1 := by
  apply Grid.minor _ _ matrix_71_16 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_16_2 : caseMinor case_71_16 case_71_16.m2 = XiongDet.ofListMod 71 case_71_16.d2 := by
  apply Grid.minor _ _ matrix_71_16 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_17.p.Prime := ⟨by decide⟩
def grid_71_17 : Grid := [
  [207067816988,3027976,0,1064246,0,61,0,370618128,44,5435,0,0,2095,0,0,0],
  [0,0,0,207067816988,3027976,1064246,61,0,0,370618128,44,5435,0,0,2095,0],
  [0,0,0,0,0,0,0,207067816988,3027976,1064246,0,61,370618128,44,5435,2095],
  [35291763119910,188235297,0,271201346,27,10525,0,287882686212,16198,1459013,0,0,1129011,0,4,31],
  [17691142461184,252845097,0,1060634923,4670,4672,0,5302321153,9018,1129746,0,36,4403262,0,27,51],
  [66087535849519,537935146,0,470498868,8233,17416,0,172205286449,10798,2167051,0,64,592450,0,1,36],
  [51940097731351,1042678043,0,1044136980,13846,16965,0,181044710930,36,926464,0,37,72969,0,66,42],
  [77107852559363,285754916,0,436419901,6180,16919,0,168078475811,5665,4194627,0,48,1128195,0,30,59],
  [49616369039145,1077613638,0,756811813,6158,8718,0,39212041760,3131,1061692,0,48,3744318,0,34,44],
  [17674935354412,789455902,0,927347267,10804,6660,0,77864055566,2173507,1783855,0,67,990782532,18,16935,2088],
  [63986442578472,893468965,0,338963525,14898,4921,0,266775369494,209972,2559284,0,57,958927419,28,1541,8482],
  [24421808350534,403980580,0,320684560,17217,14877,0,288505532173,4333852,4339753,0,7,791350832,24,15627,4117],
  [70485213194555,805446424,70,319432752,15640,6443,0,300664826941,1805,3092535,0,28,2374724,64,65,29],
  [0xb030f12320c,1111699762,13630,1008601623,17179,10292,0,43423302410,143377,3089173,35,20,70195735,34,12585,5419],
  [45252329675288,723845122,3370,338824982,15135,13597,0,172387402782,2037273,527930,26,20,238488322,61,16647,9754],
  [0x8152a360f2520,176315040789,14124,193980011304,6971,605987,0,76064712175369,4458784,186791216,39,57,118169870,31,7238,15125],
  [7663786198772511,99339731490,16168,5472928768,1056,3745605,0,0xb1e3d42230f,2301507,775503884,55,12,623969551,34,13377,16191],
  [0x3744243810211c,257917070868,15417,69779014661,3475206,403226,0,4476333013799,4338234,1042624290,49,8987,587537476,64,2306,4422],
  [0x46022e40370f2a,292194487854,1849,301655658300,1779001,4275238,10,0xe2b29311c2f,1180462,167909167,41,13826,120008223,55,1583,17221]]

def table_71_17 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1619557243,
  71,
  1,
  0x35d88974ae588dcfb2bf,
  0xf5784c5d1f3717ad27a4,
  573086390612613,
  0xa78db5d1e283386206a8,
  1,
  0x8d5e5cdae9b273a90822,
  71,
  1619557243,
  0x25715940d84f8d48d6151467acb5d1b1,
  0x50b18da8916f1a6b01a7472b881d759e,
  0x1c57c7e5e449ee5ed965a1891d1f48,
  0x181ddcb41249630d0555ee59f8c634694,
  1619557243,
  1,
  0x136f110d77f0a10d1d37560f5cb4c6,
  0x20e21730ac2f5992690373b8a58f340b8,
  0x35d88974ae588dcfb2bf,
  0x354fb5747bd763d04a6bafbc5aea1a59b497828,
  0x10329e64e133a7d836ec873efa50ac,
  0x23a27a2ab8c2d5aad072d41eabd7b03cb388649,
  1,
  0xa7472033c76870f4e3ed8b0e7e2f596b4875aecd,
  573086390612613,
  0x1367d5ec2033e91b82e061f7049e76f2f6f491fe42a0bf0161,
  0x44f3b42572096bb6386cb7895173747624c6e6446397a618f,
  0xa78db5d1e283386206a8,
  0xb8f481150254c12ce9d7396bf199323a518390219b76,
  1619557243,
  0xf5784c5d1f3717ad27a4,
  0x6a72e5064b59f5f1068e26262dcde149f61a226e74b0df1fafda,
  0x375188fc15a5b780dd93e36a68a29c6228cee5fe60f76,
  0x8d5e5cdae9b273a90822,
  0xa96e1855b3481972d35abfdd418163f58864b296f2bded09020d,
  0x22108c4ab977e6507c5a7ffd9f0ef47e911bb222c4389fe3d7837,
  71,
  0x205f7aabce2948ea40f05ee349815bb108d89de14f7264c444b52,
  0xa78db5d1e283386206a8,
  0x3f1159849c646b4caec2087a50909640a4400a9551edddc21cb0,
  0x4b6d4f99e2e535cd23a93c11a1e59302759ea9e4cb898,
  0x1d7edb15f24338d65f9498806f9acba7c59f6a6ec214ffdeaf8b3,
  0x25715940d84f8d48d6151467acb5d1b1,
  0x212b1d767f41d969d5bd8055bed1c01bc1bb73e79a16ed8bc4116709296f,
  0x952cfd00779a37a9098ae1cbcee40674298aca2848589ead727e50,
  0x50b18da8916f1a6b01a7472b881d759e,
  0x8d5e5cdae9b273a90822,
  0xbb90f966203fbb1de6f8da8585ceb2520124b91bd846cc20039f1a9068b7,
  0x642788204ea6f4815371366583ba7f07d096944a73b192c1d2093d,
  0x146524d53f60a73c5d1a28bdd7f6d68e99fe8231d71abae3011ca,
  0x35d88974ae588dcfb2bf,
  0x181ddcb41249630d0555ee59f8c634694,
  0x80888109621ccbffe6ebbcc9edf80471c3132949792811c22fef89eaf,
  0x348e34bad01241d417ce1af3020679538799315782153fde9bba4cc5e1a6841a2,
  1619557243,
  0x368d84183b61baf105fa64f4b195bbc37a6436fceb0fd3e016a85242381671a9a,
  0xef95b5721c839648c9b04741a4c9bc37ce16f0882b9548e795703ecff42a25a583,
  0xf5784c5d1f3717ad27a4,
  0x8eea12117396ae1041a70e0da86064e38e20a209e14c35e7c11152ab21d827c9005eded3ff,
  0x113ccc9041b7a7e8e350d5212cc199709365e9674c4c5a4c795ba,
  0x136f110d77f0a10d1d37560f5cb4c6,
  0x2a2f7dc17ac7dfcc107dac1427a5641cf9728d32bc13850757e872b49116283c923a0e5814afeb,
  0x50b18da8916f1a6b01a7472b881d759e,
  0x20e21730ac2f5992690373b8a58f340b8,
  573086390612613]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_17 : XiongPacked.checks case_71_17 table_71_17 grid_71_17 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_17 (x : ℕ) : caseMatrix case_71_17 x = Grid.eval 71 grid_71_17 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_17 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_17_1 : caseMinor case_71_17 case_71_17.m1 = XiongDet.ofListMod 71 case_71_17.d1 := by
  apply Grid.minor _ _ matrix_71_17 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_17_2 : caseMinor case_71_17 case_71_17.m2 = XiongDet.ofListMod 71 case_71_17.d2 := by
  apply Grid.minor _ _ matrix_71_17 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_18.p.Prime := ⟨by decide⟩
def grid_71_18 : Grid := [
  [167960449067,2629891,0,4470853,0,69,0,151665431,1,5683,0,0,5404,0,0,0],
  [0,0,0,167960449067,2629891,4470853,69,0,0,151665431,1,5683,0,0,5404,0],
  [0,0,0,0,0,0,0,167960449067,2629891,4470853,0,69,151665431,1,5683,5404],
  [40768081887754,339805195,0,288888359,66,8761,0,171953701433,8709,725521,0,0,2765828,0,60,26],
  [34312629863443,537410094,0,323236361,16163,6981,0,275836382278,5446,1969703,0,24,984856,0,35,11],
  [62746218791713,406525495,0,908922690,8228,5159,0,207303816218,8479,4137256,0,46,3938881,0,60,23],
  [66263880379952,739061788,0,136321081,2075,1043,0,73435781150,13320,1710596,0,47,342786,0,54,44],
  [42078298113331,68631337,0,960825149,13590,16421,0,35116484373,17718,1509148,0,54,3812149,0,20,67],
  [44027810884671,101323577,0,672339014,543,9216,0,52682693896,9754,3753482,0,65,3676729,0,61,22],
  [0xd3f383d2333,638715718,0,942747689,14354,6199,0,270784672791,1589311,1313077,0,42,806431521,37,17932,17947],
  [33055095600966,338313999,0,675167498,9534,9539,0,82060064560,1066270,4333351,0,27,540546053,37,5925,5925],
  [21084599422749,319243309,0,923287356,14389,2862,0,188980206133,592671,3225378,0,43,303837239,3,11306,11328],
  [34196987117894,1057796,70,456071490,12320,6174,0,172487541014,2501895,3022880,0,8,87566365,67,7220,7201],
  [27660263571782,958662710,2080,372128801,15671,12569,0,271408383240,1127184,787207,47,23,34279209,11,17442,17412],
  [63776288549167,590428690,4160,738338861,5431,7173,0,150878954535,4134691,4403505,23,52,1042550555,55,12586,12585],
  [0x39082a3c36042a,18338949948,5907,167708407610,11543,2305343,0,9097112404245,3818773,992363545,2,35,790957620,9,4677,13839],
  [0xe101f05133b1b,287764396042,524,138147341094,1825,2371610,0,69299818281520,2692883,205535024,65,30,856175109,19,12292,3086],
  [0xb432a0f0f19,221126913,1284,34829649184,530443,2769201,0,164218609415,2041884,271587648,56,12099,709243146,42,14094,1301],
  [9628698892961549,219547902273,12338,60149805118,2097191,4209964,69,34227067425332,2230321,890316851,70,11822,739785275,0,17933,14647]]

def table_71_18 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1803522149,
  71,
  1,
  0xa5a1858b48f8e7f30dce,
  0xa92bd6e980af2dfbc004,
  636782903524609,
  0xa91b39b19493425d3cb4,
  1,
  0xa21fb01c837fcb803f7b,
  71,
  1803522149,
  0xc48842683d738bfa2ecd97d889df7f79,
  0x22fb96c7a19e427f1ea2aa8578fc129e3,
  0x136fbebe6a08cca0a5ba6f18399b76,
  0x177a8623c98d5ca182455848bd37058d2,
  1803522149,
  1,
  0x136fb974d5bc06c29c2db128566976,
  0x22278d47a1018742c2d412fb485302edd,
  0xa5a1858b48f8e7f30dce,
  0x24bd9a3362506b86293afd2c473038e57840729,
  0x12a06c21aa213072f6ea1208c9f957,
  0x23f8ccc01074e6fe2d0403641791ab992ad4f6e,
  1,
  0xa30957d1f8ec3bc5aaaf57241c331ee864da949f,
  636782903524609,
  0x126686c06ec1690fc3bf7672edb17a166459eeb2b408ca8f40,
  0x1b504536a3be760e3388aeb05d31a3183907619a2a45d2f1f3,
  0xa91b39b19493425d3cb4,
  0x503da72160536b783ac4b855ab3424d72340d59bdced9,
  1803522149,
  0xa92bd6e980af2dfbc004,
  0x17326e74f4fbfe55298aa7bca452b013271b7f64f54665ed1a2c3,
  0x35da7b87a6ae62020cb163f3ca9a225e1fcaec07b49ec,
  0xa21fb01c837fcb803f7b,
  0xb88bb13a2e98b696ffba4304a05941164315b1ca0d8753e0f3b2,
  0x341426277456e81177ab080389bce637a96939563fe031380abf,
  71,
  0x19106e7a9b08100c1a665f152d6f3bfb106968132d7654840830c,
  0xa91b39b19493425d3cb4,
  0xb830517dc0469635f959b94933d59ef63a785e136e8c6a05b982,
  0x4e5750373f701bb553e596aa89dbf3abef4f7c2f3a805,
  0x147058c4e826b278e380f7ed9aa0f1090b42cb85453feaef9bde2,
  0xc48842683d738bfa2ecd97d889df7f79,
  0xe36003bf734b0f70f1415d2c06869f65700054caeb772236a48bb0c9e1cb,
  0x664c971438d6d9b467140ae4e6ed5d595ccf18cddb18f0ade90d73,
  0x22fb96c7a19e427f1ea2aa8578fc129e3,
  0xa21fb01c837fcb803f7b,
  0x51f9a6d36b175cc2578255ce9e64ec24fc22e0e592139562b1e66e2bb71d,
  0x642afe79d780b5f5ece7c344f9f599209881668567fc191cbb4756,
  0xb854aad0e89c3fc4131390f2f99ffb539cbd7aebd526f8357538,
  0xa5a1858b48f8e7f30dce,
  0x177a8623c98d5ca182455848bd37058d2,
  0x7de6a2af25ec0123eb476d104704569a4d5987c7a6bfd21e9ac8f1e77,
  0x4dc7dc6cf44af9d7f81e85140a452dcbd304bfd8e7248bb42753643a5a8049acc,
  1803522149,
  0x4b10a2e1f1dec51a459cf4cf990323443defb924f382ec091d36425d8bba10ba6,
  0xe5c4a417ad762e5d6f121f807324f0d8ae28f31890c748a833e579f572d6455f3a,
  0xa92bd6e980af2dfbc004,
  0x43c7ef34444d50b59d00f38e9eb38f3ebcbfe51e5ad52a862c55523996a071ad27945e3fc2,
  0xc083ebf1f06a964b88a285c13539ccd1e20b39ea9357bb86fd2c,
  0x136fb974d5bc06c29c2db128566976,
  0x23a3c5e4b600ab4b0d71d1df1e8b744ee083874124dd3865dacd94e2e3120ece704f3667c8294cc,
  0x22fb96c7a19e427f1ea2aa8578fc129e3,
  0x22278d47a1018742c2d412fb485302edd,
  636782903524609]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_18 : XiongPacked.checks case_71_18 table_71_18 grid_71_18 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_18 (x : ℕ) : caseMatrix case_71_18 x = Grid.eval 71 grid_71_18 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_18 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_18_1 : caseMinor case_71_18 case_71_18.m1 = XiongDet.ofListMod 71 case_71_18.d1 := by
  apply Grid.minor _ _ matrix_71_18 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_18_2 : caseMinor case_71_18 case_71_18.m2 = XiongDet.ofListMod 71 case_71_18.d2 := by
  apply Grid.minor _ _ matrix_71_18 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_19.p.Prime := ⟨by decide⟩
def grid_71_19 : Grid := [
  [17535878680,2302468,0,2040636,0,25,0,557976363,22,2061,0,0,4150,0,0,0],
  [0,0,0,17535878680,2302468,2040636,25,0,0,557976363,22,2061,0,0,4150,0],
  [0,0,0,0,0,0,0,17535878680,2302468,2040636,0,25,557976363,22,2061,4150],
  [0xb0b3e140d02,924137480,0,875366169,24,10036,0,267314135327,2068,2819637,0,0,1901089,0,15,45],
  [0xd0b1607072b,822479666,0,809505084,5676,17477,0,138380708384,13862,2359816,0,3,3211526,0,12,53],
  [0xc461d3a2508,707800380,0,1010251291,13875,2615,0,293016383489,2109,1581336,0,59,471812,0,32,5],
  [17889545699651,1124547877,0,807747141,6982,5411,0,219749943573,6929,3749400,0,65,1452339,0,13,44],
  [0xa00140b1a22,1043019554,0,574960417,3866,8219,0,111989763119,4118,405021,0,44,923444,0,19,37],
  [60491413919508,67124487,0,1144989196,10768,6717,0,86638007071,5895,270903,0,38,1572873,0,39,43],
  [53069005654310,238617919,0,272508696,15170,11318,0,116334211590,3677967,4339494,0,59,1127949613,42,6969,3363],
  [76983852799489,490549049,0,321786176,5431,65,0,245233426221,70470,3294518,0,46,85536282,36,14101,9508],
  [25306838280999,721831229,0,235679550,11068,1325,0,224431456293,4470848,3869254,0,69,942157891,35,12341,7969],
  [24482139801392,809764366,70,303775501,9742,10271,0,151368108335,661257,2176555,0,14,841353003,25,13586,3855],
  [71744243515145,151011883,12602,859965195,15132,13633,0,108196798018,4598570,3867690,68,47,807222554,1,7981,14624],
  [23343721760040,655038990,8198,152769339,9477,14918,0,39414270503,3804481,2760773,56,63,977027139,20,17976,15402],
  [0x331b2136221129,133583815945,17164,236760275518,12053,1573437,0,0xd11220d2900,3803424,18560010,64,25,907089216,47,12048,10005],
  [0xc4215161b3800,103434497801,17950,163397441335,16919,919566,0,53880836135220,3939129,707866889,16,29,975583502,5,7450,13324],
  [8201403647861303,249931242032,3605,73383810324,3215914,1906990,0,6623531699518,3556108,453838914,60,17467,641931028,20,17157,16961],
  [853504608895779,189938677261,15368,125194285606,3220775,3745569,4,7735791129108,4203047,640950579,29,17415,775766559,1,7943,5663]]

def table_71_19 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1599155643,
  71,
  1,
  0x876572d256c42bd9d3c1,
  0x50b16ce647e2e8015173,
  564016529617353,
  0x86bdd7be9e44f4d57d5a,
  1,
  0x757a9ddd86fbbd50ea2d,
  71,
  1599155643,
  0x185088f75d5d722f174aa92828434296d,
  0x5a63b988f87234aebe00a6587668ffec,
  0x9500bfe80f10ac49d4f1852ba653f,
  0x16b7bd42ee1f7493d84a0fb4c7e283cd3,
  1599155643,
  1,
  0xf637b1ee2eeed197c4453fc107d50,
  0x8037e7d398f9cb5b049755171916138e,
  0x876572d256c42bd9d3c1,
  0x118663407103b6696575ff7a95b8ca09e689947,
  0xd5d5173fad48afe54c3a61e0f8821,
  0x1c822c226c68095785b6d522990a86bf7612b31,
  1,
  0x92f15f53eac22ef49bdb7a2e62d1481b2e213eaf,
  564016529617353,
  0x40b0915d87091245996d8521f339e82fe34eeef227a0233b8,
  0x74b1cbfaaceb9cd854c26e9f7e6e9bd91fac8958105156dd7,
  0x86bdd7be9e44f4d57d5a,
  0xcf5d0b0ddd84f660083589a2811157e06be0dc998ee4,
  1599155643,
  0x50b16ce647e2e8015173,
  0x10138e434dcf604c91b3b7fe6dbb902676bae563896f6997f1ad7,
  0x341d55c786d222b3231a899220dcd2597fcb8a3ac00b5,
  0x757a9ddd86fbbd50ea2d,
  0x6957745a186065871c6bcc3f326d06da7654ff3daaf6da8af5a5,
  0x153c3a054387f826c4a8b2786bc5cf50bd693ae2c46b50f595505,
  71,
  0xd58a4bcab5aed0067c503839411753665146f30a6a306a8c32e2,
  0x86bdd7be9e44f4d57d5a,
  0x31d7e573e55b11c76493dc5fe86e35b27f199ac0b77dab05e576,
  0x125eb1d4143219be51c4834c62e45e658edc8572e5412,
  0x9e9373aa3d24bc72b0f8416d94d3bf038d8b883faf353bf29103,
  0x185088f75d5d722f174aa92828434296d,
  0x2600d50c63c94dc557842772380b7b1a2bc08bc96eedae7cc854638f438d,
  0x3103d5a1a62852bcd4f44418f1c3376052dc6e3966c5693b433d79,
  0x5a63b988f87234aebe00a6587668ffec,
  0x757a9ddd86fbbd50ea2d,
  0xb585759321ab2231ee8f4ca3dceb2f7d1aaecfba1886c3a866df613a65a8,
  0x4edcfc48f295d772eb17ead60fd88e43c536e949cf47eacc151bd3,
  0x66aea7cea333c5fbac0912bd113c90b3c7c53497d606a4acf341,
  0x876572d256c42bd9d3c1,
  0x16b7bd42ee1f7493d84a0fb4c7e283cd3,
  0x70cbcec490b3dcff2a70702975fefc355f0ce5a7dafc512445c9d385f,
  0x432708ec08e87ca0df0f8caf61ad5d469ab057b442e2edbc3d92c73a56b4b046a,
  1599155643,
  0x2fd55df96611f6973259338532eac8395d022ea13bf2fc7d2ccc1a1fdf770c53b,
  0x30e8a858120fffe9cc891bcde9322380b812d1ddce02e2b3a13af86162a0289faa,
  0x50b16ce647e2e8015173,
  0x515becd3f7a314f6751399ca17d050518408e3f422102307fc04092d8eaec97c5d6585b98d,
  0x1c1177588df5da651a9f7c5274d5c98d485eafe9e660108f17015,
  0xf637b1ee2eeed197c4453fc107d50,
  0x5a1b0dea537ffdbb319c25badc646ce3308237ff94543a8cdcd81687f7c8325fe7ef63b861ed75,
  0x5a63b988f87234aebe00a6587668ffec,
  0x8037e7d398f9cb5b049755171916138e,
  564016529617353]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_19 : XiongPacked.checks case_71_19 table_71_19 grid_71_19 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_19 (x : ℕ) : caseMatrix case_71_19 x = Grid.eval 71 grid_71_19 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_19 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_19_1 : caseMinor case_71_19 case_71_19.m1 = XiongDet.ofListMod 71 case_71_19.d1 := by
  apply Grid.minor _ _ matrix_71_19 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_19_2 : caseMinor case_71_19 case_71_19.m2 = XiongDet.ofListMod 71 case_71_19.d2 := by
  apply Grid.minor _ _ matrix_71_19 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_20.p.Prime := ⟨by decide⟩
def grid_71_20 : Grid := [
  [808992582,4399145,0,2501178,0,2,0,54215697,24,13106,0,0,1852,0,0,0],
  [0,0,0,808992582,4399145,2501178,2,0,0,54215697,24,13106,0,0,1852,0],
  [0,0,0,0,0,0,0,808992582,4399145,2501178,0,2,54215697,24,13106,1852],
  [40790264252709,557989140,0,1158432313,17,2607,0,275097658399,786,1522477,0,0,266310,0,54,0],
  [36452075384348,1145118003,0,423762246,4135,4647,0,86624114456,1822,2898733,0,9,1640237,0,7,9],
  [48555077611811,940653856,0,169943596,17983,2611,0,125463903279,17704,3289345,0,66,4333370,0,45,61],
  [59443053869363,990909975,0,1093614356,12549,6919,0,39611470890,7489,4131901,0,32,4602891,0,11,67],
  [60610798822186,1160317227,0,943202877,5633,14130,0,159636727824,6168,605750,0,39,398134,0,36,49],
  [33084687065864,336934690,0,573254188,9228,12098,0,241378083599,1312,139034,0,38,4261401,0,40,12],
  [34300317992710,607061298,0,1074797068,5165,1564,0,245216781825,3880490,3685654,0,28,151134755,59,2867,6162],
  [0xb13391e1605,305990930,0,302332450,11294,3105,0,275552274242,3220738,72501,0,49,874973990,19,8240,11299],
  [67152319156496,506004019,0,473628694,16392,15158,0,176282352439,1515539,2437424,0,3,606339092,47,11268,6460],
  [0xd22213a3e21,221916485,70,403260197,7732,3620,0,146918092356,200988,4002325,0,22,858210373,33,3893,16642],
  [74913947126021,841106203,14127,688400425,7429,529,0,8643944005,2500666,3671065,62,58,270480945,30,15114,4934],
  [42972137723423,706488099,3090,570887686,17704,16397,0,194281020712,1391368,1456180,60,36,219033378,11,2060,2829],
  [4790792098562337,121369725476,5133,85918682115,17218,1708585,0,55173203695370,2036240,1161827653,29,46,623978498,70,4907,5928],
  [0x2a34030b320b04,279913628469,13324,68773742369,4888,2298900,0,44105220763927,3347458,691544607,47,12,189136948,58,13829,13827],
  [0x4033040a0f070c,5336077631,1328,197637573394,3606849,2631728,0,18889419265329,721693,289220880,25,15918,18881070,1,3094,11021],
  [0x3c1a1614222712,60669824023,800,163527526930,1709637,537878,13,27690075762950,1245956,253957678,29,15171,505954311,56,2866,3906]]

def table_71_20 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1569446110,
  71,
  1,
  0x723d558c82fb112539b2,
  0x53f1324e6eeddcdfc84b,
  554899758499430,
  0x41b402b3cd24bd704729,
  1,
  0x51ed22bd67e2402aa098,
  71,
  1569446110,
  0x9b0ac842133ccf3bc1642a587e739890,
  0x203e8590b4f6cbedc04a73591ceea4efe,
  0x9b79af0516aa5b2422d649084b747,
  0xa1b80ed1c6e14d142a19f716dc234ac5,
  1569446110,
  1,
  0x74ad9a853f152200aa196ce75a4d5,
  0x1dccdbae19a2dba3136575f62414d339,
  0x723d558c82fb112539b2,
  0x123b077c7815f80ac1ed6386c3c6af8db796fc0,
  0x9508f970fc51760737de94f249d0e,
  0xd83cc8c3e9e684c51613b6430881c269c139c9,
  1,
  0x74983265aff38e459b971107713de6608e3cbd2f,
  554899758499430,
  0xa68010242f66516d9566af05373d50ca588541cd325680b91,
  0x2e77c66f25c72f3aa1812ad25dd1da137fc201b919df97a61,
  0x41b402b3cd24bd704729,
  0x49f6403d2c438af4c0a1632fd67605bd8d1c34c2824cc,
  1569446110,
  0x53f1324e6eeddcdfc84b,
  0x19b409f99a281a10c999ccc35732067356180d825b472933d377c,
  0x172efd09c98c28db5a9f8569e907132d505408122c879,
  0x51ed22bd67e2402aa098,
  0x111a397d4e51ca2e062653410554e424dcef59cae8ede7409d51a,
  0xfcc5b00c4bd831cb2f5b0350125bf238ba0080edf367e64345e,
  71,
  0xec8d96f8f09828afb66ce891cdce6a61068bdfb523208ec0b4fb,
  0x41b402b3cd24bd704729,
  0x15777792552d56149d06829b084c9fae95df55be23e5f9cfddea1,
  0x444391e37481016cc8eb64a1069355106a5805ac626b,
  0x1d1defacfef4dd97b4d99696e082ca2aad40028d682190d675dcd,
  0x9b0ac842133ccf3bc1642a587e739890,
  0xd122dd9527b8e39c9d2e0f366b9ab00e4d07384e2c312df32d632836c34d,
  0x3324e35beb343b6a16efdbd7136108de9ec911f1c48847015a5f00,
  0x203e8590b4f6cbedc04a73591ceea4efe,
  0x51ed22bd67e2402aa098,
  0x2bde31d0c4550fd81f6854a248d80965808e7ac331f340a469cba9b0fb5f,
  0x2440364457c41c911132126bb32bb78db964686f27338dbbe4129b,
  0x102cc22031ad0ec9849bc1658eb1f8f8a6cee5b1360181f1865d4,
  0x723d558c82fb112539b2,
  0xa1b80ed1c6e14d142a19f716dc234ac5,
  0x593118f72e8bc896f5ef36a3674212b027e1849d7268e5727e01b8139,
  0x62a390c5969e0628a3b391ba8acd5a6c4b1d7a212ccf0a73c889255609c71d91,
  1569446110,
  0x407bb52e963b5db7475e7014b2e7719c0d977a38f1ad619862af31a147a1d5bf8,
  0x7f253c9e9efb7bd30947fbc70fbee24f0f146a67d350a4c7ae484ff75a0e1214df,
  0x53f1324e6eeddcdfc84b,
  0x176bbc790c57bd2b0d3a420d43e227faf77a09798c151fadd0040d6165b5e21a67bd0da918,
  0x1a5935e501e0cfa77f0d68cc12f359625faca8e88915d8fabc4d7,
  0x74ad9a853f152200aa196ce75a4d5,
  0xd8c9ed2f25cae7843a6537d04d2797dbb7673abb4ff07fabce4876699eaadf4b69e08ce4e022c,
  0x203e8590b4f6cbedc04a73591ceea4efe,
  0x1dccdbae19a2dba3136575f62414d339,
  554899758499430]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_20 : XiongPacked.checks case_71_20 table_71_20 grid_71_20 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_20 (x : ℕ) : caseMatrix case_71_20 x = Grid.eval 71 grid_71_20 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_20 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_20_1 : caseMinor case_71_20 case_71_20.m1 = XiongDet.ofListMod 71 case_71_20.d1 := by
  apply Grid.minor _ _ matrix_71_20 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_20_2 : caseMinor case_71_20 case_71_20.m2 = XiongDet.ofListMod 71 case_71_20.d2 := by
  apply Grid.minor _ _ matrix_71_20 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_21.p.Prime := ⟨by decide⟩
def grid_71_21 : Grid := [
  [125008364557,2438682,0,4601664,0,62,0,1044255746,5,2571,0,0,1038,0,0,0],
  [0,0,0,125008364557,2438682,4601664,62,0,0,1044255746,5,2571,0,0,1038,0],
  [0,0,0,0,0,0,0,125008364557,2438682,4601664,0,62,1044255746,5,2571,1038],
  [54173382279215,1007493920,0,721620504,67,10307,0,284157609486,13614,2960923,0,0,598066,0,15,25],
  [48525063304495,1175262218,0,656616253,11014,7230,0,26190616097,11272,2832390,0,50,1247769,0,37,7],
  [17657635934759,254414869,0,856761872,2600,6931,0,223626669849,1556,2621736,0,43,2690851,0,66,28],
  [77047922829374,539233829,0,320611106,5378,3122,0,90364527891,1548,2633785,0,69,274750,0,15,42],
  [0xb34221b3621,369433616,0,1043202579,2370,11590,0,43101533706,9492,4523265,0,60,17433,0,18,12],
  [22050885941828,538779906,0,555353126,9728,4902,0,90548547336,7184,606482,0,64,2097712,0,66,66],
  [18855043211296,1057170717,0,807670551,4668,16947,0,283770886697,1653307,1583888,0,27,1059204396,28,325,9285],
  [18851135175485,822094337,0,1125521171,13850,3858,0,275852628273,3548461,3018006,0,64,523703358,14,1295,9738],
  [38741028839977,788937995,0,402656320,2622,8960,0,39059538462,540971,2573101,0,45,388304391,56,1558,828],
  [56139838598680,637796618,70,605297681,6694,14081,0,240652459023,1588269,2628101,0,40,1159337994,31,4663,2339],
  [44200634760245,119611191,7202,1077739550,14146,6688,0,120782341443,2498314,2303517,21,35,704975124,49,12323,6183],
  [26406247729215,725954845,11529,573900058,11811,17698,0,120630420783,4604991,1121820,16,22,319232554,31,10794,5423],
  [9589068994451004,271358698301,2881,129606489350,11324,4004662,0,53026354829340,475171,1091903744,26,29,706024233,26,5395,3879],
  [0x40136320d2d2d,193861789765,7722,267329806644,322,207119,0,0xe2d340c1e43,328988,269764118,58,41,405157912,49,17683,14848],
  [5630806232006962,51858838572,6196,297328122397,1843774,2361926,0,77061027922208,2632251,909510446,18,5436,369376771,56,16903,1055],
  [0x3d093604100b1e,26913277500,5154,112240248093,3671103,2297119,67,38629859333922,2360337,990518576,33,10764,524230954,39,16433,12860]]

def table_71_21 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1323564885,
  71,
  1,
  0xa0e775bd1db726e9cb60,
  0xdda636c51971500856be,
  472957074322935,
  0x678bda9ed7c5a3a399e1,
  1,
  0x3f1bd70bb6bdf2d447f5,
  71,
  1323564885,
  0x1828375b9879d192df60ab8c3b1c68804,
  0x19442ebc17356ac7020b0f5506b379547,
  0x19828040286cf8230e2fd5732fb64a,
  0x65a74de64a15637f5bdee53bfaafb402,
  1323564885,
  1,
  0xbbebc0aa4d89536998313cf422fa9,
  0x1d17601df1465501c22bf230db6878,
  0xa0e775bd1db726e9cb60,
  0x30234c2aae5f1fd281301e5c13b09ecb1e7bfd6,
  0x749c2b45d09b9d48e0126d822631d,
  0x15bbc86fb0d877fa9c643abdbde452e054a5211,
  1,
  0x7f838d22544ebb948ce06624b53a073f788cbce8,
  472957074322935,
  0x18d66741213dc2129700e167d748fac2e682ebe387be3a24d3,
  0x115bf60e5e28fabbfdcee4cd72817862e03606b0cfbf4e3094,
  0x678bda9ed7c5a3a399e1,
  0x39f573d48575caf25abccd7324dd1282db7a3d9b77137,
  1323564885,
  0xdda636c51971500856be,
  0x17c29efe04ef5f2b8eaa5f93b2b2f5e8f9fa788f2e47b852b88cc,
  0xe91fc072f28d83e33b7794bc646e0a3e6c5c6ee7ecbe,
  0x3f1bd70bb6bdf2d447f5,
  0x17a95b8d3a834be8438715c7c78f1b076e19555e029b3babef403,
  0x14fb2f60d3c825d77cc23f8b1de06289f96f5976a822142f8ff1,
  71,
  0xd304d4865fadba44c0f8628c1fc6e3f56dc5de978b65ac7f681e,
  0x678bda9ed7c5a3a399e1,
  0x518d523c2b31a0a88a281ff0b517cb58fe743174991f4685d503,
  0x41f486ced07e2964fc215a6825e37ab8d0d2badde2,
  0xa6d604e89bb5318958e8afec9489b248b96f52b6bb5d41b3c451,
  0x1828375b9879d192df60ab8c3b1c68804,
  0xa186ed578149b1cec1c94ed66c41384f5d40cf05aff0a7a92636daf3f176,
  0x8643a8b5143ffbb7b0a62b13fd17fdc1451ee3fccd5ee7526a9028,
  0x19442ebc17356ac7020b0f5506b379547,
  0x3f1bd70bb6bdf2d447f5,
  0x44365823c87caed13bda0b2a81e877dbe3ad2d046c6681e01d4276f8395d,
  0x3bafb54158c444a8614756a6339b87b0852e05cf3344f0eb2205c1,
  0x8636bb16d7876b6a770a2a6de8c02fc8ffdfbfd37a42bc0833d1,
  0xa0e775bd1db726e9cb60,
  0x65a74de64a15637f5bdee53bfaafb402,
  0x63a786638b7f125a3c698baa8b91368befcf526d7b8f49640fd494628,
  0xb48cfc7a40b9b80dda262cfe0a8060b65ec73038b020c29d8e38e79657cb7f66,
  1323564885,
  0x15e2bf89274ae34d5494f9191c244ed77fb29af38eda9c90c26386c749f0d4685,
  0x1340472f31bd322651102ac4358e46239db90288ba4c5c25a571bdf52bce1f72893,
  0xdda636c51971500856be,
  0x41f520da90a6da9c5d9da78e0cdc1badfc3401eb1ce13a4fb22ca9203f9014f49260faba8e,
  0x6863f77482787b45f3181549f024e89978fdac0dc94ab0956b93,
  0xbbebc0aa4d89536998313cf422fa9,
  0x76dfc04477b891d0393aa98ccdf369e1eb4417b970ba6c64df1fa196317ebbd07dcc092abbfe15,
  0x19442ebc17356ac7020b0f5506b379547,
  0x1d17601df1465501c22bf230db6878,
  472957074322935]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_21 : XiongPacked.checks case_71_21 table_71_21 grid_71_21 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_21 (x : ℕ) : caseMatrix case_71_21 x = Grid.eval 71 grid_71_21 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_21 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_21_1 : caseMinor case_71_21 case_71_21.m1 = XiongDet.ofListMod 71 case_71_21.d1 := by
  apply Grid.minor _ _ matrix_71_21 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_21_2 : caseMinor case_71_21 case_71_21.m2 = XiongDet.ofListMod 71 case_71_21.d2 := by
  apply Grid.minor _ _ matrix_71_21 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_22.p.Prime := ⟨by decide⟩
def grid_71_22 : Grid := [
  [262398814762,3085364,0,3743268,0,43,0,151717924,62,11318,0,0,3124,0,0,0],
  [0,0,0,262398814762,3085364,3743268,43,0,0,151717924,62,11318,0,0,3124,0],
  [0,0,0,0,0,0,0,262398814762,3085364,3743268,0,43,151717924,62,11318,3124],
  [72809158418732,1011170334,0,740830466,11,11558,0,56975427092,12829,2101512,0,0,2304788,0,46,41],
  [47507777532713,556209940,0,438250780,13623,7199,0,137675093789,1087,2305321,0,33,1452804,0,41,29],
  [24353038675764,1061357850,0,305410581,5414,15881,0,13288872765,537,4138508,0,68,4011323,0,4,68],
  [58524401479953,1026427418,0,1125852196,17705,4403,0,245655349015,11818,1643568,0,51,459270,0,50,9],
  [31066021431808,320413509,0,790905630,16707,8006,0,236241369373,1035,4457017,0,11,3813120,0,27,31],
  [59588527654442,35530294,0,791159618,3868,5644,0,73100761124,15880,2693942,0,8,2169653,0,53,64],
  [26616383547174,269171969,0,1108490518,7453,4103,0,190103108643,1323547,3682840,0,68,470423062,25,14881,284],
  [45368060090645,155402753,0,440148544,3610,11067,0,74056601880,4402956,4259879,0,25,621162766,9,7990,3615],
  [53060380854076,960040725,0,942095379,13340,9770,0,137945560099,462877,1516091,0,66,406009354,35,17947,2818],
  [77138384791351,287378947,70,893583419,9990,9753,0,180409413177,2492698,2374668,0,4,655368738,43,6429,2306],
  [2388154976770,539301444,4617,439553346,14915,7443,0,107714062132,4142356,3292686,38,8,271926297,41,5901,7962],
  [36525528400432,385952297,2857,557850175,13634,17955,0,18004640281,861450,4587590,39,13,135672892,68,12086,13126],
  [0x412e233640303b,112494980672,1345,4331547418,5408,2499894,0,8890767119671,4528963,790503456,50,60,4599873,60,2875,2105],
  [0x293820173a111b,253793155629,1564,22249480509,9796,3146246,0,44217396365313,4331010,370019080,60,45,218767382,27,4145,11034],
  [0x46080c3a333303,120682655260,8500,189973011762,1196296,3675677,0,27702692625676,3488541,121119046,46,9782,1128080197,45,2601,11571],
  [0x242d17210b3626,283920898605,4099,227953615380,2172949,408643,54,70541183959562,265499,892483635,10,11811,1042886702,39,8963,12094]]

def table_71_22 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1076960376,
  71,
  1,
  0x1daab3ab3818923bc416,
  0xc001918dd774a355331,
  382043761283466,
  0x7055483b3026e3f5d061,
  1,
  0x69a680fd3f5b28b955b2,
  71,
  1076960376,
  0x201f218ccfa6852cc1b5b9989744da454,
  0x106faed048703d126448854c2312f9065,
  0x1379491510427417e093711e3870d,
  0x92f1b2b9bc123dd0e87f09ecd6a0b2bd,
  1076960376,
  1,
  0xcf4fa72f2d88e7542dd558bd18213,
  0x90ec80d766ffb980d42d395bccba1da7,
  0x1daab3ab3818923bc416,
  0x29b2da20518612cf0445bf12066aab54c64d1d,
  0xc25ccb687974995d9595c7a009a34,
  0x17a450ef9f8b58d7195b3e59707da3d01e3281d,
  1,
  0xc902e504b2a182382649b99cd75fdb065d40c3a7,
  382043761283466,
  0x17a8fcad04eb2597f0b89f00f07bfeec4be8349b42187aba13,
  0xbcd502e2207150fcc7c30bf654c7f43ac526fe9787da45043,
  0x7055483b3026e3f5d061,
  0x25b4946868ba90440809586641b87565494c94c97e7cd,
  1076960376,
  0xc001918dd774a355331,
  0xa5d1ac04d28f27b99d55c467330082abd3319ffa7f3a9a2eb190,
  0x150ef92e636669958fe6e2d62e9291ed83508293b8db7,
  0x69a680fd3f5b28b955b2,
  0x193958a1b72224eb8bc19963cb25c1b3e82c7c8cd9a7ccae79b52,
  0x38f099b88b185e4b83a850e9972f7a8c2c25b5f8bc5a4994192,
  71,
  0xf7b5fa5918961217986c7a3ab1d42ea232595f2f63266e93548a,
  0x7055483b3026e3f5d061,
  0x1a72eb2729f3e8b74f16f8833489f3c5642c11680d849efd1d070,
  0x14c4c9605d11d0fcfdf7eb8428317dfd87e5d41c8022b,
  0x4fa034c8ec28f9153bc197845ba2cc58f87d01a9550bdeef04c9,
  0x201f218ccfa6852cc1b5b9989744da454,
  0x68032df9dee0376f4b17e0dc6b6088f4dccefa888f9f3c10d610e0ce3fc0,
  0x667ecdab7dbd35e1173e8be749628310f9a0f7f3e571ac73df54d,
  0x106faed048703d126448854c2312f9065,
  0x69a680fd3f5b28b955b2,
  0x15c51f75d235cc20d3f75d54ebb647a3e7883764e3d189e78fe4e68c61b1,
  0x4210993cfb401fd2f05bae4519fdf3c972d800459b95032940e633,
  0x2011fa5c9cd82f86f0caca46a600b4cc1bf2fdf1859190326da11,
  0x1daab3ab3818923bc416,
  0x92f1b2b9bc123dd0e87f09ecd6a0b2bd,
  0x9d586fdb11ec6ad72ab4082dfc2f5d2ede7ec2ed6d4cd83fee46365eb,
  0x128edb13ed28f987442dfd5a1aedf6bab736a5afbda3b97667b3871757ddf32b3,
  1076960376,
  0x299210929417c4b67ddb86f7a7657195dc621ecc2f5be05ef0f04811685cdcb21,
  0x12559dd821981a6884c29f5086310e96e5829efe83cca4fbf21b4a4afb0ce5b6cc1,
  0xc001918dd774a355331,
  0x63a1152b6d3365a4eb9628b53981dc25c45542ccc112a9b2e2feeb4fb133fa308c46d6ae9e,
  0x19ec005ed5a819204d4afe6588f9e207e463322338e8ca40352b7,
  0xcf4fa72f2d88e7542dd558bd18213,
  0x249172c13d1ec706378187274f71564d6129b9f2ff7afaae75d2a88b3fbdf3e10169e24d08bd4fc,
  0x106faed048703d126448854c2312f9065,
  0x90ec80d766ffb980d42d395bccba1da7,
  382043761283466]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_22 : XiongPacked.checks case_71_22 table_71_22 grid_71_22 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_22 (x : ℕ) : caseMatrix case_71_22 x = Grid.eval 71 grid_71_22 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_22 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_22_1 : caseMinor case_71_22 case_71_22.m1 = XiongDet.ofListMod 71 case_71_22.d1 := by
  apply Grid.minor _ _ matrix_71_22 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_22_2 : caseMinor case_71_22 case_71_22.m2 = XiongDet.ofListMod 71 case_71_22.d2 := by
  apply Grid.minor _ _ matrix_71_22 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_23.p.Prime := ⟨by decide⟩
def grid_71_23 : Grid := [
  [194418645303,3881788,0,1452100,0,65,0,907099908,64,5696,0,0,11056,0,0,0],
  [0,0,0,194418645303,3881788,1452100,65,0,0,907099908,64,5696,0,0,11056,0],
  [0,0,0,0,0,0,0,194418645303,3881788,1452100,0,65,907099908,64,5696,11056],
  [5713484723245,1161633078,0,690755627,43,15931,0,39696345378,14615,3351553,0,0,1912382,0,36,8],
  [4635229294126,1059005194,0,154737947,10515,9788,0,155361086218,17477,3616008,0,55,3687725,0,56,15],
  [35340152473394,1126906176,0,20841729,16698,11288,0,77448167998,12588,3802379,0,11,212994,0,18,40],
  [7877189645083,455348034,0,689508411,10020,10771,0,241696309512,12574,3877939,0,35,4200734,0,34,68],
  [47559333062409,926826775,0,791622146,14116,17698,0,4532671261,5646,3548462,0,53,2824762,0,19,23],
  [71555164477967,623650084,0,606734598,7476,7488,0,47513206835,9754,4076089,0,6,405561,0,1,53],
  [57226816072514,1128664867,0,271454527,5645,16652,0,30705261105,4340244,661774,0,30,976039736,15,5391,10752],
  [67302608216614,910361153,0,991839784,7690,16646,0,64928353295,4336655,2573368,0,61,973617157,30,5378,10805],
  [29687822758959,288037443,0,371722764,5437,9238,0,73052324154,2835726,270340,0,17,923736091,7,1090,2080],
  [0xc0a3a142123,218448905,70,889986848,9262,9274,0,43088489763,3554109,4006180,0,64,691617343,20,11063,3903],
  [3497179683381,758185995,7749,36569097,13087,6448,0,69259235085,2432264,408114,16,23,117519879,52,4136,8221],
  [77013730657284,1144259598,1801,792664584,16192,15361,0,223593639219,3556160,3289924,70,24,992609552,42,799,1591],
  [0x7252041112437,125728465686,15159,95378674179,1079,2440727,0,51840693385984,3946253,102703886,22,2,926486568,26,1861,295],
  [595030188243250,253723030561,8252,245754312456,1055,2704406,0,59675454356754,405527,371470662,36,55,469910021,37,1025,14149],
  [0x2416233844012f,292462724925,11786,35505061165,1981252,3870228,0,54099496477225,3280959,806952964,34,4161,523769412,69,6942,16675],
  [0x40390f1f3a3d09,60971747617,2307,22114337285,2439218,2703140,4,8998191903008,1062715,151913537,0,3854,891893528,36,17713,1087]]

def table_71_23 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  598793513,
  71,
  1,
  0x6ffbfc812c1d7bab7ced,
  0x70b909dd81f85f48b49,
  0xbe521fff32ff,
  0x8c25e8e9b9b47f858ce,
  1,
  0xea2ce874badcc68ccf05,
  71,
  598793513,
  0x1e7f833c462f1c081ccfd1fbe6e2d7676,
  0x1d6486887d7767c2281d62b50a7a9bd82,
  0xcf4d6b7246563c0c8d8d957e181f,
  0x852e20e29158762944543711e1f6367e,
  598793513,
  1,
  0xd005a29880be80f0eacd2b0717b0,
  0x177571d908e45ee9e831c504f80861324,
  0x6ffbfc812c1d7bab7ced,
  0x187b004c566fdc4f832d927b6b0aa2e5532c17,
  0x1b207d0c170753e6451e9aa7cbeac9,
  0x125d389e66ded012a8daf1ee9e50ab30e11de8,
  1,
  0x997854f4a996c9b589ace17546126adcbb7eca51,
  0xbe521fff32ff,
  0x16a17183b09a3ae475ff1ced64051156b6ef608e561325d09f,
  0x183b15d077ddcbb6cce9bd4085898efe1482d5e52f976801cd,
  0x8c25e8e9b9b47f858ce,
  0x436ce61fdf55445d742f301d493387eff026720948d68,
  598793513,
  0x70b909dd81f85f48b49,
  0x1c98dbde001141743987a21ff0b50fe047b01a23f8b72b5977021,
  0x13181d9218832e151d50a42907307956da3ec49e1c042,
  0xea2ce874badcc68ccf05,
  0xc974fcbaa8e51f12a70cd278ce34836c62831e64cbea0c3dd71a,
  0x1483bcabb222031679e2f2f90bb8a4a47e6e93aeb7c7deda3f5a1,
  71,
  0x101dd85588b89647507ea1d53ab14f947a947d8a94b2c88ee5347,
  0x8c25e8e9b9b47f858ce,
  0x164f4fb70098684e2ad3c544de701f82d51c6629b507fa5d11608,
  0x35ce20c79052f2a8b7e1bcf9e7d0966238fa90ab05d64,
  0xe9d1607a68fffd8ae6ffd451c998999538b9cececc237b455a90,
  0x1e7f833c462f1c081ccfd1fbe6e2d7676,
  0xbc4d2fbdaca88ce7122f1dda53df11c09420038b0db5c71e8b88f7a9125b,
  0x443159e98a659b303234c508ffd07d3e66be1e55dc9073aac7eb9,
  0x1d6486887d7767c2281d62b50a7a9bd82,
  0xea2ce874badcc68ccf05,
  0x5eebfaa4863bca4fec86c6399d7955998c3200e13cb0786c1d6f3376d36,
  0x225626c0e749a2adf63b0b393e3ad507aa78ffd9f15f020817cd0,
  0x167840b87f9b55ac232d034c18d29b71e6f90fa5fbbab64d0faf7,
  0x6ffbfc812c1d7bab7ced,
  0x852e20e29158762944543711e1f6367e,
  0x7609f3d40caf36eaa0bf8cdddac4c7f0277ddcadb8d54608bd8969143,
  0xd0ecad3147fb6d28ffd2c5476e70880f62c1ac7555a3612684e4ffbad25133f9,
  598793513,
  0x3b8e4c349659dac05c312c795c53ad6d1e573ea950455c63a60d6b7cc346ee9bb,
  0x11b87cd8ea848b7589133d753c71f7adbb78e54792914f6070cd0f99d927d09fb31,
  0x70b909dd81f85f48b49,
  0x4cba0c36780969097bf7ec1434378f9000c6d0c85213423a0e6d021f3326437f3895dd84c7,
  0x183f22b774c00d9b6b2d41ba2e5ca1e7df51d689ccc337b6b7145,
  0xd005a29880be80f0eacd2b0717b0,
  0x165df901a390e13b244e66b17b7483c5d4802d268a9cd5333568d9332f44689269ad2abecfe8446,
  0x1d6486887d7767c2281d62b50a7a9bd82,
  0x177571d908e45ee9e831c504f80861324,
  0xbe521fff32ff]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_23 : XiongPacked.checks case_71_23 table_71_23 grid_71_23 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_23 (x : ℕ) : caseMatrix case_71_23 x = Grid.eval 71 grid_71_23 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_23 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_23_1 : caseMinor case_71_23 case_71_23.m1 = XiongDet.ofListMod 71 case_71_23.d1 := by
  apply Grid.minor _ _ matrix_71_23 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_23_2 : caseMinor case_71_23 case_71_23.m2 = XiongDet.ofListMod 71 case_71_23.d2 := by
  apply Grid.minor _ _ matrix_71_23 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_24.p.Prime := ⟨by decide⟩
def grid_71_24 : Grid := [
  [163648766531,3089694,0,2044964,0,54,0,118231084,11,827,0,0,12601,0,0,0],
  [0,0,0,163648766531,3089694,2044964,54,0,0,118231084,11,827,0,0,12601,0],
  [0,0,0,0,0,0,0,163648766531,3089694,2044964,0,54,118231084,11,827,12601],
  [47382684440092,657202245,0,774250784,15,14873,0,142422580264,14620,272648,0,0,1646403,0,43,56],
  [67234560346405,33891359,0,136849466,4399,11542,0,124672946441,8765,3347754,0,60,3349008,0,55,4],
  [5747053173516,1126500366,0,825101362,4137,12544,0,56843113746,12330,3621123,0,69,3225147,0,0,47],
  [22085462274596,976365100,0,1074204720,1052,15360,0,258202548502,1074,2173968,0,35,2819907,0,3,1],
  [47348797807655,1044255283,0,792596266,11282,5651,0,202102872069,17200,593475,0,30,4203299,0,61,3],
  [68470539040273,421869597,0,1903655,6919,6210,0,184736096573,4098,3941895,0,41,991792,0,11,52],
  [23176099938071,891697709,0,439108380,9540,6674,0,202635613751,2563129,2884151,0,70,554973229,65,1063,11043],
  [68389217903673,204487997,0,573253948,11070,3647,0,215138704918,3882761,132872,0,57,657734949,42,9529,6468],
  [58274523003962,806815000,0,823667229,16386,15363,0,284123341121,4591174,4538383,0,69,354626339,67,2323,2071],
  [37559526165014,253960763,70,923080724,16394,7220,0,266944195841,533281,4276528,0,14,758258715,1,17925,1849],
  [48615660719874,51134499,13840,373034807,10541,3621,0,73872324886,2110745,3814415,11,47,154346819,29,3622,11322],
  [31886877930510,839925536,531,672532482,15671,3855,0,300899960383,3416371,1327629,53,28,237186116,60,1544,7430],
  [6779640608402446,167673802001,3366,82158230062,13072,3163432,0,36332119787033,149035,68359442,25,49,591661863,64,6972,8450],
  [0xe2045042a4143,22569616404,5684,74122659862,17974,1839396,0,40888980409616,3145786,439567671,15,48,68234004,57,7447,8477],
  [8790857759789065,26610307140,5176,26879795256,3551797,1131321,0,17828547529798,66847,321127454,33,2885,908866334,26,14855,6444],
  [0x61a0003020e0b,61206436103,11846,56072552743,865573,7731,19,67354063683623,3221772,454369595,54,6432,875628032,32,4419,4920]]

def table_71_24 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1659283273,
  71,
  1,
  0xe26866ebf0c12151b7c5,
  0x3882383d466bcc00a3f2,
  591220699671053,
  0x8cbfb6e79b2a5901e65b,
  1,
  0xbf383e61821342e13d06,
  71,
  1659283273,
  0x5baf3bd2f43fcf6bab010d536835c8f6,
  0x653ea377c8305c3ac5149d26fa52c6b8,
  0x67a9f78d21b0a3a4360b043954526,
  0x1d3c94a671bb578dbf131a87bcd2477a2,
  1659283273,
  1,
  0x103259ff312fce435422f47ee4d6fd,
  0x1c91a7f67fb5f2860ba7c9c5402165946,
  0xe26866ebf0c12151b7c5,
  0xc45c3d95b401decbb1e3501cd7fae2380393ce,
  0x164448e60d7163e5fce1eb2f4e191e,
  0x1dd02c0e2b56d9ba8bdfacc64bd8111c38c553b,
  1,
  0xd215d0002bd3b53ca28409aab6174192befeea69,
  591220699671053,
  0x13c053942092b567b8ec10967ad7524c26ae4078d7ba0667e,
  0x17bc6dc91309f0e445cafcbea69f178db28b79a250a5130011,
  0x8cbfb6e79b2a5901e65b,
  0xe8184efd83e24a2036cc118c86cb1d4b354e307bdc42,
  1659283273,
  0x3882383d466bcc00a3f2,
  0x934db06335d398bd20733dee78fba98247e881022c9ab23ad743,
  0x4312364e1b74b901e0192c1ddaf1fab6bb7427246dbd0,
  0xbf383e61821342e13d06,
  0x116f04ea26882c60dba839154d46320ed67472f7573550aaf8a0a,
  0xb06aa4d60785c3604248d6221f39452696ef3bf21b224a9f871a,
  71,
  0x2020a3500aeeed75998d39b6bb0f8cf6c42199e25d88f999c6e2a,
  0x8cbfb6e79b2a5901e65b,
  0x1631c960a2ecb93ea79a1893dc7a6ad24472af325e15c1b5b24b4,
  0x418aa91d9fe1106346488414fe3ca2a266da0565192d0,
  0x2df80c785ff23c7f594bdafcffb9f19bc5949d396021f8561d55,
  0x5baf3bd2f43fcf6bab010d536835c8f6,
  0x294e8591530d0e178b8da8e88931172828c3b5b53c919d890147db0c376a,
  0x2219bf41eab9ecea94f2b51f203dc7967bee282712accbe20670ae,
  0x653ea377c8305c3ac5149d26fa52c6b8,
  0xbf383e61821342e13d06,
  0x7b4ba0e381470e88c40a7017e4788206ddc02da0d62af45dd8f8a5bd9192,
  0x531dcc16a90bd3e31c9a4485a8e2899ea82d7e6e00de88f62688bb,
  0x158d480e3db903295c0fa8aa58518b0d7b6b25aaac39932c1b861,
  0xe26866ebf0c12151b7c5,
  0x1d3c94a671bb578dbf131a87bcd2477a2,
  0xa29de78bb3913e531e2f75dbfe5614a8312d64564c341cee99c5da3a7,
  0x449f5b74ca386c12ad70a5f4d5d52ddff7c8d6e1b3be184fe2b3901812fb80942,
  1659283273,
  0x1362ad6b02f9a7d8db26eeaad47f04f83843672151affa5ed165557b9fdb87c67,
  0xead114f9db2d696307c2d54ca9989ce312e0691901532bc56c7213e59294b0c26,
  0x3882383d466bcc00a3f2,
  0x473a6d227a69baf32b5a11730ed67aa34fb209a5f5bc7b6299b200bb3bc73725bc5c982112,
  0xc0e0c51386557a7ed7dac2d4637891f55e6ed0e9a292850c5d02,
  0x103259ff312fce435422f47ee4d6fd,
  0x6510bd19ec819499f3063f69c0c43d395060ac35fd00e496f875f05c2d52066fc191128806c2d1,
  0x653ea377c8305c3ac5149d26fa52c6b8,
  0x1c91a7f67fb5f2860ba7c9c5402165946,
  591220699671053]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_24 : XiongPacked.checks case_71_24 table_71_24 grid_71_24 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_24 (x : ℕ) : caseMatrix case_71_24 x = Grid.eval 71 grid_71_24 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_24 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_24_1 : caseMinor case_71_24 case_71_24.m1 = XiongDet.ofListMod 71 case_71_24.d1 := by
  apply Grid.minor _ _ matrix_71_24 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_24_2 : caseMinor case_71_24 case_71_24.m2 = XiongDet.ofListMod 71 case_71_24.d2 := by
  apply Grid.minor _ _ matrix_71_24 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_25.p.Prime := ⟨by decide⟩
def grid_71_25 : Grid := [
  [120917475115,1905983,0,4260131,0,67,0,556021801,47,8966,0,0,8462,0,0,0],
  [0,0,0,120917475115,1905983,4260131,67,0,0,556021801,47,8966,0,0,8462,0],
  [0,0,0,0,0,0,0,120917475115,1905983,4260131,0,67,556021801,47,8966,8462],
  [47472880588045,51389953,0,33822242,51,2108,0,99911089163,1038,2177337,0,0,1442304,0,13,63],
  [25563649883649,1160591901,0,371657481,7433,16896,0,138332483875,5171,727072,0,35,207122,0,62,66],
  [47404246447119,67582010,0,507061056,10510,16393,0,30350976808,7736,1773583,0,25,400679,0,63,44],
  [53966819044138,658316856,0,539896333,5695,10798,0,64745906468,8193,405048,0,29,2244930,0,51,35],
  [75059202623780,976363055,0,488047874,10767,3374,0,284293799944,16393,2424902,0,36,1054736,0,0,53],
  [0xe2c3434331c,890046511,0,772934453,10043,16962,0,17416730671,2356,1983804,0,3,4343363,0,49,47],
  [40893541974086,85270085,0,674181668,12057,15397,0,9229373973,602410,4408369,0,40,1161174284,49,7217,3330],
  [36327894235411,1107440183,0,758720008,4111,3867,0,262366046506,333322,3351808,0,22,1043599385,5,14100,5953],
  [3351067824913,975511348,0,689378597,4386,1047,0,537464334,868117,862767,0,10,85602876,58,309,827],
  [63991191185674,741885500,70,638924566,14,9777,0,138043919162,4011549,1651222,0,14,305149966,14,8243,6425],
  [33153624838661,102709000,10793,1144596287,6179,6912,0,125447580715,3477000,530482,36,52,742527261,36,5952,17684],
  [37530132623627,321464616,9782,776291854,565,14108,0,116722385431,213028,4264712,63,36,372259330,21,12098,17962],
  [0x6393b14302009,270972814860,12055,69560502795,9484,4539685,0,62677233903120,2373134,907152138,20,46,4340779,7,17160,13612],
  [8733593283138074,26408853562,12865,253924095768,294,2441798,0,50788511134778,3154477,1110259478,53,47,859841560,29,17922,9527],
  [0x82d352a410d06,56642902595,14627,176463876876,2761017,1064213,0,5652382878489,2833711,655769400,59,9224,269624833,52,17465,6468],
  [0x2a3a17423b2215,9263071490,8745,275952047877,1448258,3419441,67,43001568370205,1393680,421803066,66,7448,572201750,32,9740,11535]]

def table_71_25 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  437730198,
  71,
  1,
  0x825c0b3d70d598dfe919,
  0x53d1134d72b6632c7f9b,
  0x8ca64e930fca,
  0x2796ef40b48128d1fdee,
  1,
  0x7615bf01f5c9d3e4d781,
  71,
  437730198,
  0xd798bc8adf1373d9abb9cb77eb985272,
  0x15714f31713690388272f3a3a42987bbc,
  0x9b78b2e6bf7a2c770b1a51f1a6f05,
  0xa4ea9407b2397d866cdf9285df72e92a,
  437730198,
  1,
  0x4749aa6044d1e5d275eeb3bf7bff2,
  0x1244a2ed8ec89bcddf89286d8cab88d6f,
  0x825c0b3d70d598dfe919,
  0x12340ca367f2fb6646c31b7e6f9dfc28936f88a,
  0xd5d90a3ec46b9448d7c5c6335ec67,
  0x7d7e9f5b1cc799376ac6e86b3224b7e2fa3a9a,
  1,
  0x3b773c61d51afc9860d46b80c2d645b3786d4063,
  0x8ca64e930fca,
  0x1766582fbabcf0d3c8004e7b37a700a2165e093c939e46aa74,
  0x8ef6354a4f927005deb12d28e7b49a363946c9e1f882f5557,
  0x2796ef40b48128d1fdee,
  0x312f3ce8e31926f6bff7951860f39ced98af0c04e4460,
  437730198,
  0x53d1134d72b6632c7f9b,
  0x1591bb24952e7e15d40bdd88d60ec9f8008702f347c1439eec14,
  0x17a26b14cdd26f61d67ed2a7fa6a43d91d608a0372eda,
  0x7615bf01f5c9d3e4d781,
  0x1dc1597d34d5934f925e566c877c174c4d38c420c5f49264ae110,
  0x179e6f6a1ca44110bd5dd2aedc0cad8a769d2a7cdec4267d24082,
  71,
  0x128bbec1ac2e0bc2e87fb2bdd17b29d8de216a446965bf67bbe03,
  0x2796ef40b48128d1fdee,
  0x199c86e866fabf5e4443c17878c76ef5dc85d960246aed0f48386,
  0x29e84b9c1e12e06f4f7ac02fb42f02786769a2858afcd,
  0x27884cf6e98126c1ae143b7f2cddab83b94c2027763e63af8e23,
  0xd798bc8adf1373d9abb9cb77eb985272,
  0x8c59afb9dbaeeb6e2b4eb1807c0931410b875c92a20e0306060bc9fae31e,
  0x3324906c5ff0b96c34bd91a1c683b343eb510395da3fc6b388ec08,
  0x15714f31713690388272f3a3a42987bbc,
  0x7615bf01f5c9d3e4d781,
  0x2cb3d4e32024c6f4cced15b41f21d00aefe72e520b09c8d90d5f862d1b67,
  0x1551cc0c36b88c5b71fbc11c80c193a5b966f30499c237757c419a,
  0x161089cab904baad7232e594e69b8467b8684afabc7a4386a8730,
  0x825c0b3d70d598dfe919,
  0xa4ea9407b2397d866cdf9285df72e92a,
  0x2c9bcfe449ff5daff3c4e49176ddd1535fd6d9c4f157c45b2faa973df,
  0x289792508c723bf4c9ee86c9a9eaf2169f58b4af06c18e456f45b9bfbb734b5d6,
  437730198,
  0xbf011686c9c972718ea7ec1fccd8d7867feed45170e8692b61f4800cb989f65e,
  0x1207c608eb88a596f269ec2e32dbd9dfda802a840cb06e44ea65136faac957d06d0,
  0x53d1134d72b6632c7f9b,
  0x26f9aba705df39866cc5b4e16c768513a7e93f912da51a959078685834d5116983f6cf8a9b,
  0x1f3153559a62a001cf7a0143b6bd8cf6231737e6de0b3fb9f27d4,
  0x4749aa6044d1e5d275eeb3bf7bff2,
  0x2bdeb50e362f19af9b0e221e26be31bab28f146df1cf5c9056f3d9c6431775fcb3c692210c55ce,
  0x15714f31713690388272f3a3a42987bbc,
  0x1244a2ed8ec89bcddf89286d8cab88d6f,
  0x8ca64e930fca]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_25 : XiongPacked.checks case_71_25 table_71_25 grid_71_25 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_25 (x : ℕ) : caseMatrix case_71_25 x = Grid.eval 71 grid_71_25 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_25 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_25_1 : caseMinor case_71_25 case_71_25.m1 = XiongDet.ofListMod 71 case_71_25.d1 := by
  apply Grid.minor _ _ matrix_71_25 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_25_2 : caseMinor case_71_25 case_71_25.m2 = XiongDet.ofListMod 71 case_71_25.d2 := by
  apply Grid.minor _ _ matrix_71_25 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_26.p.Prime := ⟨by decide⟩
def grid_71_26 : Grid := [
  [184988877115,1915139,0,920888,0,24,0,757401124,10,17682,0,0,26,0,0,0],
  [0,0,0,184988877115,1915139,920888,24,0,0,757401124,10,17682,0,0,26,0],
  [0,0,0,0,0,0,0,184988877115,1915139,920888,0,24,757401124,10,17682,26],
  [0xf45432c270c,1044514343,0,1075184914,13,11330,0,151366284837,4367,1978688,0,0,1776410,0,36,29],
  [49616016510271,1024924979,0,271004981,6159,8496,0,133395655477,14369,723742,0,62,4129331,0,17,68],
  [58558695875075,538521156,0,625162040,15367,13123,0,245283295545,14358,985889,0,13,1442846,0,62,34],
  [66233499137813,1178944029,0,17181468,18,14372,0,288551345410,4384,1774130,0,0,4531269,0,5,62],
  [23378161900579,406864685,0,690555676,9532,10780,0,107712743442,15639,4470843,0,66,3605568,0,30,45],
  [76133178683971,1127430189,0,1177763114,11297,7188,0,237082123276,1830,6934,0,19,524808,0,64,69],
  [51750918697490,3219721,0,891554049,2875,4407,0,91186858760,4142372,795693,0,44,658639633,6,786,8704],
  [35305774138409,571876896,0,607991870,9988,6980,0,228191111205,2365997,862019,0,18,35799108,68,5636,15430],
  [0xe2019061a1f,33882400,0,119093814,3652,11528,0,202286510637,2238214,1905709,0,67,1090783006,6,1337,8487],
  [0xb2a1e411744,69153061,70,506734852,14109,13057,0,103669896220,202263,798004,0,36,202117895,18,15654,1327],
  [50792538900006,422588704,12037,1108295463,1034,9015,0,51810475062,4195359,11044,9,1,20518191,18,2836,7692],
  [67246706724882,2832935,11796,338050099,13848,9759,0,13258010930,1906485,1119280,36,45,322649662,47,17175,569],
  [6779606482093056,5470831391,4377,56088865592,1828,3614248,0,4578837936168,3605248,741221945,38,50,795163,58,7441,15942],
  [0x410c0027073805,228274684215,6957,215874344755,11299,277277,0,77017825873160,3611914,1007297565,52,25,992945433,65,14366,3868],
  [0x24063c170b3b2b,159354271777,1340,280267466810,3080771,3806786,0,6820561556247,726037,692134963,7,2314,706678543,64,1073,12329],
  [6536708314572333,223741151776,4637,13388692498,799290,398601,47,72701601317129,198150,1078331943,1,7989,221327630,36,9776,14336]]

def table_71_26 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  303517511,
  71,
  1,
  0x6c31be3fb2444b357b53,
  0x404815d9411545826ff2,
  0x5b19feb777b3,
  0xd874484036d0a9e74300,
  1,
  0xa9d57fb4ab5d15bbe751,
  71,
  303517511,
  0x206ff7672950aa3adb04a78c8f3bbde2,
  0x7c22f2ebb784b46610182d524640992c,
  0x74a41051523a0f631bdce7470fbe2,
  0xd729a035aea759a37deb59441dd114f3,
  303517511,
  1,
  0x191a23fba1b4649ce4ea14c909110e,
  0x11c69953d87492de849807933315cffd9,
  0x6c31be3fb2444b357b53,
  0xdf5eddd5a9722511d516f8f3b3b618b2711c3c,
  0x1370086531c23b1ff4fa259b419127,
  0x2e41498a0e4abe9a356d4cf8cfdab7dd59650cc,
  1,
  0x825feb1bd80c8713881258fa18fabaa10dcbb1b5,
  0x5b19feb777b3,
  0x148fc4301bbcec251a62a3eb8075941daa785b3dc535d7ef57,
  0xe9252c4dc9cdcf37b537531c556b61693c203be5867afe0e2,
  0xd874484036d0a9e74300,
  0x11ca4cc0de06d58420bea3e49d251feb6e9215cd4207c,
  303517511,
  0x404815d9411545826ff2,
  0x1312fef53fbe51292ccba49044a10d84a610dce776020e34e626c,
  0x1ed8d329be2806f781f2aaa0dbd0c2130c8f610190d8f,
  0xa9d57fb4ab5d15bbe751,
  0x1baf759e6886ca764a0ddc51b18c940b19184ad0a0e9ced7ebe9f,
  0xe32aab5239a6357c35f43dcf8032ca3734e9fae2add886863891,
  71,
  0x97b67b587602d559ec38fbf4ad2b39f2a61a5520e6e6cbd3e04e,
  0xd874484036d0a9e74300,
  0x1b176b3167aede6be646e608b3e8862136168e3e2e9c183a40e36,
  0x28c7c7dbaf5f03d6c5160a33b02a40d645c28ae02d3cf,
  0x15bb2c6e34df2fa39331f601bde02ea6216f19d72c4aba3864d83,
  0x206ff7672950aa3adb04a78c8f3bbde2,
  0x30d8dbe4d399927defefbee457946b2978a947b58cad75931cad94023d5c,
  0x265e8faabb65fc96ab2a546568c2bbc8ffec6dcace5ff344d40720,
  0x7c22f2ebb784b46610182d524640992c,
  0xa9d57fb4ab5d15bbe751,
  0x675faed3c378ff6475bb9f54bded821bd9ccf9a3d4b80a289012c572d7e9,
  0x81fce58a8f68a5dd16b45ff36c8d7994a866245a031569f08a23c4,
  0x14f093b353fb13414a0496bf1ef4299cb6eae7a1987b1e2594433,
  0x6c31be3fb2444b357b53,
  0xd729a035aea759a37deb59441dd114f3,
  0x63afa5e483f3a6438244359c0aff6c96598de8cde013cbad44b54dd43,
  0x57690c24cd5c884c6afba42ec7f2ccd71cb1b0acabb36f76fceeeac0916efdd,
  303517511,
  0x1e3695c15493bd1786d6ddc0879b6b7d3cf2721be2e52380c676f7cc182b064cb,
  0xfe3f4cc412295c81dd1ce0e6ebb7bea88df3d0bc8562a356e8e2b1b326f9041837,
  0x404815d9411545826ff2,
  0x609c21071b929057adf8126748b60e40f1c46723ad664c488c8babc22ad0a00cc8ddd25e1b,
  0xf52dac181e814fdd69b60598973c7bb585b3dbaccc1eb2c8070a,
  0x191a23fba1b4649ce4ea14c909110e,
  0x2b5f3d857117c8cd942efbc0ff1f1596fcf3cd294775abf220cf348accfe4e44f18d8c2d38ba856,
  0x7c22f2ebb784b46610182d524640992c,
  0x11c69953d87492de849807933315cffd9,
  0x5b19feb777b3]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_26 : XiongPacked.checks case_71_26 table_71_26 grid_71_26 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_26 (x : ℕ) : caseMatrix case_71_26 x = Grid.eval 71 grid_71_26 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_26 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_26_1 : caseMinor case_71_26 case_71_26.m1 = XiongDet.ofListMod 71 case_71_26.d1 := by
  apply Grid.minor _ _ matrix_71_26 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_26_2 : caseMinor case_71_26 case_71_26.m2 = XiongDet.ofListMod 71 case_71_26.d2 := by
  apply Grid.minor _ _ matrix_71_26 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_27.p.Prime := ⟨by decide⟩
def grid_71_27 : Grid := [
  [271744501029,658225,0,4395825,0,40,0,992808242,65,4617,0,0,12844,0,0,0],
  [0,0,0,271744501029,658225,4395825,40,0,0,992808242,65,4617,0,0,12844,0],
  [0,0,0,0,0,0,0,271744501029,658225,4395825,0,40,992808242,65,4617,12844],
  [32049483236875,388252477,0,557729322,24,13569,0,65182242589,15141,869638,0,0,3550022,0,63,5],
  [21105506724909,876747831,0,202907423,4422,2589,0,159299670580,16391,3867191,0,59,3092806,0,59,38],
  [70481202847497,154865472,0,1160655168,16683,5176,0,198155895308,8494,4333573,0,46,76077,0,18,54],
  [3582694202410,926298380,0,689183750,8705,4123,0,21477208088,15649,2895134,0,47,1321226,0,45,24],
  [28600459281220,17572406,0,873204806,8970,13327,0,56976945206,7940,2966071,0,63,2439690,0,54,55],
  [28776954404160,723135497,0,1024929350,5410,16192,0,267465656077,16937,2508063,0,52,2502696,0,44,25],
  [0xc2403363e3f,855968814,0,671888390,14878,5931,0,258875665943,3488031,866369,0,6,841556037,46,17185,9236],
  [69497303021321,522732566,0,690695736,12094,17989,0,228408365059,4536096,4135726,0,32,758464800,12,10025,1069],
  [36490482094382,557131586,0,775891234,4392,6683,0,193427411778,802601,2689792,0,17,236981561,69,12828,12083],
  [44269188291866,993801240,70,772547085,7192,325,0,26898144269,1715253,4474143,0,47,908660483,60,15649,4916],
  [50698301421067,1007698944,13827,323299626,5412,2067,0,48270223117,3686421,1835807,12,66,860039682,60,7744,3632],
  [0xc33130c2f2e,17040953,16167,688924733,12805,8221,0,81691218947,1984004,3425060,14,48,640036108,31,3643,4142],
  [0x441d1a36191e06,159685739310,15894,202200983831,5914,4262160,0,60757499709253,3938075,403053626,69,37,1078205954,62,1544,10810],
  [0x261413370b1e3f,223557714726,17689,86892101416,8465,345403,0,40901025803077,1641279,856832267,39,13,909967385,27,12034,16651],
  [0xf0b2e392e0a26,121285774861,1281,69024890883,3552261,4210466,0,9899954223377,4469287,235942436,9,3077,103752473,13,3082,4661],
  [0x37440e26164440,25855341847,9745,228054473772,2298650,735764,41,7912472123930,1652251,907624480,9,16186,438060555,3,3864,8502]]

def table_71_27 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  732293167,
  71,
  1,
  0x76c6e3db42b79f0fd8cc,
  0xc1ee7f09620dcc3c1acb,
  0xe7b5ccc05225,
  0xb8aba6290f30d6f2882f,
  1,
  0x9f2107b6a36817f8d6bb,
  71,
  732293167,
  0xa31e39650ece21ae399f703576944279,
  0x1d5d6d02d3622848ebfa38439228966bb,
  0x16456a6868fdb60a7c44c6d6f17a13,
  0x1af2767283cb3c22da6942017bb63807c,
  732293167,
  1,
  0x15752aeea767604f41804853ea55d1,
  0x1b0467e1709fd7216a3c1503c17b358f6,
  0x76c6e3db42b79f0fd8cc,
  0x2a1e37aec4b9311d92e28d829b774e8c53fcfa8,
  0x1238fcb4f652a83b8a3a48e2beb207,
  0x275a1f2c0aaa93dfa34715df7826a5d71ecb0ba,
  1,
  0x3f8d256f1706c26f3d8a8ec18c69befd48edc3a1,
  0xe7b5ccc05225,
  0xc92832a110e3efb80901d0161e7864510409a18202b5d73ca,
  0x174ecc228e4064b7e52d08af3e427d33f4bfc2693d7455f0f7,
  0xb8aba6290f30d6f2882f,
  0x435c6a6ab5892d800af228cf749fceb250a997ecfed49,
  732293167,
  0xc1ee7f09620dcc3c1acb,
  0x4c420cfbfb06c46e7373036476dff0154859f3b89dda44b7c7f0,
  0x3dce85ba672f5c336483f9c86cbc09e5f2978aa8abed8,
  0x9f2107b6a36817f8d6bb,
  0xe2bc7c10fa5b894292b1304f2ed3598367d7af4d7584c66f11ae,
  0x1a98c8d1adc9e63e42006dc70a63cff37a5d5eef8d6f7d0090c0e,
  71,
  0x12a142c173358c5778d927b88e24ae1b2ce3b06d8a739899371a,
  0xb8aba6290f30d6f2882f,
  0x17bafe59ed384bc5597436f607b5bc5e1f0f43902390c74365e6b,
  0x3df7bc9bb71111a1f17550905353b5ee8dd0cfc78f476,
  0x55b2331b0ad9bcaf00a13dbcdaebd46cb40a437a42f13c07a799,
  0xa31e39650ece21ae399f703576944279,
  0xbd42377b593dd10eba923b5be00bd466ada5c6cd47f36568ac8f3209c8e0,
  0x7537f9c7a32bce23573b6bf1d7bb7b81777f2f8f5bd2d461a60a10,
  0x1d5d6d02d3622848ebfa38439228966bb,
  0x9f2107b6a36817f8d6bb,
  0x78ae49469e8964fae7c195585a299488cbe2a9284b6f5c0dd076f9c1c2ba,
  0x6ece6d624b079bc3d5b2c06d3e1d1e0116fa8710b8117433be865a,
  0x1ed9896aa41b457547cb66a971d5b5ee6b99a4591d48447f82f0c,
  0x76c6e3db42b79f0fd8cc,
  0x1af2767283cb3c22da6942017bb63807c,
  0x2f3d47d1fde2443a341b4a4c6521c0ff692e0700b3f66470ad49fb57b,
  0x32ff7611a09db3e166efb4202f2a27c1949e1a0f5898e73a09393b8c10debeff6,
  732293167,
  0x17215c7f8a02067a8c8636bd0ea16050e0067834b6392f22483aa81d44209bbb0,
  0x9c71f6645c0e8a34cf3775597b1514eb1189d67a7c5a60871ab4835f7d891d07f8,
  0xc1ee7f09620dcc3c1acb,
  0x35f2101c5cec89d197069aeec184f94748d86f52637c04d16b7e2a4c0887a178d04b45de8e,
  0x19dc8dd239e1c6b3369b3de01c3879ddb58d7b62cb3c9844f8273,
  0x15752aeea767604f41804853ea55d1,
  0x12277ad39056d362c68b80b6d1444360c5ed495f383a9d7297562159cdd21595dca2e7c3db90c38,
  0x1d5d6d02d3622848ebfa38439228966bb,
  0x1b0467e1709fd7216a3c1503c17b358f6,
  0xe7b5ccc05225]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_27 : XiongPacked.checks case_71_27 table_71_27 grid_71_27 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_27 (x : ℕ) : caseMatrix case_71_27 x = Grid.eval 71 grid_71_27 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_27 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_27_1 : caseMinor case_71_27 case_71_27.m1 = XiongDet.ofListMod 71 case_71_27.d1 := by
  apply Grid.minor _ _ matrix_71_27 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_27_2 : caseMinor case_71_27 case_71_27.m2 = XiongDet.ofListMod 71 case_71_27.d2 := by
  apply Grid.minor _ _ matrix_71_27 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_28.p.Prime := ⟨by decide⟩
def grid_71_28 : Grid := [
  [171816863253,594969,0,1837605,0,18,0,252125725,22,12820,0,0,1335,0,0,0],
  [0,0,0,171816863253,594969,1837605,18,0,0,252125725,22,12820,0,0,1335,0],
  [0,0,0,0,0,0,0,171816863253,594969,1837605,0,18,252125725,22,12820,1335],
  [52888332277551,957551145,0,1044071722,29,17687,0,104072099858,16931,602425,0,0,2561326,0,27,5],
  [0xd1c32251f11,20457751,0,890313264,7436,5424,0,211514690626,9993,3022641,0,27,1194500,0,14,10],
  [25427065047862,423170370,0,287124258,11825,17725,0,78216570387,6184,2753064,0,11,2762281,0,51,48],
  [71619355746817,739454526,0,303898688,14139,6166,0,112207793943,16678,3940646,0,61,3949112,0,55,13],
  [49582146598679,436868354,0,822804530,2829,16694,0,288891225652,13602,333577,0,69,3346965,0,50,46],
  [18829909038852,170278409,0,941491978,1599,4373,0,275903950400,1077,2244897,0,57,4603940,0,19,1],
  [43134375366981,153689403,0,792206383,4100,11582,0,8859623494,3751978,331826,0,45,404433445,27,2320,9771],
  [69497908238146,874580255,0,941046036,10769,17153,0,129941836865,4009257,2888468,0,33,120732678,43,12077,4370],
  [66173132020262,202450701,0,826148360,771,9482,0,267347362566,3021368,1250357,0,10,890973741,54,2821,1839],
  [20942799188544,674773271,70,891105559,6681,311,0,39765020984,1188160,992005,0,50,503450159,62,7464,3085],
  [6692164545343,994445322,10808,774381343,13329,2823,0,293199872524,1977368,406273,44,23,471277075,5,11834,17461],
  [64961786487820,741802247,17966,168565546,10540,14630,0,138496056602,4325643,4134720,26,47,439494169,29,16144,13600],
  [0x2c0d3a150a2f30,133818491682,1566,8925679653,11796,1913647,0,31019078722599,2565439,773992220,57,65,875172142,11,16700,1332],
  [0x83000233c2428,107376427034,14641,223658910735,3850,2889731,0,20050015036207,1459261,1010117142,9,20,354097152,34,11829,13373],
  [9896773856999724,279863379232,15928,35185958205,2754075,3949633,0,67290091627583,69178,218957351,21,11265,3424063,4,16679,1307],
  [0x28423d39182720,21861377040,7466,159921148993,4078883,2369282,20,35249153180944,3354881,1141966653,12,5377,1128406552,34,2316,11840]]

def table_71_28 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  998938450,
  71,
  1,
  0x637fc6b591af65b69a3d,
  0xa907ebb4f8f33151f261,
  354749379851250,
  0xbebedae94babd523fdf7,
  1,
  0xd65566cde6a633bdd2a1,
  71,
  998938450,
  0x20c3cbcd9b45f38221d22365d499a423,
  0x16c0ce6e3347ca583ee13c721ce5c3d15,
  0x136faef6c408d7a8ef85bb034b9f53,
  0xe559ab48fb3ad016d5e2bd086aa47ab7,
  998938450,
  1,
  0x15dde5efdb3ce9f5a10e94ecb6e427,
  0x13ee27f6f262025e442259b1f68caf257,
  0x637fc6b591af65b69a3d,
  0x24b5cbe33eb5cf9c2e5af84481517820132373c,
  0x18b313495676044619715281602107,
  0x28abe4cd69df489266f2f6169adb7cc51c2e098,
  1,
  0x4e440a9066031b3a52c6fab378afc11f9404e514,
  354749379851250,
  0xa1e872b5b94c8759b5a7da85363a2efa035091f41a7c443b1,
  0xfd750b6f0e1579b39ab772bce16df91bc59ffbdea2c5e7c3d,
  0xbebedae94babd523fdf7,
  0x3431f2021072c7b3776303c3c9493d28e08ed000cffc7,
  998938450,
  0xa907ebb4f8f33151f261,
  0x1c37a6e68e72300b00b9a3aafb8bb7f092a0d695f1967b30e849f,
  0x20e027d63d992b7e23477a74a28a82684e62f278df5a5,
  0xd65566cde6a633bdd2a1,
  0xd605e4e9cd04993c697391f6f074385c5c29842d26d8edd049ed,
  0x18373f7fd8f43f021741f0ced8ed24c936ba91640c93cabb4ab2,
  71,
  0xda66d78d82be2a1aa1d050b4f9d5a9351ecfe357f719c0c5d47a,
  0xbebedae94babd523fdf7,
  0xcc5da58da0efca63223cce35db97aaff7bada40b71a526e8cc5b,
  0x2db915a42723f589bee09f7289b7db6b56e764ed2bce9,
  0x136a52655957aad023b167869e243c19c46e1079fe1f20f288318,
  0x20c3cbcd9b45f38221d22365d499a423,
  0x9310fc4ab10061378266a007efb152a416d6010545e4f2c8216132a6b3d3,
  0x664c44065b62a7ff3c43db0eabd26ba1c8cd6e490de892bb28fcbc,
  0x16c0ce6e3347ca583ee13c721ce5c3d15,
  0xd65566cde6a633bdd2a1,
  0x17f6a0f4ff092a9293c6fc298a72f9663132a8e4544398cb3b8c5bf7bcd9,
  0x70f5a667afdfe88d1415bf6dfb74aa271c1e2b8b3fbf465f174944,
  0x16bb2efbe44dfb858031d7ebfa1cb2e1791ece2c228d007fbf7c7,
  0x637fc6b591af65b69a3d,
  0xe559ab48fb3ad016d5e2bd086aa47ab7,
  0x3c543eecd73a9cfce75fc7971ac0dd29d5dd52506e6791169100b7aba,
  0x10e0a7814c16916945c72176fd7f179d7175b9fb4f2651bd607cba4ec1cdce310,
  998938450,
  0x2f7c009ab81520d8fcaea60fd7eb9f8eac2cb47505669fefa15ff72228c0cb48f,
  0x7a4682084651d72e24d860d6aa75ba4543224e3ad23ff2ee969d29bbc72b795ebb,
  0xa907ebb4f8f33151f261,
  0x30762e7a026ca39f2e2c71db5ff2b12450094820584c3fddf7095b25df12eb84bda5f11b85,
  0x116b1d4fef828bd774a6b037d47ae9e937feb5287cf0fb67024e8,
  0x15dde5efdb3ce9f5a10e94ecb6e427,
  0x1de27ea195ef8627e4be6efa43ca3a37567c07f443954567fa417100d2963fd88d7d1cd286974df,
  0x16c0ce6e3347ca583ee13c721ce5c3d15,
  0x13ee27f6f262025e442259b1f68caf257,
  354749379851250]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_28 : XiongPacked.checks case_71_28 table_71_28 grid_71_28 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_28 (x : ℕ) : caseMatrix case_71_28 x = Grid.eval 71 grid_71_28 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_28 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_28_1 : caseMinor case_71_28 case_71_28.m1 = XiongDet.ofListMod 71 case_71_28.d1 := by
  apply Grid.minor _ _ matrix_71_28 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_28_2 : caseMinor case_71_28 case_71_28.m2 = XiongDet.ofListMod 71 case_71_28.d2 := by
  apply Grid.minor _ _ matrix_71_28 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_29.p.Prime := ⟨by decide⟩
def grid_71_29 : Grid := [
  [22651748631,74538,0,3085340,0,21,0,857607480,19,7711,0,0,11032,0,0,0],
  [0,0,0,22651748631,74538,3085340,21,0,0,857607480,19,7711,0,0,11032,0],
  [0,0,0,0,0,0,0,22651748631,74538,3085340,0,21,857607480,19,7711,11032],
  [9905201421825,705118253,0,235814687,39,3389,0,52379591215,17714,3484735,0,0,8725,0,3,56],
  [19847935100732,822088758,0,976816179,568,16176,0,60553041153,9788,663350,0,60,4008236,0,0,22],
  [70417032882215,438053957,0,69735448,9752,5686,0,207082500920,12325,1313342,0,4,1580834,0,14,13],
  [58424996005904,35651845,0,721814810,9249,17182,0,134251623962,5186,3285315,0,15,993073,0,11,54],
  [20990580692504,1060899387,0,268447772,7733,4618,0,77864377897,300,803607,0,48,1325322,0,42,62],
  [58441841776918,1009599809,0,438775562,15878,16692,0,30534616579,7735,4130117,0,14,3546124,0,12,32],
  [63939364464147,137635360,0,318848057,3109,12048,0,22518970167,1262146,404255,0,9,772814897,7,518,14105],
  [37478876645137,138814214,0,1043468829,6419,1089,0,159468496182,4471319,2244918,0,7,1010971702,15,13325,2607],
  [42972091581187,655892274,0,826621213,15394,1059,0,116118389306,2176269,1643842,0,38,840963877,56,17168,8207],
  [9088823922502,507643666,70,823148864,17412,12032,0,133347088156,1841152,1191191,0,66,137638154,1,15163,6426],
  [5690899497216,641208586,17682,908607297,17419,27,0,129692009268,996151,4408861,11,54,54474554,0,7962,9252],
  [52910192265990,51592198,10306,755513914,2118,16928,0,301053712150,1784853,3479873,64,45,54404106,32,7946,9273],
  [0x360e091a170a10,99508554052,514,90349179445,6147,2033965,0,40871917458953,2430006,860164360,60,59,1007620901,30,2092,5909],
  [5079804137909044,236680586818,10787,30253462317,12867,2231342,0,39647298139699,2114372,285227531,53,3,252386357,50,5634,16914],
  [0xa05031b172025,301590849848,2834,82579626754,4536384,4078879,0,22257060229894,802875,168168731,46,2824,537997313,44,2865,11020],
  [0x463f432b102e14,60921035049,13122,116469283139,4074814,67630,42,4519078793788,987174,538582811,6,3627,70128696,16,6458,15427]]

def table_71_29 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1709748738,
  71,
  1,
  0xbc35bc039b9a128f658a,
  0x347a9eb5a1984fe68cb4,
  609409135759478,
  0xbca588f300ae86fe67a6,
  1,
  0xbe6efba2cb02d5405f82,
  71,
  1709748738,
  0x1ed0f600e3617592d8c53b93b396ba767,
  0x21b58e117170ab5f99de86be0797b485c,
  0x612c1821d9590007cb6cb4a185cf2,
  0x1ccab0bc798a858e4d3f69df1ddcadb5b,
  1709748738,
  1,
  0x15dd03a02c39cdbc4134028b3d4312,
  0x1c2939a3ae1f9415c121ef4b539388e18,
  0xbc35bc039b9a128f658a,
  0xb65c4786609ef5e03f2931094589bd5dc4e00f,
  0x15ddc65463d02e8431f39ed3bbec48,
  0x2837320bf963fe94146ee26fd7e1d6dfb237a36,
  1,
  0xc760455bcee54af74eac65756d0b355bf6e4d2e6,
  609409135759478,
  0xee8cc1892501c7fedac6200a3ddc6773c2d9a99e7ebcb5356,
  0x13f0567186bbca39e1a790a90de59f27e9a9c632102e639902,
  0xbca588f300ae86fe67a6,
  0x4d53a1c73f785b912459f4e027cd11e2375a2b5361126,
  1709748738,
  0x347a9eb5a1984fe68cb4,
  0x1e4c0e639844b901976d89d75052f934dee6b66b7e68ad41948f,
  0x420a7881b143a0e5cfd1bbc4de6a632e6fd20efecd245,
  0xbe6efba2cb02d5405f82,
  0x20f0a0a63209a680636367a1aaca1bcbd3859ef84254cae15c8c1,
  0x4f41eec5ce2c51923982bbef54cd6fb1547aee34df3f7bed6a01,
  71,
  0xf8740864b2668dc07b0ab98fe42f52f0863d88932b86658eb379,
  0xbca588f300ae86fe67a6,
  0x5ae99281319a7fc6567073656474a764e3ecca2c7c1c6d002954,
  0x40978acaa4bcf114d80662c8858ff5ad9c960d594a5b2,
  0x1ae1c6dfc1e0c05f97cbb202f56ba09a5fa29c1bce1f955ea6718,
  0x1ed0f600e3617592d8c53b93b396ba767,
  0xdb4ea9c9a1961dc16cb65aafbf41bd76033d7aa73a021c9d849e73ba5acd,
  0x1ff711a3828a8faae07b12843992ccf8b5c0224719432d62e3249b,
  0x21b58e117170ab5f99de86be0797b485c,
  0xbe6efba2cb02d5405f82,
  0x46cac23f07450651230dba79f36f8adf4831c50e83ca58bc43c524d88a10,
  0x70f0ff4598ae1fe0910a325fdcfb41738d18941e2d4d93ad0faa2c,
  0x20b2e10409deb5ae21bade33ef29ae6694bb87bd008e0ec3bc059,
  0xbc35bc039b9a128f658a,
  0x1ccab0bc798a858e4d3f69df1ddcadb5b,
  0x9abde4bcbb2255c10d80c9c82b421341511406b88170482a6a36860d6,
  0x15d71107124ac3050b4b9628824b45a05ff2396143dfa0c6f843830a5d80c9ce5,
  1709748738,
  0x32d52367fc4c61912d4e986d0fbe2e4f344862731ce7d6c89c9750ff36de13d44,
  0xb9c6a110d98e85095508f158d97b607c5ef6959dce9b7fa694c838924da7bdd4e6,
  0x347a9eb5a1984fe68cb4,
  0x5f6b20fe1b4b61b51de38870393dd3719ac575ac9e6d0e5fdffb47983369fc7b5e565eddec,
  0x20a8581cab4ff2246602834576396466e0616a21c6452e095c903,
  0x15dd03a02c39cdbc4134028b3d4312,
  0xb95cacaed35d413b6d0e745a9c4faa325c9d7309cd4b8d53604e5b8f7d2e38f132a6b7bd2b56b2,
  0x21b58e117170ab5f99de86be0797b485c,
  0x1c2939a3ae1f9415c121ef4b539388e18,
  609409135759478]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_29 : XiongPacked.checks case_71_29 table_71_29 grid_71_29 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_29 (x : ℕ) : caseMatrix case_71_29 x = Grid.eval 71 grid_71_29 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_29 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_29_1 : caseMinor case_71_29 case_71_29.m1 = XiongDet.ofListMod 71 case_71_29.d1 := by
  apply Grid.minor _ _ matrix_71_29 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_29_2 : caseMinor case_71_29 case_71_29.m2 = XiongDet.ofListMod 71 case_71_29.d2 := by
  apply Grid.minor _ _ matrix_71_29 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_31.p.Prime := ⟨by decide⟩
def grid_71_31 : Grid := [
  [159586598677,3417648,0,1785388,0,21,0,774902058,48,6163,0,0,14882,0,0,0],
  [0,0,0,159586598677,3417648,1785388,21,0,0,774902058,48,6163,0,0,14882,0],
  [0,0,0,0,0,0,0,159586598677,3417648,1785388,0,21,774902058,48,6163,14882],
  [23240758593333,288888359,0,1162227499,13,5671,0,240553639225,14636,3737095,0,0,3294247,0,7,31],
  [34111335173888,285747978,0,1059984163,11556,515,0,240839889448,6934,2229829,0,59,333830,0,42,1],
  [54104427595313,1161570847,0,201597745,5421,12069,0,133999826200,12838,275205,0,37,2364223,0,59,34],
  [63897387410980,540227332,0,1141116174,15424,15169,0,4381541133,35,3018770,0,55,2034755,0,36,11],
  [0xb0c3f444204,20652856,0,1076561167,16930,2840,0,86120153371,286,2431285,0,25,2635313,0,7,7],
  [71468541225285,842875906,0,68430648,16956,10245,0,25855343154,6154,339991,0,25,4603432,0,55,26],
  [49599259804431,908999745,0,339427377,5923,5901,0,69223386161,2953256,272684,0,59,807939609,63,15168,1549],
  [70429729435205,423100962,0,355869734,6663,10809,0,74106802235,401152,591405,0,66,823919426,4,10512,3854],
  [68342462161674,788808242,0,471086347,8964,3849,0,120900161320,1718333,3615024,0,63,388709682,67,3099,16676],
  [25550931496963,1091453739,70,655505477,9488,2355,0,22299678530,78866,3869201,0,11,337315072,16,16956,9772],
  [45381634950656,588906765,6687,923608065,1605,11307,0,223456872000,4205580,1841986,12,55,654444050,44,2102,17171],
  [73844397378878,204474371,5940,302202928,324,14902,0,9683679538,666670,4601865,27,23,288365334,2,12551,2844],
  [9078693283629885,86037760571,798,219113463307,14096,1980466,0,49568571722015,994321,705247261,56,28,169347840,16,2588,3353],
  [0xa142329082840,103397991998,13325,202101179455,5138,2373654,0,59528986957634,1127193,370480663,24,11,254688816,6,7457,49],
  [0x3116030d16392a,17568448312,3339,14011862076,1713205,4327225,0,9939125878594,3671581,53816615,6,3107,119803935,51,12350,50],
  [0x42073139312c45,276056244542,13380,22299091508,3866902,1379358,54,2229559429940,3280706,135277573,46,15415,1058414905,43,3072,12093]]

def table_71_31 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  806021444,
  71,
  1,
  0xe27894a210684da24033,
  0xac72cf74eff2992cfb52,
  282040741023934,
  0xe290382324e4b76de783,
  1,
  0x9a0cbf2bf8142bc93a3b,
  71,
  806021444,
  0x6f1e7b0f85d5da4b66a3e534c2fa3c5c,
  0x937b963b362dfd009222511e83ff904a,
  0x13d74dbb223d8623e541811bebe126,
  0x1da2231a6c6b7cfd82ae380ac325d8f2,
  806021444,
  1,
  0x1a50f07fdb010115dd36cc1eecbe8b,
  0x1555136c1e8d7e094863cbdfb6f1408e0,
  0xe27894a210684da24033,
  0x2573d411f7d809633bae83252c571c1a041a649,
  0x11d0aafe2c1478c6eeaa2b96542c81,
  0x3073510b98bbcff2d6e44ac04e92332ea8d9393,
  1,
  0x30f0affdc2282749db1b7037bd81aea7cf85f501,
  282040741023934,
  0x144ede22659df690aa146d137838801ceceabc8e85d4291368,
  0xd3d42451cd6977854c3e5f00344930dcb3c6e4dd5f713fa35,
  0xe290382324e4b76de783,
  0x152391b208965bbb5d31311b58e7a7639978f8c7c91e2,
  806021444,
  0xac72cf74eff2992cfb52,
  0x1e9e1dc77e444bdc19896da42182946016f0a99b2bf7b9b0a48cd,
  0x43c028a8e5028c8a31c4f532b9ef81dac4669efedbf8,
  0x9a0cbf2bf8142bc93a3b,
  0xd6af702651f9890c4239fd43cc241771fba5a7778a468328dd14,
  0x1cc7baa32b19fcc48c70e4c045c8066d6a1611666b350e5cb7098,
  71,
  0x1fa3a3652b77ac9e73b47e32ad3ae89f5b8fbe80f1da8c9bb3dfb,
  0xe290382324e4b76de783,
  0xda5a0cc3d891370e024f7cf66293bcaec575590aa9fe3539065f,
  0x30ed4f702ba0da495809760d0b2e38a3af7ced75707ae,
  0x183979a4e702f43fc0e3462c10cfc44c13aa25e1af1f2637230aa,
  0x6f1e7b0f85d5da4b66a3e534c2fa3c5c,
  0x3aa97071a2c41ee9db9edef3f748b5c1ba384584153f668daff7c35d840b,
  0x686da508a76e4eb94798d04d1b518adf2d16085ce405a7a2de2399,
  0x937b963b362dfd009222511e83ff904a,
  0x9a0cbf2bf8142bc93a3b,
  0x4dbf0fe3dc2ab765c591b3c1060fa29d5e7852e8b7e987c1b91fae7bf975,
  0x8860b57a04c48a3f732aa387129318e26edda7382b67b1db91950b,
  0xd5a891b1ba4f471abbab1079627b2f0e7c230292d15f6401005a,
  0xe27894a210684da24033,
  0x1da2231a6c6b7cfd82ae380ac325d8f2,
  0x24bc77041644a905b0dbed38f42aa5dd9164f04168a999603a46eedfd,
  0x3e615973ac550c1f3a0cccebd77b55163e3e269d05dad6a7bb6f24cc8a883b68a,
  806021444,
  0x39c21c87daf499126cbd16c0b8332dea0bcf30fd1de479678c1910cb1779a97cd,
  0xfe33e1377b861b09e656005bb3c8f75db1ce75d07892cfcc45cafd5d2a2d2e32ac,
  0xac72cf74eff2992cfb52,
  0x51382c341743fabb2eb074dcc05012adbed3692f7264e6a4eca6ebe90ee9c5862d7d807ed2,
  0x78539ebc6bfaceed7c0c448a161df92b5c50f936d432fbde9887,
  0x1a50f07fdb010115dd36cc1eecbe8b,
  0xcee6e86fd891f90be36efd2dadfa6f00f802afa5fa9465213b4bbcbc1944ec27522372a915dc9f,
  0x937b963b362dfd009222511e83ff904a,
  0x1555136c1e8d7e094863cbdfb6f1408e0,
  282040741023934]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_31 : XiongPacked.checks case_71_31 table_71_31 grid_71_31 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_31 (x : ℕ) : caseMatrix case_71_31 x = Grid.eval 71 grid_71_31 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_31 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_31_1 : caseMinor case_71_31 case_71_31.m1 = XiongDet.ofListMod 71 case_71_31.d1 := by
  apply Grid.minor _ _ matrix_71_31 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_31_2 : caseMinor case_71_31 case_71_31.m2 = XiongDet.ofListMod 71 case_71_31.d2 := by
  apply Grid.minor _ _ matrix_71_31 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_32.p.Prime := ⟨by decide⟩
def grid_71_32 : Grid := [
  [275215623957,397323,0,3616319,0,26,0,604445447,37,6928,0,0,1075,0,0,0],
  [0,0,0,275215623957,397323,3616319,26,0,0,604445447,37,6928,0,0,1075,0],
  [0,0,0,0,0,0,0,275215623957,397323,3616319,0,26,604445447,37,6928,1075],
  [74793382648389,540418311,0,589115936,57,2363,0,214782518317,16449,138761,0,0,3157254,0,16,18],
  [0x9401a2c2506,823657487,0,1057622074,8462,7747,0,43002381619,324,1835020,0,42,2565129,0,35,33],
  [4669201580597,54866245,0,805846083,6192,10818,0,77964522281,9276,3354631,0,37,3021836,0,25,43],
  [57269684614193,622935853,0,1158627851,9486,13326,0,39664425751,14110,4537380,0,60,3219484,0,17,23],
  [63969415204416,1041311506,0,285936390,11802,14120,0,73671652401,11549,3817259,0,65,3354935,0,34,34],
  [73921019059736,455484462,0,487278138,6724,4112,0,85902436923,565,1911872,0,46,1578043,0,39,32],
  [52892825633550,742590776,0,102382136,12040,11022,0,284290852664,2046747,14132,0,23,741885217,69,8495,3633],
  [47322135794478,1024002341,0,71707965,1599,16928,0,112276019216,2964242,1777471,0,45,958144007,68,6406,579],
  [7830449358908,369109271,0,54536253,14369,17671,0,107495362587,3811653,2897713,0,24,1075125797,42,12316,281],
  [67220952786989,1160586531,70,388563774,12815,12288,0,223338565937,2375469,3352603,0,18,53162288,15,5185,7687],
  [33119534592513,809828408,9764,287381567,15906,2869,0,189265420059,1647941,3285508,29,15,1008285217,9,11559,8247],
  [59378529616674,957489698,3843,1160452109,8484,3114,0,51694275616,1129989,2819589,32,30,992487451,30,15918,5668],
  [0x3f0d2b233d0c46,193324318773,12320,228659105543,16170,2571019,0,62732965581374,1587748,423628574,3,56,37230913,40,37,11560],
  [0x28014625192d42,254261209632,11809,82077300539,9541,1184275,0,77147327116068,3948081,287979284,65,11,67639049,63,11844,14631],
  [4537822515237673,223376053794,30,56072935434,2500677,3553548,0,30817467638324,919846,608453436,0,7461,605827092,32,9739,16925],
  [7950590713868058,287846711091,7214,60551872052,2962192,1258505,26,51849419506230,1187136,657207573,21,6448,3538985,17,10298,3907]]

def table_71_32 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1700440226,
  71,
  1,
  0x1d3a9fe932a649cfa878,
  0x51de0556d7e44f6d75aa,
  600395205721236,
  0x8e9ebe7977020d7dae5f,
  1,
  0xa5f3db7a77503735448c,
  71,
  1700440226,
  0x5f43f747bfe5e986d57fd9058d0325f9,
  0x6c541aba95cc23a5701c8c826472f354,
  0x9508a4fc0cec37b185f9af0a02a32,
  0x59fcb0e0294adfae15c53a8490d5e888,
  1700440226,
  1,
  0x1099558f1d7c72074096bd1c338b7f,
  0x4702402fc9bb3d665f4e99ed214ff45d,
  0x1d3a9fe932a649cfa878,
  0x11c7a9397a37e9856277d49a009123323db69d6,
  0x13083508cfe2628272d38f098164f4,
  0x1e383ed2180080df4dbfa86a01e737380c7c411,
  1,
  0xb44f71be52550a189e5ba66d5bda4c63d1ec06d6,
  600395205721236,
  0x18a5d88fd9ccadaabd7680504c16fe3f20af873473dd16e5d6,
  0x17733934e81bf7d7f28de3b6782642da7d2de8ad72bb8d2da4,
  0x8e9ebe7977020d7dae5f,
  0xf852df3408989268be26bea8baacefaa9bcccd932638,
  1700440226,
  0x51de0556d7e44f6d75aa,
  0xb71e433f0f6873a04b92167082d679b009db95e898e367970eca,
  0xce55a709f681ad84dab0ecf710e2d55b57e84ae88224,
  0xa5f3db7a77503735448c,
  0xf057536471877888c3aae8556b400decb17144965cd345dfe127,
  0xf36eec82dbb9531af778a922f5489df35edec32223759c071d76,
  71,
  0x1a6aa2cb5a40766f45c6b9abb26b8e088fe8b051a42579b47496f,
  0x8e9ebe7977020d7dae5f,
  0xd1e46b786599f632eff25829ed69a696b2a9608a17f39f9d5a11,
  0xa2cd12ceabfca6c546f6aa5c7833404e3601b55acd85,
  0x62c6222d42e6bacb13dfa80a584017d4630056adffc852f770a3,
  0x5f43f747bfe5e986d57fd9058d0325f9,
  0x2d2ccbe1ef1208d84e7c06194d2ed469ce73c0b61b0c402688e7474f1121,
  0x31066e784e430e53c4bbf6f7ea45e048313ae025f999fd7500124a,
  0x6c541aba95cc23a5701c8c826472f354,
  0xa5f3db7a77503735448c,
  0xc03b842e4e41bcbdae322934205847a06f2d5fedbbc83b8dfaf7f62bac79,
  0x553bd21c8f58b6a2ec1254b02e1d745130d7e9912e20236eb1be29,
  0x3ffc292c2f42491dade8fa5dbb3ffd3d9e9fd8223cdccf388575,
  0x1d3a9fe932a649cfa878,
  0x59fcb0e0294adfae15c53a8490d5e888,
  0x8b04caef563657887ed1116a487744ba4451b74fca90fd4bbf34e096e,
  0x4c84c831822655dd6a72dd54fd8d946b0e969a02bc3e32f6785f60028a62d560e,
  1700440226,
  0x24a342d97289816f894ea26a53cdf57878aef3df37e1e2411b284ebb17b58a74f,
  0x133fc01b0d9549b4771da283c03a680336a459983ae6cd1dffa16f64d917ca1aef8,
  0x51de0556d7e44f6d75aa,
  0x8d03e7ab7c031f6eddc63d8fa255232a83f0727f79846244b4a87ac5ddc77e634bee4310d1,
  0x17ad094113a097c4edbdc2c128cf21626b28d645da3f3aa92d5ce,
  0x1099558f1d7c72074096bd1c338b7f,
  0x1331e25c364286168dadaddfcb3fa96b10608c31f11b673e72b14c73f1aab67ced1d0a6766e565,
  0x6c541aba95cc23a5701c8c826472f354,
  0x4702402fc9bb3d665f4e99ed214ff45d,
  600395205721236]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_32 : XiongPacked.checks case_71_32 table_71_32 grid_71_32 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_32 (x : ℕ) : caseMatrix case_71_32 x = Grid.eval 71 grid_71_32 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_32 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_32_1 : caseMinor case_71_32 case_71_32.m1 = XiongDet.ofListMod 71 case_71_32.d1 := by
  apply Grid.minor _ _ matrix_71_32 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_32_2 : caseMinor case_71_32 case_71_32.m2 = XiongDet.ofListMod 71 case_71_32.d2 := by
  apply Grid.minor _ _ matrix_71_32 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_33.p.Prime := ⟨by decide⟩
def grid_71_33 : Grid := [
  [253625566242,4331294,0,3680265,0,37,0,622657804,47,16153,0,0,15405,0,0,0],
  [0,0,0,253625566242,4331294,3680265,37,0,0,622657804,47,16153,0,0,15405,0],
  [0,0,0,0,0,0,0,253625566242,4331294,3680265,0,37,622657804,47,16153,15405],
  [30946146462727,53359653,0,608182825,19,11056,0,270836903939,1034,1251072,0,0,3540271,0,28,69],
  [36314118695730,959911232,0,1027945217,15634,14660,0,262177754682,3872,590862,0,55,3803411,0,42,25],
  [39686173242376,1061039905,0,672147245,5693,4672,0,194416678202,1026,603158,0,21,208141,0,60,51],
  [223391057700,455149382,0,421331014,15136,11023,0,301136952626,16135,4000016,0,66,1443389,0,60,68],
  [31079375906574,87638825,0,1107572536,9253,15616,0,146533920806,3875,3556151,0,15,731454,0,37,55],
  [40772313561140,305530375,0,1092619570,14870,2084,0,99960760598,51,3545090,0,36,3744777,0,11,53],
  [27625617963052,992099101,0,17443074,3337,30,0,17297387020,146962,1781309,0,43,705698612,14,15366,1053],
  [7859993393921,1159731221,0,54473273,5429,3339,0,112191474233,200461,1774657,0,0,1058352385,53,4897,1560],
  [44169547229731,691682093,0,724901143,1797,17193,0,30706173734,2502210,3285829,0,37,286928435,20,1077,1340],
  [29743389350971,352394810,70,588988204,12821,2340,0,232415509001,2957616,4145441,0,21,370094093,32,305,4875],
  [71675202834693,1092684052,2588,1095041542,6703,3857,0,125513384252,401170,2954814,16,50,789070084,17,14614,4623],
  [73698233822273,755117358,17428,18626372,17947,6944,0,150546170137,78110,74033,52,19,1108344864,20,828,14627],
  [0x431b0b46021d1d,219080115497,9239,26878871821,2116,4065316,0,6774070970690,1583663,656162093,15,59,405942330,18,15672,10004],
  [0x32460d0b3e1c13,160072336965,13884,287813616431,15883,401220,0,73878253936156,2165521,756418603,58,39,944122136,47,6419,15929],
  [0x41373336234236,176362436668,17712,43841884198,656147,4130832,0,0x9450421341f,730687,338637844,11,4132,1125585943,25,7433,3120],
  [0x83a3631233230,151196806920,5380,271473121335,1182746,4071200,13,27539854869517,3414336,134822925,67,11066,906759994,67,798,17942]]

def table_71_33 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  678606940,
  71,
  1,
  0x4653edbbdb1ec84f008c,
  0x15d2ba45ce2c913f9b75,
  0xd727319df2d0,
  0x86ee955205643928c910,
  1,
  0x1b796db5ddef4c457dc1,
  71,
  678606940,
  0x135e6d1dce07199bd29513422088a55e2,
  0x1c5de262b4c3bdba44d37b6aacc90557,
  0x26e3c539a34b64f30cb0afa676f13,
  0x221bb136f6604152517708dfeabfde0af,
  678606940,
  1,
  0xf638af9f495bb4b04b5fca368fe94,
  0x32c82bd73bdfb4f7fbf837a1abec1f61,
  0x4653edbbdb1ec84f008c,
  0x4bd52a1fb5a5cb44b2dc27782dda637b56c420,
  0x2d6cd2d23d838a9ee0464905ee4f1,
  0x1c8cc753baa6e77f965537c4e8726511c1fe3d7,
  1,
  0xb22ad5ac2ac3d96aedf36c3498e9549826fa2ad1,
  0xd727319df2d0,
  0x138076d39526f97c9ae1f2c143c4f24e7dfc91a970a25ea260,
  0xf4f0c06f9b638d7d32ae15669ddf69933ff67d4dcec0d6d49,
  0x86ee955205643928c910,
  0x40ea83433364464e2018becd853e031ace10cd204785,
  678606940,
  0x15d2ba45ce2c913f9b75,
  0x1d76823eec3c2ab75221b43c0ea159452aafa91f865534d7e5c82,
  0x4e3e8ca3827ded68a84df093b433ce89fd4434e66811f,
  0x1b796db5ddef4c457dc1,
  0xb7fa487958d5c587ba94fe1cd2dcafafcde1fda02f943b98adb4,
  0xf92e6c8da25b19ae829c6cb4d0e3ac4919353c5958c607b42520,
  71,
  0x10c16764fa5d2345f0fa855b4c806ae7e21ba5bfa60cb9d513232,
  0x86ee955205643928c910,
  0x6cfc37680f5f0028789569b64780833551af2ec24899d0a876b9,
  0x746eff4a5553d3d6008012f811cc6601e458f36d77db,
  0x10214b909ab2dce666ded4190b4ef72658346d0d67a9c0b612ad0,
  0x135e6d1dce07199bd29513422088a55e2,
  0xb1341eba9b0dc20917eeb9b4238676da4add49488a9db8f80cb37da092c,
  0xccafb54a5de4770ca6559ae4e89489a77dbd77ab0c9301cffd7e6,
  0x1c5de262b4c3bdba44d37b6aacc90557,
  0x1b796db5ddef4c457dc1,
  0x1c65950507daac7cc47f6d4d1fb278cb2011ad6bb4a51e347f4a3b7fc57f,
  0x4edd4fbd9a781db588f1a376204838e7afdd4d3f3136be4e46c9bb,
  0x1f37a5f72ae182347e81fb25cc7e2fe5674e7c6104b625dff47c5,
  0x4653edbbdb1ec84f008c,
  0x221bb136f6604152517708dfeabfde0af,
  0x8afecc8b0a23b2bccfe9b6fb1c9f17750aae7234e8c862d72346d5547,
  0x48a817d808e38883b5424860978b270095a435b50c6fca602c01eaa4c28bbf369,
  678606940,
  0x16904d9bd53dd2d83aef69b77284cefaf34f56765425d9134d788e96eb6e21d6e,
  0xef99ee4c39857bd18ae5f2fca16569a603fe4689f43c2ecd2a984c5eedae9f7cba,
  0x15d2ba45ce2c913f9b75,
  0x2abd81a9175afa0d4fde271023de74ca2fd75dbd3817b855baa30da2beeac205581fab0f92,
  0x1362885d6e6b99c729a06d2e377b81b9709af4ed9b20fd4f4515e,
  0xf638af9f495bb4b04b5fca368fe94,
  0x2e8ba5411bf158e05c1452f96b3b3ae81c2640833b1ed298744b9f446118cbff163dc5ea13f9ef5,
  0x1c5de262b4c3bdba44d37b6aacc90557,
  0x32c82bd73bdfb4f7fbf837a1abec1f61,
  0xd727319df2d0]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_33 : XiongPacked.checks case_71_33 table_71_33 grid_71_33 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_33 (x : ℕ) : caseMatrix case_71_33 x = Grid.eval 71 grid_71_33 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_33 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_33_1 : caseMinor case_71_33 case_71_33.m1 = XiongDet.ofListMod 71 case_71_33.d1 := by
  apply Grid.minor _ _ matrix_71_33 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_33_2 : caseMinor case_71_33 case_71_33.m2 = XiongDet.ofListMod 71 case_71_33.d2 := by
  apply Grid.minor _ _ matrix_71_33 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_34.p.Prime := ⟨by decide⟩
def grid_71_34 : Grid := [
  [284561245202,3023908,0,1704738,0,56,0,574227741,9,11058,0,0,798,0,0,0],
  [0,0,0,284561245202,3023908,1704738,56,0,0,574227741,9,11058,0,0,798,0],
  [0,0,0,0,0,0,0,284561245202,3023908,1704738,0,56,574227741,9,11058,798],
  [61856660457255,87430960,0,507838760,56,35,0,215369912606,15661,2241568,0,0,1780528,0,3,30],
  [72847310852627,1092633860,0,253903684,16924,12829,0,47968293926,6456,2431274,0,37,2496256,0,57,40],
  [54052970644259,722940687,0,591537720,9245,3885,0,17264360741,2601,3682311,0,46,3097601,0,5,14],
  [73603557684,554180662,0,473111620,17,10251,0,198176741169,14628,3543329,0,0,2762752,0,0,56],
  [41915710903343,877016385,0,758594821,36,17452,0,99859959832,13101,1776193,0,0,3280170,0,3,44],
  [52798506404397,539179520,0,1108221728,10548,11776,0,155191942144,6663,1129253,0,9,2302989,0,43,3],
  [26427506301474,69998373,0,608519193,7735,16386,0,275063977216,3215399,2893594,0,63,1076835109,42,8990,16932],
  [18697137240636,37161488,0,755303491,14909,9022,0,245704245261,2429486,2767886,0,20,253175810,65,17162,7936],
  [43095907110702,738529334,0,1157704746,13368,1797,0,56976149317,327701,4535327,0,67,843134728,57,8759,14371],
  [163629242923,771766827,70,842210876,17697,7700,0,99909450306,1195059,3608643,0,65,640815627,50,5907,4364],
  [70665335936558,68170007,1312,1124469826,15405,4109,0,48255023631,4129060,4141061,34,66,990977562,61,15403,8256],
  [25366094023703,137966888,12836,1177293329,4646,12088,0,168464161806,4208157,404494,56,53,706482993,18,838,7708],
  [0x30322e42284023,116034054674,10273,121102401829,17415,146501,0,62775850517830,2038304,1174673204,59,47,69680437,9,311,10051],
  [0x343a0004210c13,202502899231,3340,232434636330,5686,929589,0,48387188464451,2369856,1075987004,60,29,1145445150,7,5120,12342],
  [0x4211a2f20022a,85952889911,12337,47882642500,344354,2765065,0,63888141913874,2624535,739185197,14,8730,238945596,58,10529,11542],
  [0x290545452a1513,231961928735,4382,17180932105,3541283,925474,45,47339717136677,74753,689903939,46,17672,606935833,62,14131,10808]]

def table_71_34 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  555487866,
  71,
  1,
  0xc44ac91770be5805cf9a,
  0x1c948e6228c5047d0ec4,
  0xadcfb38a61d4,
  0x7be05bf9d88183992aaa,
  1,
  0xa727c5b03486527012c6,
  71,
  555487866,
  0x2013482fbbfce5cb27b2e170e68b69427,
  0x1b6f9bbfe8e811e9644ca36841a866eef,
  0x33d6f5d4a5f84a5b95e8860585a5e,
  0xc115749fc075f3236770ddc4413da14e,
  555487866,
  1,
  0xe2c5f9f49827772ffc1d9dc11b87c,
  0x10ca9ccbffe511dea9d29b42fc626c375,
  0xc44ac91770be5805cf9a,
  0x63503cc5d3e64191e1dabf0db01048f51ce8ca,
  0x136ee6efc02827a546b9691cc2be72,
  0x1a2615070c4a20fbacfff8308ccef27d3c61a0a,
  1,
  0x5e96610a3fb47fd8890554aa3862fcaab535685e,
  0xadcfb38a61d4,
  0x1213868f94e78dc45b91a2846962dae605fb34adc730254651,
  0x8ae670a9c20871e8b9faa35cb2ae68d18277d1cba3cf8bfcf,
  0x7be05bf9d88183992aaa,
  0x3eef021aa15e9b9e38a5229700d752420d477ada37b2b,
  555487866,
  0x1c948e6228c5047d0ec4,
  0x562432b3751504fbff30da15703fa6ec3ec22db4608183e867a1,
  0x1bace8ab9b4fcf4f4f75d38fb7d0e69bd3bee9088b2ca,
  0xa727c5b03486527012c6,
  0x134adc489accae85a53b1d93244832590e538950fcc8f3b635b14,
  0xa96a4de9659b3314958c7ae143a07df97fe9dd921f626a228d66,
  71,
  0xb7cbca2d4612580ac049686ab2567ac61d091d7fbac1136e5bfa,
  0x7be05bf9d88183992aaa,
  0xca299815135d2986564986935ca4566dc3fe4841db883f81e5a6,
  0x2682b0d72ce5633c6e79c5e6afbee39ace6e4ee163e01,
  0x67390fffd5984d9111fb296dd54b7f16d51b2bcb240c53761204,
  0x2013482fbbfce5cb27b2e170e68b69427,
  0xb394d9b0993bd00e2bdc312aef2c91f46e715806b4c1ddd1ae4ba1dead77,
  0x110d8619354ef4087e5492c9c06843e1993c5e4d30e819b6751b08,
  0x1b6f9bbfe8e811e9644ca36841a866eef,
  0xa727c5b03486527012c6,
  0xaaaf65095383deab95d93c906f63b6317484e658d5c35eccccb6053b7e32,
  0x48778ca4e40b1e651aa13bcb250f44a13d101cdfd705803414f9d4,
  0xc55fac79e41c390f9634cf0b3e0258d882593b96d67249ad9d76,
  0xc44ac91770be5805cf9a,
  0xc115749fc075f3236770ddc4413da14e,
  0x496fbd39fbc2a2249bfb7a23793b21cdd3368fc11771c9a4b9b5eb112,
  0x38f952590eec1954c2c65d9396cd04b09d4acc1c985c7c1eb467934686ae9e49f,
  555487866,
  0x1befd546730645320c04a0beadf15df31bb2ce8190256f9159b60a754ed618bec,
  0xe0e42cd7357236f3378793853987e6d7ec040f5633da0d4f2b1922fa3692faaa1f,
  0x1c948e6228c5047d0ec4,
  0x3a5a8d75a7f2f89a28721355129daab8074443f07fdfa5327f203d2ab7ab7df0e39e32684,
  0x6dfb2ce89e27bfb47791905e771da4e38c76e27c38826af8e24f,
  0xe2c5f9f49827772ffc1d9dc11b87c,
  0x25de3b3434e5649b4fbedf701a685da3862b4bd374ff3074b26da3d047ad9893e750f8385f37d98,
  0x1b6f9bbfe8e811e9644ca36841a866eef,
  0x10ca9ccbffe511dea9d29b42fc626c375,
  0xadcfb38a61d4]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_34 : XiongPacked.checks case_71_34 table_71_34 grid_71_34 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_34 (x : ℕ) : caseMatrix case_71_34 x = Grid.eval 71 grid_71_34 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_34 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_34_1 : caseMinor case_71_34 case_71_34.m1 = XiongDet.ofListMod 71 case_71_34.d1 := by
  apply Grid.minor _ _ matrix_71_34 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_34_2 : caseMinor case_71_34 case_71_34.m2 = XiongDet.ofListMod 71 case_71_34.d2 := by
  apply Grid.minor _ _ matrix_71_34 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_71_35.p.Prime := ⟨by decide⟩
def grid_71_35 : Grid := [
  [202720029469,211000,0,4199462,0,52,0,673072662,53,3118,0,0,12084,0,0,0],
  [0,0,0,202720029469,211000,4199462,52,0,0,673072662,53,3118,0,0,12084,0],
  [0,0,0,0,0,0,0,202720029469,211000,4199462,0,52,673072662,53,3118,12084],
  [66078375549500,254035011,0,1090658355,14,17942,0,249229029934,8982,3939629,0,0,1514809,0,13,50],
  [54014064537157,805843224,0,53033473,4139,11077,0,4366467332,17714,209210,0,64,2362902,0,8,39],
  [53013252482049,873350180,0,791021112,12611,14354,0,30719943195,15930,2168329,0,54,1977912,0,17,68],
  [42967895507238,943980863,0,823405351,2571,7696,0,56441972796,4370,1714970,0,40,1770549,0,4,9],
  [56119001624091,355811597,0,186597653,11846,14661,0,288668792067,17216,725292,0,42,4531229,0,7,69],
  [28686391390004,637681961,0,151733046,1826,5390,0,245468304909,10246,3682869,0,28,3084595,0,11,58],
  [39587087125318,1126633767,0,69740070,11838,15889,0,90953418515,4066600,1638401,0,40,371659566,28,8975,17695],
  [5506215906575,523635992,0,943468604,2353,11069,0,185539374902,665644,199996,0,27,253902896,41,10247,4663],
  [59558563289872,4196115,0,120005175,8468,6660,0,262113270564,200996,2038837,0,0,671230470,39,3100,12314],
  [5747539655219,874264595,70,204879407,11075,14086,0,78368610577,1973038,12331,0,57,756624660,0,12563,13845],
  [17790058630974,71511837,14099,823992320,13880,13597,0,43187190082,3149072,2228779,7,45,621232913,11,1040,4124],
  [40743218790687,268775721,12096,758322715,5149,1340,0,262328760085,3015183,4470587,46,18,875629382,63,11268,8772],
  [0xc0e1f40134132,288584910384,15170,284258339891,6948,470081,0,71713676074037,213052,924982553,23,61,138216214,39,12805,270],
  [0x44290b3e1f2d37,4615911732,294,81873480459,5157,1058315,0,40923121658662,4009749,68363791,4,52,556539169,54,17672,6182],
  [9865042266886404,52548615441,11836,112142715203,3604517,1515574,0,19830168171806,81970,406466816,42,1860,70392612,45,17,16133],
  [0x423d063b081e0c,61173274673,10786,245050848033,1180964,3349806,33,23347912848929,4005181,203167540,61,321,775693584,10,12840,7972]]

def table_71_35 := decodeTable 71 [
  0,
  1,
  71,
  1,
  1,
  1206526798,
  71,
  1,
  0x61abfce39d41a48ca0a1,
  0x66053fa552caa4b9e438,
  427531991868318,
  0x1e8934114c527bb4bc27,
  1,
  0xaf7a1cd3d7799655e8c6,
  71,
  1206526798,
  0x1185ad5675b39cf2d54ea46032bd2518f,
  0x5bd2dbbdbc0152645f9e00a3da42bfea,
  0xbbe18de28789ce894da62a9b6ef08,
  0x203f6129b9ed554b3708045cd5adc4f63,
  1206526798,
  1,
  0x33e41e42ef72566693d4ca843a4a3,
  0x11c0f2b927db10a5dd995e622633316b7,
  0x61abfce39d41a48ca0a1,
  0x1628294765c6b278b6fea445bff967d5a78ebb5,
  0x143ec2655816790473ce2ad9efa0b0,
  0x5e0915dff80fa568ab4c1afcab795c7840c41a,
  1,
  0xd75eeb4e4efa6cfd3d42743d88ab1af12462db1,
  427531991868318,
  0x18bf88c31a0a93af173e91ccb4489c7156c6443dd4eaa22a3a,
  0x136985e5a348663dc2df454a82def4cb19ad47091a3f2a53d8,
  0x1e8934114c527bb4bc27,
  0xd275171343820dba9bce2bb35a9e5759effe53e8c0c6,
  1206526798,
  0x66053fa552caa4b9e438,
  0x8ea998e91d8f33108caccc5891238aac28fb67db0f4bbe39948e,
  0x49fa57947d5729b99bec6c13d7c607f8831d19a625cfd,
  0xaf7a1cd3d7799655e8c6,
  0x12454d29d9fd2574d8bbc26d9f065f97d53c88f0a266a5677ff93,
  0xc6c7690625040cb00e49eb9062b82dd7cdd67c59e09b3202ef48,
  71,
  0x91df3272a9ef54df693409a87daed38e4e4bde7a001eec6d26c2,
  0x1e8934114c527bb4bc27,
  0x6ef147b62ea3f37f5f10a8c18b058c502e29a13c9091e7b73dfb,
  0x28b758224a1bb8c180e4db265aa6b175e983bf90683d3,
  0x6c05f714953cd45916086a518b51150d42c0e9401ec83f6ab26,
  0x1185ad5675b39cf2d54ea46032bd2518f,
  0x25aca93d691b0f0997c8b05b37cf9fb0996b2b82f294cb61716550c781c6,
  0x3dcdd7350c11e5edecb98e122275a297840a84303c0b3947110e01,
  0x5bd2dbbdbc0152645f9e00a3da42bfea,
  0xaf7a1cd3d7799655e8c6,
  0x9a2fb4ddc8bbc07fe0a0ff0ac9009afc599e5af7f0723086418982cf5dac,
  0xef05d61f45ad7f18a5202b19a0838864c5fd3550352a133759162,
  0xa3326bd154cc8c3f2c6d67c9ea5475eaa9d09079ef6eb00201a0,
  0x61abfce39d41a48ca0a1,
  0x203f6129b9ed554b3708045cd5adc4f63,
  0xa7d7cc5b6b38fc76946119004601367c2d9cf9041448a39ed8797279,
  0x2893755f4f321a8d4fab47da6657d75b02003083970ae3df0e6a43c3df69a6d22,
  1206526798,
  0x59708333868bfb0d8bfe79faaf671dea6dfeb166be7b8a71baacbb5abc3cb310,
  0x1340079dff60b2f749f11c5be8e3f0e11527398a870ca4fbb42d6bc2f9cb555d1e2,
  0x66053fa552caa4b9e438,
  0x2052b111d7feda4854ca5b35d038bf71730e663f749593afe89bd8971fab492eede8289f5f,
  0x36ac58d8bf1734cbb00b61c8b4f835b56c6847449d292bb088d9,
  0x33e41e42ef72566693d4ca843a4a3,
  0x2e9a0bba76d011b3a6166cc445f5b17edc22a73257cabcc10b39ccb2dcedf802d92f1c7eb26f7e8,
  0x5bd2dbbdbc0152645f9e00a3da42bfea,
  0x11c0f2b927db10a5dd995e622633316b7,
  427531991868318]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_71_35 : XiongPacked.checks case_71_35 table_71_35 grid_71_35 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_71_35 (x : ℕ) : caseMatrix case_71_35 x = Grid.eval 71 grid_71_35 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_71_35 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_35_1 : caseMinor case_71_35 case_71_35.m1 = XiongDet.ofListMod 71 case_71_35.d1 := by
  apply Grid.minor _ _ matrix_71_35 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_71_35_2 : caseMinor case_71_35 case_71_35.m2 = XiongDet.ofListMod 71 case_71_35.d2 := by
  apply Grid.minor _ _ matrix_71_35 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_211_30.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
def grid_211_30 : Grid := [
  [217936777256,5439615,0,3817016,0,72,0,302410640,65,43185,0,0,52316,0,0,0],
  [0,0,0,217936777256,5439615,3817016,72,0,0,302410640,65,43185,0,0,52316,0],
  [0,0,0,0,0,0,0,217936777256,5439615,3817016,0,72,302410640,65,43185,52316],
  [0xb56d1843a87d,2450221365,0,2407541914,18,44547,0,224878818478,51073,13409643,0,0,8679005,0,34,64],
  [0x69571bc4857b,2753474080,0,274217106,53676,21002,0,524044934606,16476,1920171,0,29,1411591,0,78,71],
  [528654112430,2305193807,0,1651796663,26925,47523,0,74595474450,8092,9556544,0,60,7081393,0,197,156],
  [0x8b4c1bbc8ab8,1376458862,0,609632052,34638,3698,0,263013384776,22795,11826081,0,47,11217269,0,144,205],
  [0xbc38b24aa5b5,253841408,0,1769555608,17237,3677,0,855498576934,31787,11320362,0,189,4011419,0,32,41],
  [98098037746726,2468788486,0,222801153,13662,24663,0,39839741465,10428,8265500,0,181,7355050,0,0,88],
  [36783766007927,1154562059,0,582644895,40131,22465,0,225313630103,1320057,11734891,0,48,3280096106,204,33991,37462],
  [62801812213542,1066378683,0,3257187947,19919,3203,0,97705236816,8244280,11649437,0,66,1873871616,53,49336,44622],
  [0xd2c5c09e92b6,2083500428,0,1143804854,41216,53299,0,806693253563,12807461,6246595,0,119,929348911,166,5483,13432],
  [0xbc486da42849,2987752873,210,3376059832,44170,20075,0,513357858346,8407603,6198611,0,169,3247781387,11,11184,1605],
  [54404458592936,711331361,713,272443993,16643,16189,0,354742905094,12166249,5607257,182,192,2735985285,15,47565,4270],
  [0x6eba3e43b886,1040779621,32008,3339614829,44235,10499,0,113039677389,8167976,10961461,192,114,1253232581,201,32831,29896],
  [0x8205c5a67a9a1a,428612078735,37282,251091791401,14284,9598157,0,0xae734f210fa9,10918449,2474456214,113,80,2292040822,39,49563,9475],
  [511395610856263,501367210524,9392,713474581930,27818,6890045,0,84126536782936,11634727,111789577,111,141,713438640,135,46952,16387],
  [0x92502965c1928b,242264512693,3963,337828514353,156331,1608008,0,0x7c5f137379a8,3714122,2638782073,99,46618,305180480,159,35273,20405],
  [0x513b77872d28a2,314343867086,1989,389402660150,11822377,5355373,128,28758190116468,8338829,2840638277,143,34085,1076740762,61,47889,5720]]

def table_211_30 := decodeTable 211 [
  0,
  1,
  211,
  1,
  1,
  337364312207,
  211,
  1,
  0x9d0d7076a8c69c3f3bc7d5f2c,
  0x3a553adbcd5e89f4ce47f314e,
  0x2bedc261cc9455b3,
  0x9798db3b8c4a1617038542ae6,
  1,
  0xea4f9edd86c5a249d070e74a0,
  211,
  337364312207,
  0x325ebc12928e41d59645d79b54a3cef9b869e55c6,
  0x2eae493cde2d67051258a27bc3cd27259f590d62,
  0x123e283fcc70d82b3f390a2c401b18db5c362,
  0xf40df2cbb549e44e61e488c99909cbaaac66fb4a,
  337364312207,
  1,
  0x2f55429e58f3b079bdc99eb3187b166a11284,
  0x34dabd5b2067b1237a6f9284368e31ecf4fe9b527,
  0x9d0d7076a8c69c3f3bc7d5f2c,
  0x5bbc9d994d1bb7b38266460bd275be46d1366c6792a6061a,
  0x48f90184d76563b7b655b7db14f46b4249408,
  0xebef4c7d1afd6acfa773ba29d4bf488b0a31851e31900c1e,
  1,
  0x184e9fde6e8885a8c892926c9c882ad283138105611a0b114ea,
  0x2bedc261cc9455b3,
  0x7ee40d7b4d5ebdc6578b9c455a806c4c7ab3555e237d0d24f11a0fbe0c6172,
  0x1524d386209b20c689b1b39c2aad771919f5eca765b412650f4fdf36c21b11,
  0x9798db3b8c4a1617038542ae6,
  0x9efe273e9205af3c2e4b84da90a3530e9555fd7b9e50a08300bb37e,
  337364312207,
  0x3a553adbcd5e89f4ce47f314e,
  0x392d01d509e4a610367ab539231d08eb8f12176b14add7c5ee971927ee32691bd4,
  0x33fa8c34afeca9461531a357d1c18adec546a103ccedcf03f978348c,
  0xea4f9edd86c5a249d070e74a0,
  0x464030dce8a1b933ee210c4e173a770c89b6e06550fd973075918db2a3b8f295bb,
  0x5b5e206d7662d3b4c650d080d51c14703d687c8e80a91aa5ed50784357bf4d9d58,
  211,
  0x3483f2364f974ea4d6a5309c39055b1082500d0c88b87bdee2a361350dfe2f65e3,
  0x9798db3b8c4a1617038542ae6,
  0x4a9c223e26ed34405cff72887139ad4b36e631b1a62b877f279ac26ab214e34dee,
  0xb41c5117be8a02afb30d0bceae2ebfe5f50776ca3914dce36318b375,
  0x30e498db91a1d7fb84a094c0bd27449ba4f0acc29819405a2190be4591e85f3100,
  0x325ebc12928e41d59645d79b54a3cef9b869e55c6,
  0x175dc5d6dec444e7e36f9d4f58a40ede1f39fabe7e75a637c7792655f2e811453ee43420e3c,
  0xd3d776159fd9c42463941a32d6b8523be411604c5c2866efc1a6dfe423c16392122,
  0x2eae493cde2d67051258a27bc3cd27259f590d62,
  0xea4f9edd86c5a249d070e74a0,
  0xcc7d7f4c4717c6678fc0416c0419801f0dc72ff9eb2ac16bb617eb23b2c352a3135cab38837,
  0x21fec114491418fee2c9baaebddbac51c340faedd45a2c51272e3a14aa63fc3d26c0,
  0x1fe256bb8c12c3b18e66abcd848e3d38dd764caab8ced6d4d35a84c232fac4981d,
  0x9d0d7076a8c69c3f3bc7d5f2c,
  0xf40df2cbb549e44e61e488c99909cbaaac66fb4a,
  0x2e3032b0725ea0402458f5a9f40561ce46c906d7c915ef76019487fdcfc7b0b8f09f8cfc,
  0x1a620d906960615db45df25d085b9a1e37989b41c5ad23d9934b58f434a9ac36bf491bb54ee399e4c,
  337364312207,
  0xfb647178fde2c54cf5caf88bad03300be13b7dbd6e8e558bc103a0d5d8a10a5e8a996925899fff2f2,
  0xf171861a54b2f543c680a00039a2a59b73cb10a12474ea33426f16abcaa366ea0f4a87c8fc331886888,
  0x3a553adbcd5e89f4ce47f314e,
  0x299ff5908a09bec33f69050a759d72808893cf29a4feef886d32fe22b6f6aa10a8cf79bc55731c248c3632963ad81,
  0x1661891fb16b3d702f656c5b5c7f40e1aa0dc97b7bbb2134da44edf5219d918e63,
  0x2f55429e58f3b079bdc99eb3187b166a11284,
  0x1668c8a88b2abf99247b59a99e868d013fa3a57787fe1842aa1ca4a81b75b840e6ce9e994d646d420639f6e25d677db3faa,
  0x2eae493cde2d67051258a27bc3cd27259f590d62,
  0x34dabd5b2067b1237a6f9284368e31ecf4fe9b527,
  0x2bedc261cc9455b3]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_211_30 : XiongPacked.checks case_211_30 table_211_30 grid_211_30 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_211_30 (x : ℕ) : caseMatrix case_211_30 x = Grid.eval 211 grid_211_30 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_211_30 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_30_1 : caseMinor case_211_30 case_211_30.m1 = XiongDet.ofListMod 211 case_211_30.d1 := by
  apply Grid.minor _ _ matrix_211_30 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_30_2 : caseMinor case_211_30 case_211_30.m2 = XiongDet.ofListMod 211 case_211_30.d2 := by
  apply Grid.minor _ _ matrix_211_30 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_211_65.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
def grid_211_65 : Grid := [
  [235310528690,3887265,0,4093470,0,173,0,2938729791,93,43790,0,0,4397,0,0,0],
  [0,0,0,235310528690,3887265,4093470,173,0,0,2938729791,93,43790,0,0,4397,0],
  [0,0,0,0,0,0,0,235310528690,3887265,4093470,0,173,2938729791,93,43790,4397],
  [83116813397321,2494584376,0,2070742939,209,42007,0,583151060160,25983,9841502,0,0,9507531,0,72,192],
  [0xa8ce8d219c3d,79654746,0,2562208577,49968,41818,0,482889901429,7978,4932502,0,18,6890825,0,145,151],
  [0xc764b66e65c9,1493739341,0,1980514756,14403,37955,0,737130140170,8341,4635987,0,148,5656686,0,62,50],
  [95396681616295,3294783541,0,3207901981,10857,33395,0,11937082054,42550,423078,0,111,11895235,0,54,144],
  [0xb330a94a1ea9,2039043373,0,2803415748,38912,21650,0,54048242496,53526,12494659,0,40,10034601,0,76,19],
  [32583089658468,111221120,0,354774820,19493,7312,0,722003575096,13109,4211911,0,20,5021027,0,185,81],
  [51256891608507,1681444240,0,547382586,6440,42077,0,208047315385,2713737,475075,0,38,1572737844,104,8490,15236],
  [80914604887657,2274993965,0,2772749240,38866,17947,0,421019742222,12885457,5468877,0,104,39287376,122,24771,53924],
  [0xcd31cb3f73d2,1926131117,0,2425490069,17084,3622,0,351182281387,8229560,5053978,0,96,2084061288,143,11278,38229],
  [0xaab9c34595af,873549834,210,2084066133,43606,18313,0,597525032627,1873433,6951730,0,82,2539363474,164,19062,7741],
  [27068940190662,2160932390,4164,2714939550,36,49157,0,741639033903,12954204,5031367,193,18,2462544681,198,11536,35492],
  [6216203018602,968508178,6661,2891167770,15903,46374,0,31109042577,729679,11441840,129,106,3027249166,147,51318,31091],
  [0x93a9642e7d656a,449244958090,17771,163734265941,35203,9332274,0,0xa9953b8c8cb4,3302457,1583106889,107,183,378297771,154,12406,29003],
  [0x9f8d0dd23165a1,819350577604,47229,475367371807,50973,5871381,0,50060001809316,1853026,840677544,4,10,3241547112,131,1369,14619],
  [0xc052664892c0b9,473180839070,7513,113533042095,1085394,5736380,0,0x7e685c0ed281,6768145,2789829760,152,49412,1311952018,84,913,22894],
  [0xd2686e7814975e,435345593293,43146,87586405469,3542151,7678284,22,93952446515867,4107680,1779895151,57,52053,3166116942,204,46097,16969]]

def table_211_65 := decodeTable 211 [
  0,
  1,
  211,
  1,
  1,
  384268219650,
  211,
  1,
  0x138d290f529dc9c356361fa6d3,
  0xf13ac16d5afdeb2ee3d0ab733,
  0x31df719a50cc005c,
  0x12019e4d02ce3f40ea9c49e172,
  1,
  0x263991f4c8399cdb39452881e,
  211,
  384268219650,
  0x3d496abe6c9fb3d106a71d5308861165ed4a1f2f5,
  0x37e4ab0cb0c3c1f0470e14b7862bef89055b28d95,
  0x4b6fbdadd00207039fd259bf2d1b541843483,
  0x37f454c84a9b714dbb18c7125836cf868f633b92f,
  384268219650,
  1,
  0x5a3a31ea0ee8d7d7ec0ab50ab97cdad423486,
  0xc99e036a1248afccfe873dec7675710cc8cd0f60,
  0x138d290f529dc9c356361fa6d3,
  0x17b5e1eb12b86cbec20d4895c421bcd92bf32b5fa3006203e,
  0xbd5700bb63d89e25bfd6503e0af320d75ec4,
  0x1c29b527ea727aac5a20d6c3dea1fc63dd3a0c270d05e91a0,
  1,
  0x588c607472516e058ef195cb4a414cfe64cc1189ceb7650ec2,
  0x31df719a50cc005c,
  0x7130577c65a77e916be83beb0c66316ad26e997150c0d76c49a4740d8972c1,
  0x1bd0d8d045886c1296d36eca42bfc0072d952ef4321c8079fed62ed75a53df,
  0x12019e4d02ce3f40ea9c49e172,
  0xbe76d3ad2fba1f3807226135a9b13cbdb7c3928991c355e61c158819,
  384268219650,
  0xf13ac16d5afdeb2ee3d0ab733,
  0x26cfde347c19570a0c7cac37060a6b9ee29dc36f7049b3aea5411ae32bfdcd43cd,
  0xbeacd4c1b8dac6ecb2a3d35b4254f26c1a57baf2de08acb7cc073ac7,
  0x263991f4c8399cdb39452881e,
  0xa19a43a5ba7685b37c85e4431fca4e615784c11ab8cb67579704b84aa9c32205c,
  0x4e8acd9c657a2844975fffbe6f499b4d823ad7c1bbff06db209953e5bb7234dfb,
  211,
  0x34e3bfd1cdb358675e4c0b2fcb3012e05d0cab36cf040ddfa278bbdd519a0e5cda,
  0x12019e4d02ce3f40ea9c49e172,
  0x5722feadb02e46eecaa50c350a35b4e63ef92a20fdbbb69a4c5ed99d4ae8d0cc13,
  0x2af08c0bdb5be2b331b8881156be15972b66761b0dbd69c764e0fda4,
  0x1d4448c8c8ca842adde20f9ff0765dc24dfc0d8f6971d8ae2a100e1cc75c543e03,
  0x3d496abe6c9fb3d106a71d5308861165ed4a1f2f5,
  0x1b7d8e967a927817affca620c93c3757eb5ee4223cc113b980a555b4ec088763063603b11b14,
  0x36bfe88a061bab7ea2316ebce5f3f13d94428c6db7c9558414cb0d6aad8be4ba1868,
  0x37e4ab0cb0c3c1f0470e14b7862bef89055b28d95,
  0x263991f4c8399cdb39452881e,
  0x32d891c2fd36c62337b6821e2af64aed9ae36a497522a1da343a114929f28f5ba83a5fff773,
  0x412066ef772eacf83834c60d359119918faa51efebc1d1eed0c4f3a5a4c18792924a,
  0x23b27149804f1b40b7dbfa484b8a7d93721eec7c150ee011b9588e5666125f8db8,
  0x138d290f529dc9c356361fa6d3,
  0x37f454c84a9b714dbb18c7125836cf868f633b92f,
  0xa74142bdc41f8f11c343106d2f89295d35aed1363965ffde669affe98b42775968bdfba,
  0x10562eb2cea4ef460fa5356a542c356884dbf40d9c48724b80469923d7154f70ec2f99a774b6e1d093,
  384268219650,
  0x5f2942869f09394ee92b8608b2e6996b8ed840240dbd82fb84bcf2982dec7285be743902ffd6cc15f,
  0xd7d567082bb360fecc459f2e26206e87f48462b82e480c1639213c159c601485ce145f1aef8e2413385,
  0xf13ac16d5afdeb2ee3d0ab733,
  0x41aad1a25cbd6fcf0600240528a07458e5fbb5f5fcbdc6821537cf3cbd593cc47ab03705f6bbc105a91e345f89292,
  0x576b70e970a8f2f10b32a93add23a01d819510d5f1462b0dbf8d3d5822ef06bfdb,
  0x5a3a31ea0ee8d7d7ec0ab50ab97cdad423486,
  0x147659a55abd97314681ca840c16085dce215d1e7c9f188e3313537f940033e5000342c453b5f1dc072cecfae89338684ef,
  0x37e4ab0cb0c3c1f0470e14b7862bef89055b28d95,
  0xc99e036a1248afccfe873dec7675710cc8cd0f60,
  0x31df719a50cc005c]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_211_65 : XiongPacked.checks case_211_65 table_211_65 grid_211_65 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_211_65 (x : ℕ) : caseMatrix case_211_65 x = Grid.eval 211 grid_211_65 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_211_65 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_65_1 : caseMinor case_211_65 case_211_65.m1 = XiongDet.ofListMod 211 case_211_65.d1 := by
  apply Grid.minor _ _ matrix_211_65 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_65_2 : caseMinor case_211_65 case_211_65.m2 = XiongDet.ofListMod 211 case_211_65.d2 := by
  apply Grid.minor _ _ matrix_211_65 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge
section
local instance : Fact case_211_100.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
def grid_211_100 : Grid := [
  [100489561628,11154379,0,4154895,0,178,0,1790278467,15,22827,0,0,52898,0,0,0],
  [0,0,0,100489561628,11154379,4154895,178,0,0,1790278467,15,22827,0,0,52898,0],
  [0,0,0,0,0,0,0,100489561628,11154379,4154895,0,178,1790278467,15,22827,52898],
  [0x6e170ca31333,2837810434,0,2451801743,26,856,0,378880177721,6511,3279754,0,0,8851273,0,165,135],
  [0x9d2615be533e,2259556813,0,326454540,2356,37484,0,391134359444,4496,7428264,0,140,5576140,0,149,152],
  [46585895300214,2607960385,0,691079971,38490,7488,0,203769125465,13694,6212100,0,153,8350831,0,202,206],
  [89106491445667,429589040,0,593663697,16420,13616,0,123449095798,3927,1149185,0,175,8308024,0,138,78],
  [78626760060196,2706005286,0,1868915475,29554,51656,0,668205793180,30613,7882532,0,54,4542302,0,178,48],
  [0xca0c11150d63,1808481957,0,2326311060,33439,1189,0,117749937675,51271,12039427,0,6,10852404,0,194,78],
  [0x844694d17c10,1167084303,0,1749754447,2195,47031,0,634787995424,13723985,1159516,0,82,2946145483,47,34237,19747],
  [0xa7adb93e69a9,220300739,0,2861905951,37937,10851,0,183447828026,11403270,13090211,0,63,2993511287,5,8824,13668],
  [95908351775353,478619714,0,996113153,32461,17211,0,542115640990,4419455,11715009,0,17,2538144414,38,20935,14971],
  [0xc0cf7cb94660,542989920,210,2002780203,16775,45235,0,792263695011,11774266,9388386,0,188,969256126,122,4731,45313],
  [30512228818089,2036143246,51753,3218101161,45641,48798,0,32606292296,433964,11976358,71,39,1175494421,76,3025,18716],
  [0x68022f6e0022,678336455,12649,1399957685,37067,26430,0,213281248968,1718819,11958040,12,94,3461423114,123,42265,10356],
  [0x771491c3c3c0a0,525739696271,28455,881369697222,30635,6826857,0,94860271290809,1773724,1947956604,109,45,626635582,36,33232,42640],
  [0xc6c0c66b704335,135498385934,37735,528875283407,21644,12429332,0,0x881ab34380b9,1923722,2595181674,36,136,2630783555,197,23885,10873],
  [0xc48ab64e97a3a9,224891324533,46913,14030218614,13264078,13535124,0,0x5c0f566e597c,2712003,2990613622,174,18245,896163418,174,40386,4142],
  [0x532732972b4ec9,88352769120,40853,365248254309,4870280,12880142,132,0x958d0b117d29,12169139,35830158,22,36659,118768533,124,52757,24875]]

def table_211_100 := decodeTable 211 [
  0,
  1,
  211,
  1,
  1,
  118758145648,
  211,
  1,
  0x2fb5cfe844166840a740cfc0f,
  0x93beb97c2ce2fc8ed36e26cea,
  0xf3f345fd80d932a,
  0x131b8787ce0a7053684ffb328b,
  1,
  0x3bcd31bf154c86552442ff64c,
  211,
  118758145648,
  0x28b105963647e391c772733b39b90bfa7f8477434,
  0x3a0129254091e3325e0d3fffde922bdd0177ddbb7,
  0x2ddaee9bfc2f58da5ac7c02fc002e2d685ff4,
  0x2853b33d096256e905c9aabbc59eecbb75774c213,
  118758145648,
  1,
  0x5fa6b9da673632337c8946a0e58ea6c833fc7,
  0x1e3ada3c3f6f349ecbafda120e89e2e3a73c140c,
  0x2fb5cfe844166840a740cfc0f,
  0xe8599b5289d146e46376cef0e9f85bfe4752c575755b913e,
  0x12bc5627ad6800d0281146f05e89cccf78b08,
  0x1de50d8cbd56d2a233c653c77c0ada7a18ebef018f8024f0b,
  1,
  0x18592b474952e220cbb16d4d1db24b0b551117bcd9efcdcc57e,
  0xf3f345fd80d932a,
  0x351deb89548a45433bae7eb3ed548d9dc99f37322ff512f081b78144c2570e,
  0x1be1e5e9d82a605af63655a78393f1780ef1b97ede14200b670e6cea95ffde,
  0x131b8787ce0a7053684ffb328b,
  0xc5a89c968c91f90cebafd2eecfca5d38e4c137fd5c93aac6cd011f8b,
  118758145648,
  0x93beb97c2ce2fc8ed36e26cea,
  0x448fcf1a9f4fb1780d140e56f3b9d78b051529fa576d3e93dc47e01623bed72ca3,
  0x896b790c44daa3ef3c4824ee05b5ebf1f052cd7d91441f036831706f,
  0x3bcd31bf154c86552442ff64c,
  0x23bad42a000d774776eeb2cbb3fa0468115ca4bda8e1fa873ed3470a65a07ccf8d,
  0x32f52af2facefb10001f2806fd3b637323188c08a249eb2c5d186150c6a4572a79,
  211,
  0xdab75776a7f950b3cb81108ee348125134141769bd42d19c3805d9d1ea6464685,
  0x131b8787ce0a7053684ffb328b,
  0xbe958216386b35ea1946ff5fa7967ed4e05fc71c75ff25077a2d84d53e7b64d3,
  0x66fe9fcb24682fe569c8797a5608b16d59e8d68c7681752fb5030c8,
  0x3ad81f0c9fc886b911eb98370d2c51b9427a72b78c67348bec0ee479ec8177bb68,
  0x28b105963647e391c772733b39b90bfa7f8477434,
  0x1cb887f2c0f92bf8295ce95c56887851bc8bbd2e2ebd1d7dcf82131f363e3a28ed50a242d73d,
  0x2147c7d66cf09dc55c8b614ba1e05858b61353f2dee0ae86dab5945e4acee3534e88,
  0x3a0129254091e3325e0d3fffde922bdd0177ddbb7,
  0x3bcd31bf154c86552442ff64c,
  0x13f0dac0630b0a8d32e11552283f8457096ae30a68578c853b7d4c18c043b2921334f836e2ed,
  0x4510287abc83af9dfc4a54b5c3cd277ea2c640730d8f5fa92ffb225be1c00868effb,
  0x16fbe38d5f6c504b02f0d99166f0ae5681d0521e6109d1acd99d3d486421741a26,
  0x2fb5cfe844166840a740cfc0f,
  0x2853b33d096256e905c9aabbc59eecbb75774c213,
  0x2e6e3ac1e1c8d807ca3de42aec4b5de28d309ff11873f32353a5a5338d70cfb4a2097264,
  0x8c642422d89f4f68594244268c742cf4073694b54bb571794a884ec62a2a9503098ed89d37113a973,
  118758145648,
  0x463ea36cc5724c82c50f2dc60ce0a1affed37d2cd069d620cfd577e1482086bfb9a6ec38a1e001ba6,
  0x6535e15817b62a411574004f6ef1cb2ec4cd13cb799a61feb7cd2ff8c3bc7b5d8edbd2562a35cc45e4e,
  0x93beb97c2ce2fc8ed36e26cea,
  0x268f4e9acc4e8ddde665f599276b904591a6763e83ec55a05dd8385b72b1aad7e659b826aadbdb2e2b56a870e66b3,
  0x39609b2ac3fd30d09d562185acf47e196955aabf859a6598e5d86fe74246a47e11,
  0x5fa6b9da673632337c8946a0e58ea6c833fc7,
  0x20d49123cb99063ad9f7b12357310f1632cfb69b26f94fea7ca05fe20cd847f380036598afba0a2ed4efccfd63557d6b5aa,
  0x3a0129254091e3325e0d3fffde922bdd0177ddbb7,
  0x1e3ada3c3f6f349ecbafda120e89e2e3a73c140c,
  0xf3f345fd80d932a]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem steps_211_100 : XiongPacked.checks case_211_100 table_211_100 grid_211_100 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem matrix_211_100 (x : ℕ) : caseMatrix case_211_100 x = Grid.eval 211 grid_211_100 x :=
  XiongPacked.packedMatrix _ (by decide) _ _ steps_211_100 (by decide +kernel) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_100_1 : caseMinor case_211_100 case_211_100.m1 = XiongDet.ofListMod 211 case_211_100.d1 := by
  apply Grid.minor _ _ matrix_211_100 _ _ (by decide) (by decide) (by decide)
  decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem minor_211_100_2 : caseMinor case_211_100 case_211_100.m2 = XiongDet.ofListMod 211 case_211_100.d2 := by
  apply Grid.minor _ _ matrix_211_100 _ _ (by decide) (by decide) (by decide)
  decide +kernel
end
end XiongBridge

namespace XiongBridge

def ref_1_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_1_0 : ref_1_0.valid 1 (-24) grid_71_1 := by
  exact ⟨refEq_1_0,by decide +kernel,by decide +kernel⟩

def refs_1 : List Reference := [ref_1_0]

theorem allValid_1 (r : Reference) (h : r ∈ refs_1) : r.valid 1 (-24) grid_71_1 := by
  simp only [refs_1,List.mem_cons,List.mem_nil_iff,or_false] at h
  subst r
  exact valid_1_0

end XiongBridge

namespace XiongBridge

def ref_2_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_0 : ref_2_0.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_0,by decide +kernel,by decide +kernel⟩

def ref_2_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_1 : ref_2_1.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_1,by decide +kernel,by decide +kernel⟩

def ref_2_2 : Reference := ⟨refSeq2, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_2 : ref_2_2.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_2,by decide +kernel,by decide +kernel⟩

def ref_2_3 : Reference := ⟨refSeq3, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_3 : ref_2_3.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_3,by decide +kernel,by decide +kernel⟩

def ref_2_4 : Reference := ⟨refSeq4, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_4 : ref_2_4.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_4,by decide +kernel,by decide +kernel⟩

def ref_2_5 : Reference := ⟨refSeq5, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_2_5 : ref_2_5.valid 2 (240) grid_71_2 := by
  exact ⟨refEq_2_5,by decide +kernel,by decide +kernel⟩

def refs_2 : List Reference := [ref_2_0,ref_2_1,ref_2_2,ref_2_3,ref_2_4,ref_2_5]

theorem allValid_2 (r : Reference) (h : r ∈ refs_2) : r.valid 2 (240) grid_71_2 := by
  simp only [refs_2,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid_2_0
  · exact valid_2_1
  · exact valid_2_2
  · exact valid_2_3
  · exact valid_2_4
  · exact valid_2_5

end XiongBridge

namespace XiongBridge

def ref_3_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_3_0 : ref_3_0.valid 3 (-504) grid_71_3 := by
  exact ⟨refEq_3_0,by decide +kernel,by decide +kernel⟩

def ref_3_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_3_1 : ref_3_1.valid 3 (-504) grid_71_3 := by
  exact ⟨refEq_3_1,by decide +kernel,by decide +kernel⟩

def ref_3_2 : Reference := ⟨refSeq6, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_3_2 : ref_3_2.valid 3 (-504) grid_71_3 := by
  exact ⟨refEq_3_2,by decide +kernel,by decide +kernel⟩

def refs_3 : List Reference := [ref_3_0,ref_3_1,ref_3_2]

theorem allValid_3 (r : Reference) (h : r ∈ refs_3) : r.valid 3 (-504) grid_71_3 := by
  simp only [refs_3,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact valid_3_0
  · exact valid_3_1
  · exact valid_3_2

end XiongBridge

namespace XiongBridge

def ref_4_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_4_0 : ref_4_0.valid 4 (480) grid_71_4 := by
  exact ⟨refEq_4_0,by decide +kernel,by decide +kernel⟩

def ref_4_1 : Reference := ⟨refSeq2, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_4_1 : ref_4_1.valid 4 (480) grid_71_4 := by
  exact ⟨refEq_4_1,by decide +kernel,by decide +kernel⟩

def refs_4 : List Reference := [ref_4_0,ref_4_1]

theorem allValid_4 (r : Reference) (h : r ∈ refs_4) : r.valid 4 (480) grid_71_4 := by
  simp only [refs_4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl
  · exact valid_4_0
  · exact valid_4_1

end XiongBridge

namespace XiongBridge

def ref_5_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_5_0 : ref_5_0.valid 5 (-264) grid_71_5 := by
  exact ⟨refEq_5_0,by decide +kernel,by decide +kernel⟩

def ref_5_1 : Reference := ⟨refSeq1, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_5_1 : ref_5_1.valid 5 (-264) grid_71_5 := by
  exact ⟨refEq_5_1,by decide +kernel,by decide +kernel⟩

def refs_5 : List Reference := [ref_5_0,ref_5_1]

theorem allValid_5 (r : Reference) (h : r ∈ refs_5) : r.valid 5 (-264) grid_71_5 := by
  simp only [refs_5,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl
  · exact valid_5_0
  · exact valid_5_1

end XiongBridge

namespace XiongBridge

def ref_7_0 : Reference := ⟨refSeq0, ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem valid_7_0 : ref_7_0.valid 7 (-24) grid_71_7 := by
  exact ⟨refEq_7_0,by decide +kernel,by decide +kernel⟩

def refs_7 : List Reference := [ref_7_0]

theorem allValid_7 (r : Reference) (h : r ∈ refs_7) : r.valid 7 (-24) grid_71_7 := by
  simp only [refs_7,List.mem_cons,List.mem_nil_iff,or_false] at h
  subst r
  exact valid_7_0

end XiongBridge

namespace XiongBridge
open XiongTransfer XiongElim XiongDegree XiongDet Matrix Polynomial

theorem empty_weight (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1)
    (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2) (hemp : c.roots = [])
    (k : ℕ) (hk : 0 < k) (he : 2*k ≡ 2*c.k0 [MOD c.p-1])
    (b : ℕ → ℂ) (h0 : b 0 = 0) (hb : Multiplicative b) (hprod : Multiplicative (product k b)) : False := by
  obtain ⟨lam,i₁,i₂,i₃,_,_,_,_,_,_,hm⟩ := local_minors c hc k hk he b h0 hb hprod
  obtain ⟨root1,deg1,red1⟩ := hm c.m1
  obtain ⟨root2,_,red2⟩ := hm c.m2
  rw [(caseFacts hc).2.2.2.2.2.2.1] at deg1
  apply empty_case_contradiction c.p (b 2) _ _ 23 root1 root2 deg1 _ (ofListMod c.p c.u) (ofListMod c.p c.v)
  · rw [red1,hD1,red2,hD2,c.bezout (allCases_arith hc),hemp]; rfl
  · rw [red1,hD1,ofListMod_coeff]
    exact (allCases_arith hc).2.2.2.2.1

end XiongBridge

namespace XiongBridge
open XiongBernoulli XiongDet
def CaseImplies (c : CaseData) : Prop :=
  ∀ k : ℕ, 2≤k → 2*k ≡ 2*c.k0 [MOD c.p-1] → ∀ b : ℕ → ℂ, b 0 = 0 →
    Multiplicative b → Multiplicative (product k b) → k ∈ ({2,3,4,5,7} : Finset ℕ)

theorem empty_implies (c : CaseData) [Fact c.p.Prime] (hc : c ∈ allCases)
    (hD1 : caseMinor c c.m1 = ofListMod c.p c.d1) (hD2 : caseMinor c c.m2 = ofListMod c.p c.d2)
    (h : c.roots = []) : CaseImplies c := by
  intro k hk he b h0 hb hp
  exact (empty_weight c hc hD1 hD2 h k (by omega) he b h0 hb hp).elim

section
local instance : Fact case_71_1.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_1 : CaseImplies case_71_1 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_1 grid_71_1 refs_1 (-24) (by decide) (by decide)
    minor_71_1_1 minor_71_1_2 matrix_71_1 (by decide) (by decide) allValid_1 (by change @Eq (ZMod 71) (fastLam case_71_1) ((-24 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 1 at h
  omega
end

section
local instance : Fact case_71_2.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_2 : CaseImplies case_71_2 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_2 grid_71_2 refs_2 (240) (by decide) (by decide)
    minor_71_2_1 minor_71_2_2 matrix_71_2 (by decide) (by decide) allValid_2 (by change @Eq (ZMod 71) (fastLam case_71_2) ((240 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 2 at h
  subst k; decide
end

section
local instance : Fact case_71_3.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_3 : CaseImplies case_71_3 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_3 grid_71_3 refs_3 (-504) (by decide) (by decide)
    minor_71_3_1 minor_71_3_2 matrix_71_3 (by decide) (by decide) allValid_3 (by change @Eq (ZMod 71) (fastLam case_71_3) ((-504 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 3 at h
  subst k; decide
end

section
local instance : Fact case_71_4.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_4 : CaseImplies case_71_4 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_4 grid_71_4 refs_4 (480) (by decide) (by decide)
    minor_71_4_1 minor_71_4_2 matrix_71_4 (by decide) (by decide) allValid_4 (by change @Eq (ZMod 71) (fastLam case_71_4) ((480 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 4 at h
  subst k; decide
end

section
local instance : Fact case_71_5.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_5 : CaseImplies case_71_5 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_5 grid_71_5 refs_5 (-264) (by decide) (by decide)
    minor_71_5_1 minor_71_5_2 matrix_71_5 (by decide) (by decide) allValid_5 (by change @Eq (ZMod 71) (fastLam case_71_5) ((-264 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 5 at h
  subst k; decide
end

section
local instance : Fact case_71_6.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_6 : CaseImplies case_71_6 := by
  exact empty_implies case_71_6 (by decide) minor_71_6_1 minor_71_6_2 rfl
end

section
local instance : Fact case_71_7.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_7 : CaseImplies case_71_7 := by
  intro k hk he b h0 hb hp
  have h := surviving_weight case_71_7 grid_71_7 refs_7 (-24) (by decide) (by decide)
    minor_71_7_1 minor_71_7_2 matrix_71_7 (by decide) (by decide) allValid_7 (by change @Eq (ZMod 71) (fastLam case_71_7) ((-24 : ℤ) : ZMod 71); exact @of_decide_eq_true _ (ZMod.decidableEq 71 _ _) rfl)
    k hk he b h0 hb hp
  change k = 7 at h
  subst k; decide
end

section
local instance : Fact case_71_8.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_8 : CaseImplies case_71_8 := by
  exact empty_implies case_71_8 (by decide) minor_71_8_1 minor_71_8_2 rfl
end

section
local instance : Fact case_71_9.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_9 : CaseImplies case_71_9 := by
  exact empty_implies case_71_9 (by decide) minor_71_9_1 minor_71_9_2 rfl
end

section
local instance : Fact case_71_10.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_10 : CaseImplies case_71_10 := by
  exact empty_implies case_71_10 (by decide) minor_71_10_1 minor_71_10_2 rfl
end

section
local instance : Fact case_71_11.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_11 : CaseImplies case_71_11 := by
  exact empty_implies case_71_11 (by decide) minor_71_11_1 minor_71_11_2 rfl
end

section
local instance : Fact case_71_12.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_12 : CaseImplies case_71_12 := by
  exact empty_implies case_71_12 (by decide) minor_71_12_1 minor_71_12_2 rfl
end

section
local instance : Fact case_71_13.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_13 : CaseImplies case_71_13 := by
  exact empty_implies case_71_13 (by decide) minor_71_13_1 minor_71_13_2 rfl
end

section
local instance : Fact case_71_14.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_14 : CaseImplies case_71_14 := by
  exact empty_implies case_71_14 (by decide) minor_71_14_1 minor_71_14_2 rfl
end

section
local instance : Fact case_71_15.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_15 : CaseImplies case_71_15 := by
  exact empty_implies case_71_15 (by decide) minor_71_15_1 minor_71_15_2 rfl
end

section
local instance : Fact case_71_16.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_16 : CaseImplies case_71_16 := by
  exact empty_implies case_71_16 (by decide) minor_71_16_1 minor_71_16_2 rfl
end

section
local instance : Fact case_71_17.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_17 : CaseImplies case_71_17 := by
  exact empty_implies case_71_17 (by decide) minor_71_17_1 minor_71_17_2 rfl
end

section
local instance : Fact case_71_18.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_18 : CaseImplies case_71_18 := by
  exact empty_implies case_71_18 (by decide) minor_71_18_1 minor_71_18_2 rfl
end

section
local instance : Fact case_71_19.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_19 : CaseImplies case_71_19 := by
  exact empty_implies case_71_19 (by decide) minor_71_19_1 minor_71_19_2 rfl
end

section
local instance : Fact case_71_20.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_20 : CaseImplies case_71_20 := by
  exact empty_implies case_71_20 (by decide) minor_71_20_1 minor_71_20_2 rfl
end

section
local instance : Fact case_71_21.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_21 : CaseImplies case_71_21 := by
  exact empty_implies case_71_21 (by decide) minor_71_21_1 minor_71_21_2 rfl
end

section
local instance : Fact case_71_22.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_22 : CaseImplies case_71_22 := by
  exact empty_implies case_71_22 (by decide) minor_71_22_1 minor_71_22_2 rfl
end

section
local instance : Fact case_71_23.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_23 : CaseImplies case_71_23 := by
  exact empty_implies case_71_23 (by decide) minor_71_23_1 minor_71_23_2 rfl
end

section
local instance : Fact case_71_24.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_24 : CaseImplies case_71_24 := by
  exact empty_implies case_71_24 (by decide) minor_71_24_1 minor_71_24_2 rfl
end

section
local instance : Fact case_71_25.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_25 : CaseImplies case_71_25 := by
  exact empty_implies case_71_25 (by decide) minor_71_25_1 minor_71_25_2 rfl
end

section
local instance : Fact case_71_26.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_26 : CaseImplies case_71_26 := by
  exact empty_implies case_71_26 (by decide) minor_71_26_1 minor_71_26_2 rfl
end

section
local instance : Fact case_71_27.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_27 : CaseImplies case_71_27 := by
  exact empty_implies case_71_27 (by decide) minor_71_27_1 minor_71_27_2 rfl
end

section
local instance : Fact case_71_28.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_28 : CaseImplies case_71_28 := by
  exact empty_implies case_71_28 (by decide) minor_71_28_1 minor_71_28_2 rfl
end

section
local instance : Fact case_71_29.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_29 : CaseImplies case_71_29 := by
  exact empty_implies case_71_29 (by decide) minor_71_29_1 minor_71_29_2 rfl
end

section
local instance : Fact case_71_31.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_31 : CaseImplies case_71_31 := by
  exact empty_implies case_71_31 (by decide) minor_71_31_1 minor_71_31_2 rfl
end

section
local instance : Fact case_71_32.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_32 : CaseImplies case_71_32 := by
  exact empty_implies case_71_32 (by decide) minor_71_32_1 minor_71_32_2 rfl
end

section
local instance : Fact case_71_33.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_33 : CaseImplies case_71_33 := by
  exact empty_implies case_71_33 (by decide) minor_71_33_1 minor_71_33_2 rfl
end

section
local instance : Fact case_71_34.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_34 : CaseImplies case_71_34 := by
  exact empty_implies case_71_34 (by decide) minor_71_34_1 minor_71_34_2 rfl
end

section
local instance : Fact case_71_35.p.Prime := ⟨by change Nat.Prime 71; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_71_35 : CaseImplies case_71_35 := by
  exact empty_implies case_71_35 (by decide) minor_71_35_1 minor_71_35_2 rfl
end

section
local instance : Fact case_211_30.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_211_30 : CaseImplies case_211_30 := by
  exact empty_implies case_211_30 (by decide) minor_211_30_1 minor_211_30_2 rfl
end

section
local instance : Fact case_211_65.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_211_65 : CaseImplies case_211_65 := by
  exact empty_implies case_211_65 (by decide) minor_211_65_1 minor_211_65_2 rfl
end

section
local instance : Fact case_211_100.p.Prime := ⟨by change Nat.Prime 211; norm_num⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem close_211_100 : CaseImplies case_211_100 := by
  exact empty_implies case_211_100 (by decide) minor_211_100_1 minor_211_100_2 rfl
end

theorem finish (c : CaseData) (hc : c ∈ allCases) : CaseImplies c := by
  simp only [allCases,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact close_71_1
  · exact close_71_2
  · exact close_71_3
  · exact close_71_4
  · exact close_71_5
  · exact close_71_6
  · exact close_71_7
  · exact close_71_8
  · exact close_71_9
  · exact close_71_10
  · exact close_71_11
  · exact close_71_12
  · exact close_71_13
  · exact close_71_14
  · exact close_71_15
  · exact close_71_16
  · exact close_71_17
  · exact close_71_18
  · exact close_71_19
  · exact close_71_20
  · exact close_71_21
  · exact close_71_22
  · exact close_71_23
  · exact close_71_24
  · exact close_71_25
  · exact close_71_26
  · exact close_71_27
  · exact close_71_28
  · exact close_71_29
  · exact close_71_31
  · exact close_71_32
  · exact close_71_33
  · exact close_71_34
  · exact close_71_35
  · exact close_211_30
  · exact close_211_65
  · exact close_211_100

end XiongBridge

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_01436.main := by
  intro k hk b h0 hb hc
  obtain ⟨c,hm,he⟩ := XiongBridge.cover_weights k
  apply XiongBridge.finish c hm k hk he b h0 hb
  change XiongBridge.Multiplicative (fun n => b n - (4 * (k : ℂ) / (bernoulli (2*k) : ℂ)) *
    ∑ i ∈ Finset.Ico 1 n, (ArithmeticFunction.sigma (2*k-1) i : ℂ) * b (n-i)) at hc
  unfold XiongBridge.product
  simpa only [XiongBernoulli.lamQ,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_natCast,neg_div,neg_mul,sub_eq_add_neg] using hc
