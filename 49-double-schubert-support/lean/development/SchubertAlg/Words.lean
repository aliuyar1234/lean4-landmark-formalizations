import OMAStatements.S_arxiv_2608_17378

namespace OMA.S_arxiv_2608_17378

variable {n : ℕ}

def adjSwap (i : Fin (n - 1)) : Perm n :=
  Equiv.swap (adjacentPositions i).1 (adjacentPositions i).2

@[simp] theorem wordProduct_nil : wordProduct (n := n) [] = 1 := rfl

@[simp] theorem wordProduct_cons (i : Fin (n - 1)) (l : List (Fin (n - 1))) :
    wordProduct (i :: l) = adjSwap i * wordProduct l := rfl

@[simp] theorem wordProduct_append (l m : List (Fin (n - 1))) :
    wordProduct (l ++ m) = wordProduct l * wordProduct m := by
  simp [wordProduct]

def inversions (w : Perm n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ w x.2 < w x.1

@[simp] theorem mem_inversions (w : Perm n) (x : Fin n × Fin n) :
    x ∈ inversions w ↔ x.1 < x.2 ∧ w x.2 < w x.1 := by simp [inversions]

theorem inversionLength_eq_card (w : Perm n) :
    inversionLength w = (inversions w).card := rfl

@[simp] theorem inversionLength_one : inversionLength (1 : Perm n) = 0 := by
  simp [inversionLength]
  grind

theorem inversionLength_le_bound (w : Perm n) : inversionLength w ≤ n * (n - 1) / 2 := by
  calc
    _ ≤ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2).card := by
      apply Finset.card_le_card
      intro x hx
      simpa using ((mem_inversions _ _).mp hx).1
    _ = _ := by rw [Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

@[simp] theorem inversionLength_inv (w : Perm n) : inversionLength w⁻¹ = inversionLength w := by
  rw [inversionLength_eq_card, inversionLength_eq_card]
  apply Finset.card_bij' (fun x _ => (w⁻¹ x.2, w⁻¹ x.1)) (fun x _ => (w x.2, w x.1))
  all_goals simp [and_comm]

private theorem adjSwap_lt_iff (i : Fin (n - 1)) (x y : Fin n) (_hxy : x ≠ y) :
    adjSwap i x < adjSwap i y ↔
      (x < y ∧ (x,y) ≠ adjacentPositions i) ∨ (y,x) = adjacentPositions i := by
  simp only [adjSwap, adjacentPositions, Equiv.swap_apply_def, Prod.mk.injEq]
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at * <;> omega

theorem inversions_left_adjSwap_up (w : Perm n) (i : Fin (n - 1))
    (h : w⁻¹ (adjacentPositions i).1 < w⁻¹ (adjacentPositions i).2) :
    inversions (adjSwap i * w) = insert (w⁻¹ (adjacentPositions i).1, w⁻¹ (adjacentPositions i).2) (inversions w) := by
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have hab : a < b := by simp [a, b, adjacentPositions, Fin.lt_def]
  ext ⟨x,y⟩
  simp only [mem_inversions, Finset.mem_insert, Prod.mk.injEq, Equiv.Perm.mul_apply]
  by_cases hxy : x = y
  · subst y
    simp_all
    grind
  · rw [adjSwap_lt_iff _ _ _ (w.injective.ne (Ne.symm hxy))]
    change (x < y ∧ ((w y < w x ∧ (w y,w x) ≠ (a,b)) ∨ (w x,w y) = (a,b))) ↔ _
    simp only [Prod.mk.injEq, ← Equiv.eq_symm_apply, Equiv.Perm.inv_def] at *
    grind

theorem inversionLength_left_adjSwap_up (w : Perm n) (i : Fin (n - 1))
    (h : w⁻¹ (adjacentPositions i).1 < w⁻¹ (adjacentPositions i).2) :
    inversionLength (adjSwap i * w) = inversionLength w + 1 := by
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have hab : a < b := by simp [a, b, adjacentPositions, Fin.lt_def]
  have hins : (w⁻¹ a, w⁻¹ b) ∉ inversions w := by simp [not_lt_of_ge hab.le]
  rw [inversionLength_eq_card, inversions_left_adjSwap_up _ _ h, Finset.card_insert_of_notMem hins, inversionLength_eq_card]

@[simp] theorem adjSwap_inv (i : Fin (n - 1)) : (adjSwap i)⁻¹ = adjSwap i :=
  Equiv.swap_inv _ _

@[simp] theorem adjSwap_mul_self (i : Fin (n - 1)) : adjSwap i * adjSwap i = 1 :=
  Equiv.swap_mul_self _ _

theorem inversionLength_left_adjSwap_down (w : Perm n) (i : Fin (n - 1))
    (h : w⁻¹ (adjacentPositions i).2 < w⁻¹ (adjacentPositions i).1) :
    inversionLength (adjSwap i * w) + 1 = inversionLength w := by
  have hh := inversionLength_left_adjSwap_up (adjSwap i * w) i
  simp only [mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply, ← mul_assoc, adjSwap_mul_self,
    one_mul] at hh
  exact (hh (by simpa [adjSwap] using h)).symm

theorem inversionLength_right_adjSwap_up (w : Perm n) (i : Fin (n - 1))
    (h : w (adjacentPositions i).1 < w (adjacentPositions i).2) :
    inversionLength (w * adjSwap i) = inversionLength w + 1 := by
  rw [← inversionLength_inv (w * _), mul_inv_rev, adjSwap_inv, ← inversionLength_inv w]
  exact inversionLength_left_adjSwap_up w⁻¹ i (by simpa using h)

theorem inversionLength_right_adjSwap_down (w : Perm n) (i : Fin (n - 1))
    (h : w (adjacentPositions i).2 < w (adjacentPositions i).1) :
    inversionLength (w * adjSwap i) + 1 = inversionLength w := by
  rw [← inversionLength_inv (w * _), mul_inv_rev, adjSwap_inv, ← inversionLength_inv w]
  exact inversionLength_left_adjSwap_down w⁻¹ i (by simpa using h)

theorem inversionLength_left_adjSwap_le (w : Perm n) (i : Fin (n - 1)) :
    inversionLength (adjSwap i * w) ≤ inversionLength w + 1 := by
  have hne : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by
    simp [adjacentPositions, Fin.ext_iff]
  rcases lt_or_gt_of_ne (w⁻¹.injective.ne hne) with h | h
  · exact (inversionLength_left_adjSwap_up _ _ h).le
  · have := inversionLength_left_adjSwap_down _ _ h
    omega

private theorem exists_left_descent (w : Perm n) (hne : w ≠ 1) :
    ∃ i : Fin (n - 1), w⁻¹ (adjacentPositions i).2 < w⁻¹ (adjacentPositions i).1 := by
  cases n with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ k =>
    by_contra! h
    have hm : StrictMono (w⁻¹ : Perm (k+1)) := Fin.strictMono_iff_lt_succ.mpr fun i => by
      exact lt_of_le_of_ne (h i) (w⁻¹.injective.ne (by simp [Fin.ext_iff]))
    apply hne
    apply inv_injective
    apply Equiv.ext
    exact congrFun hm.eq_id

theorem exists_reducedWord (w : Perm n) : ∃ l, IsReducedWordFor l w := by
  by_cases hw : w = 1
  · subst w
    exact ⟨[], rfl, inversionLength_one.symm⟩
  obtain ⟨i, hi⟩ := exists_left_descent w hw
  have hlen := inversionLength_left_adjSwap_down w i hi
  obtain ⟨l, hl, hr⟩ := exists_reducedWord (adjSwap i * w)
  exact ⟨i :: l, by rw [wordProduct_cons, hl, ← mul_assoc, adjSwap_mul_self, one_mul],
    by simpa [hr] using hlen⟩
termination_by inversionLength w

theorem inversionLength_wordProduct_le (l : List (Fin (n - 1))) :
    inversionLength (wordProduct l) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih => exact (inversionLength_left_adjSwap_le _ _).trans (Nat.add_le_add_right ih 1)

theorem inversionLength_mul_le (u v : Perm n) :
    inversionLength (u * v) ≤ inversionLength u + inversionLength v := by
  obtain ⟨l, hl, ll⟩ := exists_reducedWord u
  obtain ⟨m, hm, lm⟩ := exists_reducedWord v
  simpa [hl, hm, ll, lm] using inversionLength_wordProduct_le (l ++ m)

def Suffix (b u : Perm n) : Prop := ∃ a : Perm n, IsReducedProduct a b u

theorem Suffix.refl (u : Perm n) : Suffix u u :=
  ⟨1, one_mul _, by simp⟩

theorem Suffix.trans {a b c : Perm n} (hab : Suffix a b) (hbc : Suffix b c) : Suffix a c := by
  obtain ⟨x, rfl, hx⟩ := hab
  obtain ⟨y, rfl, hy⟩ := hbc
  refine ⟨y * x, mul_assoc .., ?_⟩
  have h1 := inversionLength_mul_le y x
  have h2 := inversionLength_mul_le (y * x) a
  rw [mul_assoc] at h2
  omega

def leftCover (b u : Perm n) : Prop :=
  ∃ i, u = adjSwap i * b ∧ inversionLength u = inversionLength b + 1

theorem Suffix.induction {b u : Perm n} (h : Suffix b u) {P : Perm n → Prop}
    (hb : P b) (step : ∀ {x y}, leftCover x y → P x → P y) : P u := by
  obtain ⟨a, rfl, ha⟩ := h
  by_cases he : a = 1
  · simpa [he] using hb
  obtain ⟨i, hi⟩ := exists_left_descent a he
  let c := adjSwap i * a
  have hc : inversionLength c + 1 = inversionLength a := inversionLength_left_adjSwap_down _ _ hi
  have heq : adjSwap i * (c * b) = a * b := by simp [c, ← mul_assoc]
  have h1 := inversionLength_left_adjSwap_le (c * b) i
  rw [heq] at h1
  have h2 := inversionLength_mul_le c b
  apply step (x := c * b) ⟨i, heq.symm, by omega⟩
  exact Suffix.induction ⟨c, rfl, by omega⟩ hb step
termination_by inversionLength u
decreasing_by
  subst_vars
  change inversionLength (c * b) < inversionLength (a * b)
  omega

def BruhatCover (v z : Perm n) : Prop :=
  ∃ a b : Fin n, a < b ∧ z = v * Equiv.swap a b ∧ inversionLength z = inversionLength v + 1

def Bruhat (u w : Perm n) : Prop := Relation.ReflTransGen BruhatCover u w

theorem Bruhat.refl (u : Perm n) : Bruhat u u := Relation.ReflTransGen.refl

theorem Bruhat.trans {u v w : Perm n} (hu : Bruhat u v) (hv : Bruhat v w) : Bruhat u w :=
  Relation.ReflTransGen.trans hu hv

theorem Bruhat.eq_or_length_lt {u w : Perm n} (h : Bruhat u w) :
    u = w ∨ inversionLength u < inversionLength w := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h hc ih =>
    obtain ⟨_, _, _, _, hl⟩ := hc
    rcases ih with rfl | ih <;> exact Or.inr (by omega)

theorem Bruhat.length_le {u w : Perm n} (h : Bruhat u w) : inversionLength u ≤ inversionLength w :=
  h.eq_or_length_lt.elim (fun e => e ▸ le_rfl) LT.lt.le

theorem Bruhat.eq_of_length_eq {u w : Perm n} (h : Bruhat u w)
    (hl : inversionLength u = inversionLength w) : u = w :=
  h.eq_or_length_lt.resolve_right (by omega)

theorem Bruhat.antisymm {u w : Perm n} (h : Bruhat u w) (g : Bruhat w u) : u = w :=
  h.eq_of_length_eq (Nat.le_antisymm h.length_le g.length_le)

theorem cover_positions_unique {v : Perm n} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (heq : v * Equiv.swap a b = v * Equiv.swap c d) : a = c ∧ b = d := by
  have he := mul_left_cancel heq
  have ha := Equiv.congr_fun he a
  have hb := Equiv.congr_fun he b
  simp only [Equiv.swap_apply_left] at ha
  simp only [Equiv.swap_apply_right] at hb
  simp only [Equiv.swap_apply_def] at ha hb
  split_ifs at ha hb <;> grind

noncomputable def coverWeight (v z : Perm n) : ℚ := by
  classical
  exact if h : BruhatCover v z then
    ((h.choose_spec.choose : Fin n).val : ℚ) - (h.choose.val : ℚ) else 0

theorem coverWeight_eq {v z : Perm n} {a b : Fin n} (hab : a < b)
    (hz : z = v * Equiv.swap a b) (hl : inversionLength z = inversionLength v + 1) :
    coverWeight v z = (b.val : ℚ) - (a.val : ℚ) := by
  have h : BruhatCover v z := ⟨a,b,hab,hz,hl⟩
  have hs := h.choose_spec.choose_spec
  obtain ⟨ha,hb⟩ := cover_positions_unique hs.1 hab (hs.2.1.symm.trans hz)
  simp only [coverWeight, dif_pos h]
  rw [hb, ha]

noncomputable def higherCovers (v : Perm n) : Finset (Perm n) := by
  classical exact Finset.univ.filter (BruhatCover v)

noncomputable def lowerCovers (w : Perm n) : Finset (Perm n) := by
  classical exact Finset.univ.filter (fun v => BruhatCover v w)

private theorem sum_remove_two {A : Type*} [AddCommMonoid A] (g : Fin n → A) {a b : Fin n}
    (hab : a ≠ b) : ∑ i, g i = (∑ i ∈ (Finset.univ.erase a).erase b, g i) + g b + g a := by
  rw [Finset.sum_erase_add _ _ (by simp [hab.symm]), Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private def invEntry (p : Perm n) (x y : Fin n) : ℤ := if x < y ∧ p y < p x then 1 else 0

private theorem sum_invEntry (p : Perm n) : (∑ x, ∑ y, invEntry p x y) = (inversionLength p : ℤ) := by
  rw [← Fintype.sum_prod_type (fun x : Fin n × Fin n => invEntry p x.1 x.2)]
  simp [invEntry, inversionLength, Finset.sum_boole]

theorem inversionLength_right_swap_diff (p : Perm n) {a b : Fin n} (hab : a < b) (hp : p a < p b) :
    (inversionLength (p * Equiv.swap a b) : ℤ) - inversionLength p =
      1 + 2 * ((Finset.univ.filter (fun k => a < k ∧ k < b ∧ p a < p k ∧ p k < p b)).card : ℤ) := by
  let R := (Finset.univ.erase a).erase b
  let z := p * Equiv.swap a b
  let d := fun x y => invEntry z x y - invEntry p x y
  have outside {x : Fin n} (hx : x ∈ R) : x ≠ a ∧ x ≠ b := by simpa [R, and_comm] using hx
  have hz {x : Fin n} (hx : x ∈ R) : z x = p x :=
    congrArg p (Equiv.swap_apply_of_ne_of_ne (outside hx).1 (outside hx).2)
  have hza : z a = p b := by simp [z]
  have hzb : z b = p a := by simp [z]
  have h00 : ∀ x ∈ R, ∀ y ∈ R, d x y = 0 := by
    intro x hx y hy
    simp [d, invEntry, hz hx, hz hy]
  have h01 : ∀ x ∈ R, d x b + d x a + d b x + d a x =
      if a < x ∧ x < b ∧ p a < p x ∧ p x < p b then 2 else 0 := by
    intro x hx
    obtain ⟨hxa,hxb⟩ := outside hx
    have hpa := p.injective.ne hxa
    have hpb := p.injective.ne hxb
    simp only [d, invEntry, hz hx, hza, hzb]
    grind
  have h11 : d b b + d b a + (d a b + d a a) = 1 := by
    simp [d, invEntry, hza, hzb, hab, hab.not_gt, hp, hp.not_gt]
  rw [← sum_invEntry, ← sum_invEntry, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change ∑ x, ∑ y, d x y = _
  rw [sum_remove_two _ hab.ne]
  simp_rw [sum_remove_two (d _) hab.ne]
  change (∑ x ∈ R, ((∑ y ∈ R, d x y) + d x b + d x a)) +
    ((∑ y ∈ R, d b y) + d b b + d b a) + ((∑ y ∈ R, d a y) + d a b + d a a) = _
  have re : (∑ x ∈ R, ((∑ y ∈ R, d x y) + d x b + d x a)) =
      ∑ x ∈ R, (d x b + d x a) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [Finset.sum_eq_zero (h00 x hx)]
  rw [re]
  calc
    _ = (∑ x ∈ R, (d x b + d x a + d b x + d a x)) + (d b b + d b a + (d a b + d a a)) := by
      simp only [Finset.sum_add_distrib]
      ring
    _ = _ := by
      rw [h11, Finset.sum_congr rfl h01, ← Finset.sum_filter]
      have hR : R.filter (fun k => a < k ∧ k < b ∧ p a < p k ∧ p k < p b) =
          Finset.univ.filter (fun k => a < k ∧ k < b ∧ p a < p k ∧ p k < p b) := by
        ext x
        simp [R]
        grind
      rw [hR]
      simp
      ring

theorem inversionLength_right_swap_down_diff (p : Perm n) {a b : Fin n} (hab : a < b) (hp : p b < p a) :
    (inversionLength p : ℤ) - inversionLength (p * Equiv.swap a b) =
      1 + 2 * ((Finset.univ.filter (fun k => a < k ∧ k < b ∧ p b < p k ∧ p k < p a)).card : ℤ) := by
  let z := p * Equiv.swap a b
  have H := inversionLength_right_swap_diff z hab (by simpa [z] using hp)
  have he : z * Equiv.swap a b = p := by simp [z, mul_assoc]
  have hmid : Finset.univ.filter (fun k => a < k ∧ k < b ∧ z a < z k ∧ z k < z b) =
      Finset.univ.filter (fun k => a < k ∧ k < b ∧ p b < p k ∧ p k < p a) := by
    ext k
    by_cases h : a < k ∧ k < b
    · simp [z, h.1, h.2, Equiv.swap_apply_of_ne_of_ne h.1.ne.symm h.2.ne]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
  simpa only [he, hmid] using H

theorem inversionLength_left_swap_diff (p : Perm n) {a b : Fin n} (hab : a < b) (hp : p⁻¹ a < p⁻¹ b) :
    (inversionLength (Equiv.swap a b * p) : ℤ) - inversionLength p =
      1 + 2 * ((Finset.univ.filter (fun k => a < k ∧ k < b ∧ p⁻¹ a < p⁻¹ k ∧ p⁻¹ k < p⁻¹ b)).card : ℤ) := by
  rw [← inversionLength_inv (Equiv.swap a b * p), mul_inv_rev, Equiv.swap_inv, ← inversionLength_inv p]
  exact inversionLength_right_swap_diff _ hab hp

theorem inversionLength_left_swap_down_diff (p : Perm n) {a b : Fin n} (hab : a < b) (hp : p⁻¹ b < p⁻¹ a) :
    (inversionLength p : ℤ) - inversionLength (Equiv.swap a b * p) =
      1 + 2 * ((Finset.univ.filter (fun k => a < k ∧ k < b ∧ p⁻¹ b < p⁻¹ k ∧ p⁻¹ k < p⁻¹ a)).card : ℤ) := by
  rw [← inversionLength_inv (Equiv.swap a b * p), mul_inv_rev, Equiv.swap_inv, ← inversionLength_inv p]
  exact inversionLength_right_swap_down_diff _ hab hp

theorem inversionLength_right_swap_up_iff (p : Perm n) {a b : Fin n} (hab : a < b) :
    inversionLength p < inversionLength (p * Equiv.swap a b) ↔ p a < p b := by
  constructor
  · intro h
    by_contra! hle
    have hba := lt_of_le_of_ne hle (p.injective.ne hab.ne.symm)
    have h' := inversionLength_right_swap_diff (p * Equiv.swap a b) hab (by simpa using hba)
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at h'
    omega
  · intro h
    have hh := inversionLength_right_swap_diff p hab h
    omega

theorem inversionLength_left_swap_up_iff (p : Perm n) {a b : Fin n} (hab : a < b) :
    inversionLength p < inversionLength (Equiv.swap a b * p) ↔ p⁻¹ a < p⁻¹ b := by
  rw [← inversionLength_inv (Equiv.swap a b * p), ← inversionLength_inv p, mul_inv_rev, Equiv.swap_inv]
  exact inversionLength_right_swap_up_iff _ hab

theorem BruhatCover.ascending {p q : Perm n} {a b : Fin n} (hab : a < b)
    (heq : q = p * Equiv.swap a b) (hlen : inversionLength q = inversionLength p + 1) :
    p a < p b :=
  (inversionLength_right_swap_up_iff _ hab).mp (by rw [← heq, hlen]; omega)

/-- Count the entries in the first k positions whose values are below r. -/
def prefixRank (p : Perm n) (k r : ℕ) : ℤ :=
  ∑ j : Fin n, if j.val < k ∧ (p j).val < r then 1 else 0

def RankBelow (u w : Perm n) : Prop := ∀ k r, prefixRank w k r ≤ prefixRank u k r

theorem prefixRank_swap_sub (p : Perm n) {a b : Fin n} (hab : a < b) (hp : p a < p b) (k r : ℕ) :
    prefixRank p k r - prefixRank (p * Equiv.swap a b) k r =
      if a.val < k ∧ k ≤ b.val ∧ (p a).val < r ∧ r ≤ (p b).val then 1 else 0 := by
  let d := fun j : Fin n => (if j.val < k ∧ (p j).val < r then (1:ℤ) else 0) -
    (if j.val < k ∧ (p (Equiv.swap a b j)).val < r then 1 else 0)
  rw [prefixRank, prefixRank, ← Finset.sum_sub_distrib]
  change ∑ j, d j = _
  rw [← Finset.sum_erase_add _ d (Finset.mem_univ a),
      ← Finset.sum_erase_add _ d (show b ∈ Finset.univ.erase a by simp [hab.ne.symm])]
  have h0 : ∑ j ∈ (Finset.univ.erase a).erase b, d j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have H : j ≠ b ∧ j ≠ a := by simpa using hj
    simp [d, Equiv.swap_apply_of_ne_of_ne H.2 H.1]
  rw [h0]
  simp only [d, Equiv.swap_apply_left, Equiv.swap_apply_right]
  change a.val < b.val at hab
  change (p a).val < (p b).val at hp
  split_ifs <;> omega

private theorem prefixRank_next (p : Perm n) (a : Fin n) (r : ℕ) :
    prefixRank p (a.val+1) r = prefixRank p a.val r + (if (p a).val < r then 1 else 0) := by
  unfold prefixRank
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  simp only [Nat.lt_add_one, true_and, lt_self_iff_false, false_and, if_false, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hn := Finset.ne_of_mem_erase hj
  have hv : j.val ≠ a.val := fun e => hn (Fin.ext e)
  split_ifs <;> omega

private theorem prefixRank_same_before {p q : Perm n} {a : Fin n} (hp : ∀ i < a, p i = q i)
    (r : ℕ) : prefixRank p a.val r = prefixRank q a.val r := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i < a
  · simp [hp i hi]
  · have hh : ¬ i.val < a.val := hi
    simp [hh]

private theorem prefixRank_strip (p : Perm n) (k r t : ℕ) (hrt : r ≤ t) :
    prefixRank p k t - prefixRank p k r =
      ∑ i : Fin n, if i.val < k ∧ r ≤ (p i).val ∧ (p i).val < t then (1:ℤ) else 0 := by
  rw [prefixRank, prefixRank, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem rankBelow_swap_step {p q : Perm n} {a b : Fin n} (hpq : RankBelow p q)
    (hab : a < b) (hpa : p a < p b) (hpb : p b ≤ q a)
    (hbefore : ∀ i < a, p i = q i)
    (hgap : ∀ i, a < i → i < b → p a < p i → q a < p i) :
    RankBelow (p * Equiv.swap a b) q := by
  intro k r
  have H := prefixRank_swap_sub p hab hpa k r
  split_ifs at H with h
  · obtain ⟨hak,hkb,har,hrb⟩ := h
    let t := (q a).val + 1
    have hrq : r ≤ (q a).val := hrb.trans hpb
    have hrt : r ≤ t := Nat.le_succ_of_le hrq
    have hp := prefixRank_strip p k r t hrt
    have hq := prefixRank_strip q k r t hrt
    have hle := hpq k t
    let entry := fun (w : Perm n) (i : Fin n) =>
      if i.val < k ∧ r ≤ (w i).val ∧ (w i).val < t then (1:ℤ) else 0
    change _ = ∑ i, entry p i at hp
    change _ = ∑ i, entry q i at hq
    have hqa : entry q a = 1 := by simp [entry, hak, hrq, t]
    have hpo : entry p a = 0 := by simp [entry, Nat.not_le.mpr har]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), hpo] at hp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), hqa] at hq
    have hh : (∑ i ∈ Finset.univ.erase a, entry p i) ≤ ∑ i ∈ Finset.univ.erase a, entry q i := by
      apply Finset.sum_le_sum
      intro i hi
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hia | hai
      · simp [entry, hbefore i hia]
      · by_cases hk : i.val < k
        · have hib : i < b := (show i.val < b.val from Nat.lt_of_lt_of_le hk hkb)
          by_cases hri : r ≤ (p i).val
          · have hg := hgap i hai hib (Nat.lt_of_lt_of_le har hri)
            have hn : ¬ (p i).val < t := Nat.not_lt_of_ge hg
            simp [entry, hn]
            split_ifs <;> omega
          · simp [entry, hri]
            split_ifs <;> omega
        · simp [entry, hk]
    omega
  · have := hpq k r
    omega

/-- At the first disagreement, swap with the earliest admissible larger value. -/
private theorem rankBelow_next_cover {p q : Perm n} (hpq : RankBelow p q) (hne : p ≠ q) :
    ∃ z, BruhatCover p z ∧ RankBelow z q := by
  let D := Finset.univ.filter (fun i => p i ≠ q i)
  have hD : D.Nonempty := by
    by_contra! h
    apply hne
    apply Equiv.ext
    intro i
    by_contra hi
    have hh : i ∈ D := by simp [D, hi]
    rw [h] at hh
    exact Finset.notMem_empty _ hh
  let a := D.min' hD
  have haD := D.min'_mem hD
  have ha : p a ≠ q a := (Finset.mem_filter.mp haD).2
  have hbefore (i : Fin n) (hi : i < a) : p i = q i := by
    by_contra hh
    exact (not_le_of_gt hi) (D.min'_le i (by simp [D, hh]))
  have hpa : p a < q a := by
    by_contra! hle
    have hl := lt_of_le_of_ne hle ha.symm
    have H := hpq (a.val+1) ((q a).val+1)
    rw [prefixRank_next, prefixRank_next, prefixRank_same_before hbefore] at H
    have hn : ¬ (p a).val < (q a).val + 1 := Nat.not_lt_of_ge hl
    simp [hn] at H
  let B := Finset.univ.filter fun i => a < i ∧ p a < p i ∧ p i ≤ q a
  have hB : B.Nonempty := by
    let j := p⁻¹ (q a)
    have hj : p j = q a := p.apply_symm_apply _
    have haj : a < j := by
      by_contra! hja
      rcases lt_or_eq_of_le hja with h | h
      · exact h.ne (q.injective ((hbefore j h).symm.trans hj))
      · exact ha (h ▸ hj)
    exact ⟨j, by simp [B, haj, hj, hpa]⟩
  let b := B.min' hB
  have hb : a < b ∧ p a < p b ∧ p b ≤ q a := (Finset.mem_filter.mp (B.min'_mem hB)).2
  have gap (i : Fin n) (hai : a < i) (hib : i < b) (hpi : p a < p i) : q a < p i := by
    by_contra! h
    exact (not_le_of_gt hib) (B.min'_le i (by simp [B, hai, hpi, h]))
  refine ⟨p * Equiv.swap a b, ⟨a, b, hb.1, rfl, ?_⟩, rankBelow_swap_step hpq hb.1 hb.2.1 hb.2.2 hbefore gap⟩
  have H := inversionLength_right_swap_diff p hb.1 hb.2.1
  have h0 : (Finset.univ.filter fun i => a < i ∧ i < b ∧ p a < p i ∧ p i < p b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact (not_lt_of_ge hb.2.2) ((gap i hi'.1 hi'.2.1 hi'.2.2.1).trans hi'.2.2.2)
  rw [h0] at H
  simp at H
  omega

theorem bruhat_iff_rankBelow (u w : Perm n) : Bruhat u w ↔ RankBelow u w := by
  constructor
  · intro h
    induction h with
    | refl => exact fun _ _ => le_rfl
    | tail _ hc ih =>
      obtain ⟨a,b,hab,rfl,hl⟩ := hc
      have hh := BruhatCover.ascending hab rfl hl
      intro k r
      have he := prefixRank_swap_sub _ hab hh k r
      have := ih k r
      split_ifs at he <;> omega
  · intro h
    by_cases he : u = w
    · exact he ▸ Bruhat.refl _
    obtain ⟨z,huz,hzw⟩ := rankBelow_next_cover h he
    have hl : inversionLength z = inversionLength u + 1 := by
      obtain ⟨_,_,_,_,hh⟩ := huz
      exact hh
    have bound := inversionLength_le_bound z
    exact Bruhat.trans (Relation.ReflTransGen.single huz) ((bruhat_iff_rankBelow z w).mpr hzw)
termination_by n * (n - 1) / 2 - inversionLength u
decreasing_by omega

private theorem middle_of_rank {u w : Perm n} {a b : Fin n} (hab : b.val = a.val + 1)
    (hu : u a < u b ∨ w b < w a)
    (outside : ∀ k r, k ≠ b.val → prefixRank w k r ≤ prefixRank u k r) : RankBelow u w := by
  intro k r
  by_cases hk : k = b.val
  · subst k
    have H := outside a.val r (by omega)
    have J := outside (b.val+1) r (by omega)
    rw [prefixRank_next, prefixRank_next, hab, prefixRank_next, prefixRank_next] at J
    rw [hab, prefixRank_next, prefixRank_next]
    simp only [Fin.lt_def] at hu
    split_ifs at * <;> omega
  · exact outside k r hk

private theorem prefixRank_adjSwap_off (p : Perm n) (i : Fin (n-1)) {k : ℕ}
    (hk : k ≠ (adjacentPositions i).2.val) (r : ℕ) :
    prefixRank (p * adjSwap i) k r = prefixRank p k r := by
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have hab : a < b := by simp [a,b,adjacentPositions,Fin.lt_def]
  have hnot : ¬ (a.val < k ∧ k ≤ b.val) := by
    change k ≠ i.val + 1 at hk
    change ¬ (i.val < k ∧ k ≤ i.val+1)
    omega
  rcases lt_or_gt_of_ne (p.injective.ne hab.ne) with hu | hd
  · have H := prefixRank_swap_sub p hab hu k r
    change prefixRank (p * Equiv.swap a b) k r = _
    split_ifs at H <;> omega
  · have H := prefixRank_swap_sub (p * Equiv.swap a b) hab (by simpa using hd) k r
    simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at H
    change prefixRank (p * Equiv.swap a b) k r = _
    split_ifs at H <;> omega

theorem right_lift {u p : Perm n} (i : Fin (n-1))
    (hup : p (adjacentPositions i).1 < p (adjacentPositions i).2) :
    Bruhat u (p * adjSwap i) ↔ Bruhat u p ∨
      (Bruhat (u * adjSwap i) p ∧ inversionLength u = inversionLength (u * adjSwap i) + 1) := by
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have hab : a < b := by simp [a,b,adjacentPositions,Fin.lt_def]
  have hba : b.val = a.val + 1 := rfl
  have hdb : (p * adjSwap i) b < (p * adjSwap i) a := by simpa [adjSwap,a,b] using hup
  simp only [bruhat_iff_rankBelow]
  constructor
  · intro h
    rcases lt_or_gt_of_ne (u.injective.ne hab.ne) with hu | hd
    · left
      apply middle_of_rank hba (.inl hu)
      intro k r hk
      simpa only [prefixRank_adjSwap_off _ _ hk] using h k r
    · right
      refine ⟨?_, (inversionLength_right_adjSwap_down _ _ hd).symm⟩
      apply middle_of_rank hba (.inl (by simpa [adjSwap,a,b] using hd))
      intro k r hk
      rw [prefixRank_adjSwap_off _ _ hk]
      simpa only [prefixRank_adjSwap_off _ _ hk] using h k r
  · intro h
    apply middle_of_rank hba (.inr hdb)
    intro k r hk
    rw [prefixRank_adjSwap_off _ _ hk]
    rcases h with h | ⟨h,_⟩
    · exact h k r
    · simpa only [prefixRank_adjSwap_off _ _ hk] using h k r

theorem prefixRank_inv (p : Perm n) (k r : ℕ) : prefixRank p⁻¹ k r = prefixRank p r k := by
  unfold prefixRank
  apply Fintype.sum_equiv p⁻¹
  intro x
  simp [and_comm]

theorem bruhat_inv_iff (u w : Perm n) : Bruhat u⁻¹ w⁻¹ ↔ Bruhat u w := by
  simp only [bruhat_iff_rankBelow, RankBelow, prefixRank_inv]
  exact ⟨fun h k r => h r k, fun h k r => h r k⟩

theorem left_lift {u p : Perm n} (i : Fin (n-1))
    (hup : p⁻¹ (adjacentPositions i).1 < p⁻¹ (adjacentPositions i).2) :
    Bruhat u (adjSwap i * p) ↔ Bruhat u p ∨
      (Bruhat (adjSwap i * u) p ∧ inversionLength u = inversionLength (adjSwap i * u) + 1) := by
  have H := right_lift (u := u⁻¹) i hup
  have h (x : Perm n) : x⁻¹ * adjSwap i = (adjSwap i * x)⁻¹ := by simp
  simpa only [h, bruhat_inv_iff, inversionLength_inv] using H

def tailSelection {m : ℕ} (S : Finset (Fin (m+1))) : Finset (Fin m) :=
  Finset.univ.filter fun j => j.succ ∈ S

theorem selectedWord_cons (i : Fin (n - 1)) (l : List (Fin (n - 1)))
    (S : Finset (Fin (i :: l).length)) :
    selectedWord (i :: l) S =
      if (0 : Fin (l.length+1)) ∈ S then i :: selectedWord l (tailSelection S)
      else selectedWord l (tailSelection S) := by
  unfold selectedWord
  rw [List.ofFn_succ]
  have he : (List.ofFn fun j : Fin l.length => j.succ) =
      (List.ofFn fun j : Fin l.length => j).map Fin.succ := by rw [List.map_ofFn]; rfl
  rw [he]
  by_cases h : (0 : Fin (l.length+1)) ∈ S <;>
    simp [h, tailSelection] <;> rw [← List.map_ofFn, List.filterMap_map] <;> rfl

theorem left_reduced_iff (i : Fin (n-1)) (l : List (Fin (n-1))) (p : Perm n) :
    IsReducedWordFor (i :: l) p ↔
      IsReducedWordFor l (adjSwap i * p) ∧ inversionLength p = inversionLength (adjSwap i * p) + 1 := by
  constructor
  · rintro ⟨he,hl⟩
    have e : wordProduct l = adjSwap i * p := by simp [← he, ← mul_assoc]
    have h1 := inversionLength_wordProduct_le l
    have h2 := inversionLength_left_adjSwap_le (wordProduct l) i
    rw [← wordProduct_cons, he, e] at h2
    rw [e] at h1
    change l.length + 1 = inversionLength p at hl
    exact ⟨⟨e, by omega⟩, by omega⟩
  · rintro ⟨⟨he,hl⟩,hp⟩
    exact ⟨by simp [he, ← mul_assoc], by simpa [hl] using hp.symm⟩

private theorem selected_reduced_cons_iff (i : Fin (n - 1)) (l : List (Fin (n - 1))) (u : Perm n) :
    (∃ S, IsReducedWordFor (selectedWord (i :: l) S) u) ↔
    (∃ S, IsReducedWordFor (selectedWord l S) u) ∨
    ((∃ S, IsReducedWordFor (selectedWord l S) (adjSwap i * u)) ∧
      inversionLength u = inversionLength (adjSwap i * u) + 1) := by
  constructor
  · rintro ⟨S,hS⟩
    rw [selectedWord_cons] at hS
    split_ifs at hS
    · obtain ⟨h,hh⟩ := (left_reduced_iff ..).mp hS
      exact Or.inr ⟨⟨_,h⟩,hh⟩
    · exact Or.inl ⟨_,hS⟩
  · have hm (S : Finset (Fin l.length)) : tailSelection (S.map (Fin.succEmb _)) = S := by
      ext j
      simp [tailSelection]
    have hi (S : Finset (Fin l.length)) : tailSelection (insert 0 (S.map (Fin.succEmb _))) = S := by
      ext j
      simp [tailSelection]
    rintro (⟨S,h⟩ | ⟨⟨S,h⟩,hh⟩)
    · refine ⟨S.map (Fin.succEmb _), ?_⟩
      simpa [selectedWord_cons, hm] using h
    · refine ⟨insert 0 (S.map (Fin.succEmb _)), ?_⟩
      simpa [selectedWord_cons, hi, left_reduced_iff] using And.intro h hh

theorem bruhat_iff_selectedWord {p : Perm n} {l : List (Fin (n - 1))}
    (hp : IsReducedWordFor l p) (u : Perm n) :
    Bruhat u p ↔ ∃ S, IsReducedWordFor (selectedWord l S) u := by
  induction l generalizing p u with
  | nil =>
    obtain ⟨rfl,_⟩ := hp
    constructor
    · intro h
      have hl := h.length_le
      simp at hl
      have he := h.eq_of_length_eq (by simpa using hl)
      subst u
      exact ⟨Finset.univ, by simp [IsReducedWordFor, selectedWord]⟩
    · rintro ⟨S,hs⟩
      have he : selectedWord ([] : List (Fin (n-1))) S = [] := rfl
      rw [he] at hs
      exact hs.1 ▸ Bruhat.refl _
  | cons i l ih =>
    obtain ⟨hr,hlen⟩ := (left_reduced_iff ..).mp hp
    let q := adjSwap i * p
    have H : adjSwap i * q = p := by simp [q, ← mul_assoc]
    have hne : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by simp [adjacentPositions, Fin.ext_iff]
    have hq : q⁻¹ (adjacentPositions i).1 < q⁻¹ (adjacentPositions i).2 := by
      by_contra! h
      have hd := inversionLength_left_adjSwap_down q i (lt_of_le_of_ne h (q⁻¹.injective.ne hne.symm))
      rw [H] at hd
      change inversionLength p = inversionLength q + 1 at hlen
      omega
    rw [← H, left_lift i hq, selected_reduced_cons_iff, ih hr, ih hr]

theorem left_adjSwap_cases (i : Fin (n-1)) (v : Perm n) :
    (v⁻¹ (adjacentPositions i).1 < v⁻¹ (adjacentPositions i).2 ∧
      inversionLength (adjSwap i * v) = inversionLength v + 1) ∨
    (v⁻¹ (adjacentPositions i).2 < v⁻¹ (adjacentPositions i).1 ∧
      inversionLength (adjSwap i * v) + 1 = inversionLength v) := by
  have hn : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by simp [adjacentPositions, Fin.ext_iff]
  rcases lt_or_gt_of_ne (v⁻¹.injective.ne hn) with h | h
  · exact Or.inl ⟨h,inversionLength_left_adjSwap_up _ _ h⟩
  · exact Or.inr ⟨h,inversionLength_left_adjSwap_down _ _ h⟩

@[simp] theorem adjSwap_mul_cancel (i : Fin (n-1)) (v : Perm n) : adjSwap i * (adjSwap i * v) = v := by
  rw [← mul_assoc, adjSwap_mul_self, one_mul]

theorem bruhatCover_mixed {i : Fin (n-1)} {v z : Perm n} (hc : BruhatCover v z)
    (hv : inversionLength (adjSwap i * v) = inversionLength v + 1)
    (hz : inversionLength (adjSwap i * z) + 1 = inversionLength z) : z = adjSwap i * v := by
  have h := (Relation.ReflTransGen.single hc : Bruhat v z)
  have hlo : (adjSwap i * z)⁻¹ (adjacentPositions i).1 < (adjSwap i * z)⁻¹ (adjacentPositions i).2 := by
    rcases left_adjSwap_cases i (adjSwap i * z) with hh | hh
    · exact hh.1
    · simp only [adjSwap_mul_cancel] at hh
      omega
  have H := (left_lift (u := v) i hlo).mp (by rw [adjSwap_mul_cancel]; exact h)
  rcases H with H | ⟨_,H⟩
  · obtain ⟨_,_,_,_,hr⟩ := hc
    have he := H.eq_of_length_eq (by omega)
    rw [he, adjSwap_mul_cancel]
  · omega

noncomputable def coverCoeff (v z : Perm n) : Coeff n := MvPolynomial.C (coverWeight v z)

@[simp] theorem coverWeight_zero {v z : Perm n} (h : ¬ BruhatCover v z) : coverWeight v z = 0 := by
  simp [coverWeight, h]

theorem coverWeight_left {i : Fin (n-1)} {v z : Perm n}
    (hv : inversionLength v = inversionLength (adjSwap i * v) + 1)
    (hz : inversionLength z = inversionLength (adjSwap i * z) + 1) :
    coverWeight v z = coverWeight (adjSwap i * v) (adjSwap i * z) := by
  by_cases hc : BruhatCover v z
  · obtain ⟨a,b,hab,he,hl⟩ := hc
    rw [coverWeight_eq hab he hl, coverWeight_eq hab (show adjSwap i * z = (adjSwap i * v) * Equiv.swap a b by rw [he, mul_assoc]) (by omega)]
  · have hn : ¬ BruhatCover (adjSwap i * v) (adjSwap i * z) := by
      rintro ⟨a,b,hab,he,hl⟩
      exact hc ⟨a,b,hab,by simpa only [mul_assoc, adjSwap_mul_cancel] using congrArg (adjSwap i * ·) he, by omega⟩
    simp [hc,hn]

theorem left_swap_right (v : Perm n) (i : Fin (n-1)) :
    adjSwap i * v = v * Equiv.swap (v⁻¹ (adjacentPositions i).1) (v⁻¹ (adjacentPositions i).2) := by
  rw [Equiv.mul_swap_eq_swap_mul]
  simp [adjSwap]

theorem leftCover.toBruhatCover {v z : Perm n} (hc : leftCover v z) : BruhatCover v z := by
  obtain ⟨i,rfl,hl⟩ := hc
  rcases left_adjSwap_cases i v with h | h
  · exact ⟨_,_,h.1,left_swap_right v i,hl⟩
  · omega

theorem leftCover.toSuffix {v z : Perm n} (hc : leftCover v z) : Suffix v z := by
  obtain ⟨i,rfl,hl⟩ := hc
  have ha : (adjacentPositions i).1 < (adjacentPositions i).2 := by simp [adjacentPositions, Fin.lt_def]
  have hs := inversionLength_right_adjSwap_up (1 : Perm n) i (by simpa using ha)
  exact ⟨adjSwap i,rfl,by simpa [hl, Nat.add_comm] using congrArg (· + inversionLength v) (show inversionLength (adjSwap i) = 1 by simpa using hs)⟩

theorem Suffix.bruhat {b u : Perm n} (h : Suffix b u) : Bruhat b u :=
  h.induction (Bruhat.refl b) fun hc hx => Bruhat.trans hx (Relation.ReflTransGen.single hc.toBruhatCover)

theorem maximal_length_of_no_ascent (u : Perm n)
    (hu : ¬ ∃ i : Fin (n-1), inversionLength (adjSwap i * u) = inversionLength u + 1) :
    inversionLength u = n * (n-1) / 2 := by
  have ha : StrictAnti (u⁻¹ : Perm n) := by
    cases n with
    | zero => intro i; exact i.elim0
    | succ k =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      rcases left_adjSwap_cases (n := k+1) i u with h | h
      · exact (hu ⟨i,h.2⟩).elim
      · exact h.1
  have he : inversions u⁻¹ = Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2) := by
    ext x
    simp only [mem_inversions, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun h => ha h
  rw [← inversionLength_inv u, inversionLength_eq_card, he,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

end OMA.S_arxiv_2608_17378
