import SchubertAlg.Localization

namespace OMA.S_arxiv_2608_17378

variable {n : ℕ}

namespace PhaseTwo

theorem single_to_double {n} {u v w : Perm n} (hs : singleSupport u v w) :
    doubleSupport u v w := by
  obtain ⟨c, hc, h⟩ := hs
  refine ⟨c, hc, ?_⟩
  intro hz
  exact h (by simp [hz])

theorem double_swap {n} {u v w : Perm n} (h : doubleSupport u v w) :
    doubleSupport v u w := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨c, fun p word hr => (mul_comm _ _).trans (hc p word hr), hn⟩

theorem single_swap {n} {u v w : Perm n} (h : singleSupport u v w) :
    singleSupport v u w := by
  obtain ⟨c, hc, hn⟩ := h
  exact ⟨c, fun p word hr => (mul_comm _ _).trans (hc p word hr), hn⟩

/-- Equality in the dimension bound transfers both up and down a sweep. -/
theorem up_tight {kb ku lb lu lv lw : ℕ} (ht : kb + lw = lb + lv)
    (hlen : lu = lb + 1) (hs : ku ≤ kb + 1) (hbound : lu + lv ≤ ku + lw) :
    ku + lw = lu + lv := by omega

theorem down_tight {kb ku lb lu lv lw : ℕ} (ht : ku + lw = lu + lv)
    (hlen : lu = lb + 1) (hs : ku = kb + 1) : kb + lw = lb + lv := by omega

abbrev Suffix {n} (b u : Perm n) := OMA.S_arxiv_2608_17378.Suffix b u

theorem suffix_refl {n} (u : Perm n) : Suffix u u :=
  OMA.S_arxiv_2608_17378.Suffix.refl u

/-- Strip a letter until the image fills the group. The induction parameter
is the codimension of the image. -/
theorem ordinary_suffix {n} (v w : Perm n) (k : Perm n → ℕ)
    (trans : ∀ {a b c : Perm n}, Suffix a b → Suffix b c → Suffix a c)
    (atZero : ∀ {u}, doubleSupport u v w → k u = 0 → singleSupport u v w)
    (shrink : ∀ {u}, doubleSupport u v w → k u ≠ 0 →
      ∃ b, Suffix b u ∧ doubleSupport b v w ∧ k b < k u)
    {u} (h : doubleSupport u v w) :
    ∃ b, Suffix b u ∧ singleSupport b v w := by
  by_cases hz : k u = 0
  · exact ⟨u, suffix_refl _, atZero h hz⟩
  · obtain ⟨b, hb, hd, hk⟩ := shrink h hz
    obtain ⟨a, ha, hs⟩ := ordinary_suffix v w k trans atZero shrink hd
    exact ⟨a, trans ha hb, hs⟩
termination_by k u

theorem assemble {n} (below : Perm n → Perm n → Prop)
    (ordinary_bound : ∀ {u v w}, singleSupport u v w → below u w)
    (up : ∀ {b u v w}, Suffix b u → below u w →
      doubleSupport b v w → doubleSupport u v w)
    (down : ∀ {u v w : Perm n}, doubleSupport u v w →
      ∃ b, Suffix b u ∧ singleSupport b v w)
    (u v w : Perm n) :
    doubleSupport u v w ↔
      ∃ a b c d : Perm n,
        IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w := by
  constructor
  · intro h
    obtain ⟨b, ⟨a, ha⟩, hb⟩ := down h
    obtain ⟨d, ⟨c, hc⟩, hd⟩ := down (double_swap h)
    exact ⟨a, b, c, d, ha, hc, single_swap hd, hb⟩
  · rintro ⟨a, b, c, d, ha, _, hd, hb⟩
    exact up ⟨a, ha⟩ (ordinary_bound hd) (single_to_double hb)

/-- Numerical data for the ample-divisor recurrence on a finite graded order. -/
structure CoverData (W : Type*) where
  rank : W → ℕ
  bound : ℕ
  rank_le : ∀ w, rank w ≤ bound
  below : W → W → Prop
  higher : W → Finset W
  lower : W → Finset W
  rise : ∀ {w z}, z ∈ higher w → rank w < rank z
  fall : ∀ {w z}, z ∈ lower w → rank z < rank w
  h : W → W → ℚ
  H : W → ℚ
  separated : ∀ {v w}, below v w → v ≠ w → H w ≠ H v
  top : W → ℚ

structure DivisorTable {W : Type*} (d : CoverData W) (f : W → W → W → ℚ) : Prop where
  outside : ∀ {u v w}, ¬(d.below u w ∧ d.below v w) → f u v w = 0
  swap : ∀ u v w, f u v w = f v u w
  diagonal : ∀ w, f w w w = d.top w
  step : ∀ {u v w}, d.below u w → d.below v w → v ≠ w →
    (d.H w - d.H v) * f u v w =
      (∑ z ∈ d.higher v, d.h v z * f u z w) -
        ∑ z ∈ d.lower w, d.h z w * f u v z

theorem divisor_table_unique {W : Type*} [DecidableEq W] (d : CoverData W)
    {f g : W → W → W → ℚ} (hf : DivisorTable d f) (hg : DivisorTable d g)
    (u v w : W) : f u v w = g u v w := by
  classical
  by_cases inside : d.below u w ∧ d.below v w
  · by_cases hv : v = w
    · subst v
      by_cases hu : u = w
      · subst u
        rw [hf.diagonal, hg.diagonal]
      · rw [hf.swap u w w, hg.swap u w w]
        exact divisor_table_unique d hf hg w u w
    · have hhi : (∑ z ∈ d.higher v, d.h v z * f u z w) =
          ∑ z ∈ d.higher v, d.h v z * g u z w := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [divisor_table_unique d hf hg u z w]
      have hlo : (∑ z ∈ d.lower w, d.h z w * f u v z) =
          ∑ z ∈ d.lower w, d.h z w * g u v z := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [divisor_table_unique d hf hg u v z]
      apply mul_left_cancel₀ (sub_ne_zero.mpr (d.separated inside.2 hv))
      rw [hf.step inside.1 inside.2 hv, hg.step inside.1 inside.2 hv, hhi, hlo]
  · rw [hf.outside inside, hg.outside inside]
termination_by (d.rank w, (if u = w then 0 else 1 : ℕ), d.bound - d.rank v)
decreasing_by
  all_goals simp_wf
  · simp [hu]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by decide))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by have := d.rise hz; have := d.rank_le z; omega))
  · exact Prod.Lex.left _ _ (d.fall hz)

end PhaseTwo

open MvPolynomial in
private theorem eq_zero_of_eval_above {n : ℕ} (P : Coeff n) (b : ℤ)
    (h : ∀ f : Fin n → ℤ, StrictMono f → (∀ i, b < f i) →
      eval (fun i => (f i : ℚ)) P = 0) : P = 0 := by
  induction n generalizing b with
  | zero =>
    apply (isEmptyRingEquiv ℚ (Fin 0)).injective
    have e := h 0 (fun i => i.elim0) (fun i => i.elim0)
    simpa [isEmptyRingEquiv, constantCoeff, MvPolynomial.coeff, MvPolynomial.eval] using e
  | succ n ih =>
    apply (finSuccEquiv ℚ n).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    let g : ℤ → MvPolynomial (Fin n) ℚ := fun k => C (k : ℚ)
    have hg : Function.Injective g := fun _ _ hxy => Int.cast_injective (α := ℚ) (C_injective (Fin n) ℚ hxy)
    apply ((Set.Ioi_infinite b).image hg.injOn).mono
    rintro _ ⟨k, hk, rfl⟩
    apply ih _ k
    intro f hf hf'
    rw [eval_polynomial_eval_finSuccEquiv]
    let t := Fin.cons (α := fun _ => ℤ) k f
    have ht : StrictMono t := Fin.strictMono_cons.mpr ⟨hf', hf⟩
    convert h t ht (fun i => Fin.cases hk (fun j => lt_trans hk (hf' j)) i) using 2
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [g, t]

theorem eq_zero_of_eval_strictMono_int {n : ℕ} (P : Coeff n)
    (h : ∀ f : Fin n → ℤ, StrictMono f → MvPolynomial.eval (fun i => (f i : ℚ)) P = 0) :
    P = 0 := eq_zero_of_eval_above P 0 fun f hf _ => h f hf

theorem chevalley_of_deletion (H : Perm n → Coeff n) (A : Perm n → Perm n → Coeff n)
    (C : Perm n → Perm n → Perm n → Coeff n) (hC : ∀ u v, IsProductExpansion u v (C u v))
    (hD : ∀ p word, IsReducedWordFor word p → ∀ v,
      H p * localization v word = H v * localization v word + ∑ z, A v z * localization z word)
    (u v w : Perm n) :
    (H w - H v) * C u v w = (∑ z, A v z * C u z w) - ∑ z, A z w * C u v z := by
  classical
  let L := fun x => H x * C u v x + ∑ z, C u v z * A z x
  let R := fun x => H v * C u v x + ∑ z, A v z * C u z x
  have E : L = R := by
    apply localization_sums_injective
    intro p word hp
    let B := fun w => localization w word
    have prodC (i j : Perm n) : B i * B j = ∑ z, C i j z * B z := hC i j p word hp
    have act (i : Perm n) : H p * B i = H i * B i + ∑ z, A i z * B z := hD p word hp i
    change ∑ x, L x * B x = ∑ x, R x * B x
    calc
      _ = ∑ x, C u v x * (H x * B x + ∑ z, A x z * B z) := by
        simp only [L, add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun x z => C u v z * A z x * B x)]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intros
          ring
        · apply Finset.sum_congr rfl
          intros
          apply Finset.sum_congr rfl
          intros
          ring
      _ = H p * (B u * B v) := by
        simp only [← act, prodC u v, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = B u * (H v * B v + ∑ z, A v z * B z) := by rw [← act]; ring
      _ = _ := by
        simp only [R, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun x z => A v z * C u z x * B x)]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← prodC]
        apply congrArg₂ (· + ·)
        · ring
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
  have hw := congrFun E w
  dsimp [L,R] at hw
  simp_rw [mul_comm (C u v _) (A _ w)] at hw
  linear_combination hw

open PhaseTwo

private theorem H_eval_rise (t : Fin n → ℚ) (ht : StrictMono t) {v z : Perm n} (hc : BruhatCover v z) :
    MvPolynomial.eval t (H_poly v) < MvPolynomial.eval t (H_poly z) := by
  obtain ⟨a,b,hab,rfl,hl⟩ := hc
  have hh := congrArg (MvPolynomial.eval t) (H_poly_swap_sub v hab)
  simp only [map_sub, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hh
  have h1 : (a.val : ℚ) < b.val := by exact_mod_cast hab
  have h2 := ht (BruhatCover.ascending hab rfl hl)
  linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

private theorem H_eval_monotone (t : Fin n → ℚ) (ht : StrictMono t) {v w : Perm n} (h : Bruhat v w) :
    v = w ∨ MvPolynomial.eval t (H_poly v) < MvPolynomial.eval t (H_poly w) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h hc ih =>
    have hh := H_eval_rise t ht hc
    exact Or.inr (ih.elim (fun e => e ▸ hh) (fun hi => hi.trans hh))

noncomputable def schubertCoverData (t : Fin n → ℚ) (ht : StrictMono t) : CoverData (Perm n) where
  rank := inversionLength
  bound := n * (n - 1) / 2
  rank_le := inversionLength_le_bound
  below := Bruhat
  higher := higherCovers
  lower := lowerCovers
  rise := by
    classical
    intro w z hz
    obtain ⟨_,_,_,_,hl⟩ := (Finset.mem_filter.mp hz).2
    omega
  fall := by
    classical
    intro w z hz
    obtain ⟨_,_,_,_,hl⟩ := (Finset.mem_filter.mp hz).2
    omega
  h := coverWeight
  H := fun w => MvPolynomial.eval t (H_poly w)
  separated := fun hw hn => ((H_eval_monotone t ht hw).resolve_left hn).ne'
  top := fun w => MvPolynomial.eval t (locVal w w)


private theorem sum_higherCovers (v : Perm n) (F : Perm n → Coeff n) :
    (∑ z ∈ higherCovers v, coverWeight v z • F z) = ∑ z, coverCoeff v z * F z := by
  classical
  unfold higherCovers
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : BruhatCover v z <;> simp [h,coverCoeff,Algebra.smul_def]

private theorem sum_lowerCovers (w : Perm n) (F : Perm n → Coeff n) :
    (∑ z ∈ lowerCovers w, coverWeight z w • F z) = ∑ z, coverCoeff z w * F z := by
  classical
  unfold lowerCovers
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : BruhatCover z w <;> simp [h,coverCoeff,Algebra.smul_def]

theorem deletion_identity (p v : Perm n) :
    (H_poly p - H_poly v) * locVal v p = ∑ z ∈ higherCovers v, coverWeight v z • locVal z p := by
  obtain ⟨l,hl⟩ := exists_reducedWord p
  have H := deletion_word l v
  simpa only [hl.1,raiseOp,locVal_eq hl,sum_higherCovers] using H

theorem chevalley_recurrence (u v w : Perm n) :
    (H_poly w - H_poly v) * structCoeff u v w =
      (∑ z ∈ higherCovers v, coverWeight v z • structCoeff u z w) -
        ∑ z ∈ lowerCovers w, coverWeight z w • structCoeff u v z := by
  rw [sum_higherCovers, sum_lowerCovers]
  apply chevalley_of_deletion H_poly coverCoeff structCoeff structCoeff_spec _ u v w
  intro p l hl x
  have hh := deletion_word l x
  rw [hl.1,sub_mul] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem structCoeff_divisorTable (t : Fin n → ℚ) (ht : StrictMono t) :
    DivisorTable (schubertCoverData t ht) (fun u v w => MvPolynomial.eval t (structCoeff u v w)) where
  outside := by
    intro u v w h
    simp [structCoeff_eq_zero_of_not_bruhat h]
  swap := fun u v w => congrArg (MvPolynomial.eval t) (structCoeff_comm u v w)
  diagonal := fun w => congrArg (MvPolynomial.eval t) (structCoeff_diag_self w)
  step := by
    intro u v w _ _ _
    have hh := congrArg (MvPolynomial.eval t) (chevalley_recurrence u v w)
    simpa only [schubertCoverData, map_mul,map_sub,map_sum,Algebra.smul_def,MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C] using hh

theorem structCoeff_eval_eq (t : Fin n → ℚ) (ht : StrictMono t)
    {M : Perm n → Perm n → Perm n → ℚ} (hM : DivisorTable (schubertCoverData t ht) M)
    (u v w : Perm n) : MvPolynomial.eval t (structCoeff u v w) = M u v w :=
  divisor_table_unique _ (structCoeff_divisorTable t ht) hM u v w

private theorem strictMono_rat_of_int {f : Fin n → ℤ} (hf : StrictMono f) :
    StrictMono (fun i => (f i : ℚ)) := by
  intro i j h
  exact Int.cast_lt.mpr (hf h)

theorem master_bridge (u v w : Perm n) (predicate : Prop)
    (M : (Fin n → ℤ) → Perm n → Perm n → Perm n → ℚ)
    (hM : ∀ (f : Fin n → ℤ) (hf : StrictMono f),
      DivisorTable (schubertCoverData (fun i => (f i : ℚ)) (strictMono_rat_of_int hf)) (M f))
    (hpos : ∀ f : Fin n → ℤ, StrictMono f → predicate → 0 < M f u v w)
    (hzero : ∀ f : Fin n → ℤ, StrictMono f → ¬predicate → M f u v w = 0) :
    doubleSupport u v w ↔ predicate := by
  rw [doubleSupport_iff]
  have he (f : Fin n → ℤ) (hf : StrictMono f) :=
    structCoeff_eval_eq _ (strictMono_rat_of_int hf) (hM f hf) u v w
  constructor
  · intro hn
    by_contra hp
    exact hn (eq_zero_of_eval_strictMono_int _ (fun f hf => (he f hf).trans (hzero f hf hp)))
  · intro hp hz
    let f := fun i : Fin n => (i.val : ℤ)
    have hf : StrictMono f := fun _ _ h => Int.ofNat_lt.mpr h
    have hh := he f hf
    rw [hz, map_zero] at hh
    exact (hpos f hf hp).ne hh

end OMA.S_arxiv_2608_17378
