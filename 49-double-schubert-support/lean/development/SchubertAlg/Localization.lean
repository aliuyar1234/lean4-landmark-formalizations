import SchubertAlg.Words

namespace OMA.S_arxiv_2608_17378

variable {n : ℕ}

theorem selectedWord_eq_map (word : List (Fin (n - 1))) (S : Finset (Fin word.length)) :
    selectedWord word S =
      ((List.finRange word.length).filter (fun j => decide (j ∈ S))).map word.get := by
  unfold selectedWord
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  change List.filterMap _ (List.finRange word.length) = _
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi, Option.guard]

@[simp] theorem selectedWord_length (word : List (Fin (n - 1))) (S : Finset (Fin word.length)) :
    (selectedWord word S).length = S.card := by
  rw [selectedWord_eq_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
  simp

@[simp] theorem selectedWord_univ (word : List (Fin (n - 1))) :
    selectedWord word Finset.univ = word := by
  simp only [selectedWord, Finset.mem_univ, if_true]
  change List.filterMap (some ∘ word.get) _ = _
  rw [List.filterMap_eq_map, List.map_ofFn]
  exact List.ofFn_get _

theorem rootWeight_ne_zero (word : List (Fin (n - 1))) (j : Fin word.length) :
    rootWeight word j ≠ 0 := by
  apply sub_ne_zero.mpr
  apply MvPolynomial.X_injective.ne
  apply (wordProduct (word.take j.val)).injective.ne
  simp [Fin.ext_iff]

theorem rootWeight_isHomogeneous (word : List (Fin (n - 1))) (j : Fin word.length) :
    (rootWeight word j).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)

theorem localization_isHomogeneous (w : Perm n) (word : List (Fin (n - 1))) :
    (localization w word).IsHomogeneous (inversionLength w) := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro S _
  split_ifs with h
  · rw [← h.2, selectedWord_length]
    simpa using MvPolynomial.IsHomogeneous.prod S _ (fun _ => 1) (fun j _ => rootWeight_isHomogeneous word j)
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem full_of_reduced_length {word : List (Fin (n - 1))} {S : Finset (Fin word.length)}
    {w : Perm n} (hr : IsReducedWordFor (selectedWord word S) w)
    (hle : word.length ≤ inversionLength w) : S = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hc := S.card_le_univ
  have hl := hr.2
  simp only [Fintype.card_fin, selectedWord_length] at *
  omega

theorem localization_eq_zero_of_length {p w : Perm n} {word : List (Fin (n - 1))}
    (hp : IsReducedWordFor word p) (hwp : w ≠ p) (hle : inversionLength p ≤ inversionLength w) :
    localization w word = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with h
  · have hs := full_of_reduced_length h (hp.2 ▸ hle)
    subst S
    rw [selectedWord_univ] at h
    exact (hwp (h.1.symm.trans hp.1)).elim
  · rfl

theorem localization_diag_word {p : Perm n} {word : List (Fin (n - 1))}
    (hp : IsReducedWordFor word p) : localization p word = ∏ j, rootWeight word j := by
  classical
  unfold localization
  rw [Finset.sum_eq_single Finset.univ]
  · simp [hp]
  · intro S _ hs
    split_ifs with h
    · exact (hs (full_of_reduced_length h hp.2.le)).elim
    · rfl
  · simp

theorem localization_diag_ne_zero {p : Perm n} {word : List (Fin (n - 1))}
    (hp : IsReducedWordFor word p) : localization p word ≠ 0 := by
  rw [localization_diag_word hp]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => rootWeight_ne_zero word j

noncomputable def locVal (w p : Perm n) : Coeff n :=
  localization w (exists_reducedWord p).choose

theorem localization_sums_injective {c d : Perm n → Coeff n}
    (h : ∀ p : Perm n, ∀ word, IsReducedWordFor word p →
      ∑ w, c w * localization w word = ∑ w, d w * localization w word) : c = d := by
  classical
  funext p
  induction k : inversionLength p using Nat.strong_induction_on generalizing p with
  | h k ih =>
    obtain ⟨word, hp⟩ := exists_reducedWord p
    have H := h p word hp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at H
    have he : (∑ w ∈ Finset.univ.erase p, c w * localization w word) =
        ∑ w ∈ Finset.univ.erase p, d w * localization w word := by
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hl : inversionLength w < inversionLength p
      · rw [ih _ (by omega) w rfl]
      · simp [localization_eq_zero_of_length hp (Finset.ne_of_mem_erase hw) (by omega : inversionLength p ≤ inversionLength w)]
    exact mul_right_cancel₀ (localization_diag_ne_zero hp) (by simpa only [he, add_right_inj] using H)

theorem expansion_eq {u v : Perm n} {c d : Perm n → Coeff n}
    (hc : IsProductExpansion u v c) (hd : IsProductExpansion u v d) : c = d :=
  localization_sums_injective fun p l h => (hc p l h).symm.trans (hd p l h)

section
open MvPolynomial

private noncomputable def coefficientPart (d k : ℕ) (P : Coeff n) : Coeff n :=
  if k ≤ d then homogeneousComponent (d - k) P else 0

private theorem component_mul_homogeneous (d k : ℕ) (P Q : Coeff n) (hQ : Q.IsHomogeneous k) :
    homogeneousComponent d (P * Q) = coefficientPart d k P * Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    have he := isHomogeneous_monomial (σ := Fin n) r (rfl : e.degree = e.degree)
    simp only [coefficientPart, homogeneousComponent_of_mem (he.mul hQ), homogeneousComponent_of_mem he]
    split_ifs <;> first | rfl | omega
  | add P R ih jh =>
    simp only [add_mul, map_add, ih, jh, coefficientPart]
    split_ifs <;> simp [add_mul]

theorem IsProductExpansion.eq_coefficientPart {u v : Perm n} {c : Perm n → Coeff n}
    (hc : IsProductExpansion u v c) (w : Perm n) :
    c w = (if inversionLength w ≤ inversionLength u + inversionLength v then
      homogeneousComponent (inversionLength u + inversionLength v - inversionLength w) (c w) else 0) := by
  let d := inversionLength u + inversionLength v
  have hd : IsProductExpansion u v (fun z => coefficientPart d (inversionLength z) (c z)) := by
    intro p word hp
    have H := congrArg (homogeneousComponent d (σ := Fin n) (R := ℚ)) (hc p word hp)
    rw [homogeneousComponent_eq_self ((localization_isHomogeneous _ _).mul
      (localization_isHomogeneous _ _)), map_sum] at H
    simpa only [fun z => component_mul_homogeneous d _ (c z) _ (localization_isHomogeneous z word)] using H
  exact congrFun (expansion_eq hc hd) w

theorem IsProductExpansion.coeff_isHomogeneous {u v : Perm n} {c : Perm n → Coeff n}
    (hc : IsProductExpansion u v c) (w : Perm n) :
    (c w).IsHomogeneous (inversionLength u + inversionLength v - inversionLength w) := by
  conv_lhs => rw [hc.eq_coefficientPart w]
  split_ifs
  · exact homogeneousComponent_isHomogeneous _ _
  · exact isHomogeneous_zero _ _ _

theorem IsProductExpansion.zero_of_length_lt {u v w : Perm n} {c : Perm n → Coeff n}
    (hc : IsProductExpansion u v c) (hl : inversionLength u + inversionLength v < inversionLength w) :
    c w = 0 := by
  simpa only [if_neg (Nat.not_le.mpr hl)] using hc.eq_coefficientPart w

theorem singleSupport_iff_double_and_length (u v w : Perm n) :
    singleSupport u v w ↔ doubleSupport u v w ∧ inversionLength u + inversionLength v = inversionLength w := by
  constructor
  · rintro ⟨c, hc, h⟩
    have hn : c w ≠ 0 := fun e => h (by simp [e])
    have hle : inversionLength w ≤ inversionLength u + inversionLength v := by
      by_contra! hlt
      exact hn (hc.zero_of_length_lt hlt)
    have hzero := hc.coeff_isHomogeneous w (d := 0) (by simpa only [← constantCoeff_eq] using h)
    simp at hzero
    exact ⟨⟨c, hc, hn⟩, by omega⟩
  · rintro ⟨⟨c, hc, hn⟩, hl⟩
    refine ⟨c, hc, fun h => hn ?_⟩
    have he := hc.eq_coefficientPart w
    simpa only [hl, le_refl, if_true, Nat.sub_self, homogeneousComponent_zero, ← constantCoeff_eq,
      h, map_zero] using he
end

theorem roots_prod_eq_inversions {p : Perm n} {word : List (Fin (n - 1))}
    (hp : IsReducedWordFor word p) :
    (∏ j, rootWeight word j) = ∏ x ∈ inversions p⁻¹, (MvPolynomial.X x.2 - MvPolynomial.X x.1) := by
  induction word using List.reverseRecOn generalizing p with
  | nil =>
    obtain ⟨rfl,_⟩ := hp
    have he : inversions (1 : Perm n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hl,hr⟩ := (mem_inversions _ _).mp hx
      exact hl.not_gt hr
    simp [he]
  | append_singleton l i ih =>
    let q := wordProduct l
    let a := (adjacentPositions i).1
    let b := (adjacentPositions i).2
    have hab : a < b := by simp [a,b,adjacentPositions,Fin.lt_def]
    have heq : p = q * adjSwap i := by simpa [q] using hp.1.symm
    have hlen : l.length + 1 = inversionLength (q * adjSwap i) := by simpa [heq] using hp.2
    have hle : inversionLength q ≤ l.length := inversionLength_wordProduct_le l
    have hup : q a < q b := by
      by_contra! h
      have hh := inversionLength_right_adjSwap_down q i (lt_of_le_of_ne h (q.injective.ne hab.ne.symm))
      omega
    have hlen' := inversionLength_right_adjSwap_up q i hup
    have hq : IsReducedWordFor l q := ⟨rfl, by omega⟩
    have hs := inversions_left_adjSwap_up q⁻¹ i (by simpa using hup)
    rw [heq, mul_inv_rev, adjSwap_inv]
    simp only [inv_inv] at hs
    rw [hs, Finset.prod_insert (by simp; exact fun _ => hab.le)]
    let E : Fin (l.length+1) ≃ Fin (l ++ [i]).length := finCongr (by simp)
    rw [← Equiv.prod_comp E (rootWeight (l ++ [i]))]
    have hj (j : Fin l.length) :
        rootWeight (l ++ [i]) (E j.castSucc) = rootWeight l j := by
      simp only [rootWeight, List.get_eq_getElem, Fin.val_castSucc, E, finCongr_apply, Fin.val_cast]
      rw [List.take_append_of_le_length j.isLt.le, List.getElem_append_left j.isLt]
    have hi : rootWeight (l ++ [i]) (E (Fin.last l.length)) =
        MvPolynomial.X (q b) - MvPolynomial.X (q a) := by
      simp [rootWeight, E, q, a, b, List.get_eq_getElem]
    rw [Fin.prod_univ_castSucc, hi, Finset.prod_congr rfl (fun j _ => hj j), ih hq, mul_comm]

theorem roots_prod_eq_position_inversions {p : Perm n} {word : List (Fin (n - 1))}
    (hp : IsReducedWordFor word p) : (∏ j, rootWeight word j) =
    ∏ x ∈ inversions p, (MvPolynomial.X (p x.1) - MvPolynomial.X (p x.2)) := by
  rw [roots_prod_eq_inversions hp]
  apply Finset.prod_bij' (fun x _ => (p⁻¹ x.2,p⁻¹ x.1)) (fun x _ => (p x.2,p x.1))
  all_goals simp [and_comm]

noncomputable def H_poly (p : Perm n) : Coeff n :=
  ∑ j : Fin n, ((n - 1 - j.val : ℕ) : ℚ) • MvPolynomial.X (p j)

theorem H_poly_swap_sub (p : Perm n) {a b : Fin n} (hab : a < b) :
    H_poly (p * Equiv.swap a b) - H_poly p =
      ((b.val : ℚ) - a.val) • (MvPolynomial.X (p b) - MvPolynomial.X (p a)) := by
  let c := fun j : Fin n => ((n - 1 - j.val : ℕ) : ℚ)
  let d : Fin n → Coeff n := fun j => c j • MvPolynomial.X ((p * Equiv.swap a b) j) - c j • MvPolynomial.X (p j)
  unfold H_poly
  rw [← Finset.sum_sub_distrib]
  change ∑ j, d j = _
  rw [← Finset.sum_erase_add _ d (Finset.mem_univ a),
      ← Finset.sum_erase_add _ d (show b ∈ Finset.univ.erase a by simp [hab.ne.symm])]
  have h0 : ∑ j ∈ (Finset.univ.erase a).erase b, d j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have H : j ≠ b ∧ j ≠ a := by simpa using hj
    simp [d, Equiv.swap_apply_of_ne_of_ne H.2 H.1]
  have hc : c a - c b = (b.val : ℚ) - a.val := by
    have ha := a.isLt
    have hb := b.isLt
    unfold c
    push_cast [Nat.cast_sub (show a.val ≤ n - 1 by omega), Nat.cast_sub (show b.val ≤ n - 1 by omega)]
    ring
  rw [h0, zero_add, ← hc]
  simp only [d, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left, sub_smul, smul_sub]
  abel

private theorem sum_subsets_succ {m : ℕ} {R : Type*} [AddCommMonoid R] (f : Finset (Fin (m+1)) → R) :
    (∑ S ∈ Finset.univ.powerset, f S) =
      (∑ S ∈ Finset.univ.powerset, f (S.map (Fin.succEmb m))) +
      ∑ S ∈ Finset.univ.powerset, f (insert 0 (S.map (Fin.succEmb m))) := by
  classical
  have he : (Finset.univ : Finset (Fin (m+1))) = insert 0 (Finset.univ.map (Fin.succEmb m)) := by
    ext x
    induction x using Fin.cases <;> simp
  rw [he, Finset.sum_powerset_insert (by simp)]
  have sumMap (g : Finset (Fin (m+1)) → R) :
      ∑ S ∈ (Finset.univ.map (Fin.succEmb m)).powerset, g S =
        ∑ S ∈ Finset.univ.powerset, g (S.map (Fin.succEmb m)) := by
    simp only [Finset.map_eq_image, Finset.powerset_image]
    rw [Finset.sum_image]
    apply Set.injOn_of_injective
    exact Finset.image_injective (Fin.succ_injective m)
  exact congrArg₂ (· + ·) (sumMap f) (sumMap (fun S => f (insert 0 S)))

noncomputable def simpleRoot (i : Fin (n-1)) : Coeff n :=
  MvPolynomial.X (adjacentPositions i).2 - MvPolynomial.X (adjacentPositions i).1

private theorem rootWeight_cons_zero (i : Fin (n-1)) (l : List (Fin (n-1))) :
    rootWeight (i :: l) 0 = simpleRoot i := by simp [simpleRoot,rootWeight]

private theorem rootWeight_cons_succ (i : Fin (n-1)) (l : List (Fin (n-1))) (j : Fin l.length) :
    rootWeight (i :: l) j.succ = MvPolynomial.rename (adjSwap i) (rootWeight l j) := by
  simp [rootWeight,List.get_eq_getElem,Equiv.Perm.mul_apply]

theorem localization_cons (i : Fin (n-1)) (l : List (Fin (n-1))) (u : Perm n) :
    localization u (i :: l) =
      MvPolynomial.rename (adjSwap i) (localization u l) +
      (if inversionLength u = inversionLength (adjSwap i * u) + 1 then
        simpleRoot i * MvPolynomial.rename (adjSwap i) (localization (adjSwap i * u) l) else 0) := by
  classical
  have hm (S : Finset (Fin l.length)) : tailSelection (S.map (Fin.succEmb _)) = S := by
    ext j
    simp [tailSelection]
  have hi (S : Finset (Fin l.length)) : tailSelection (insert 0 (S.map (Fin.succEmb _))) = S := by
    ext j
    simp [tailSelection]
  unfold localization
  erw [sum_subsets_succ (m := l.length) (fun S => if IsReducedWordFor (selectedWord (i :: l) S) u then ∏ j ∈ S, rootWeight (i :: l) j else 0)]
  simp only [map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S _
    by_cases hr : IsReducedWordFor (selectedWord l S) u <;> simp [hr, selectedWord_cons, hm, Finset.prod_map, rootWeight_cons_succ]
  · split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hr : IsReducedWordFor (selectedWord l S) (adjSwap i * u) <;> simp [hr, selectedWord_cons, hi, left_reduced_iff, h, Finset.prod_map, rootWeight_cons_succ,
        rootWeight_cons_zero]
    · apply Finset.sum_eq_zero
      intro S _
      by_cases hr : IsReducedWordFor (selectedWord l S) (adjSwap i * u) <;> simp [hr, selectedWord_cons, hi, left_reduced_iff, h]

/-- The operator sums over the upper Bruhat covers of its argument. -/
noncomputable def raiseOp (F : Perm n → Coeff n) (v : Perm n) : Coeff n :=
  ∑ z, coverCoeff v z * F z

private noncomputable def simpleOp (i : Fin (n-1)) (F : Perm n → Coeff n) (v : Perm n) : Coeff n :=
  if inversionLength v = inversionLength (adjSwap i * v) + 1 then F (adjSwap i * v) else 0

private theorem commutator_off (i : Fin (n-1)) (v y : Perm n) (hvy : y ≠ v) :
    (if inversionLength (adjSwap i * y) = inversionLength y + 1 then coverCoeff v (adjSwap i * y) else 0) =
    (if inversionLength v = inversionLength (adjSwap i * v) + 1 then coverCoeff (adjSwap i * v) y else 0) := by
  rcases left_adjSwap_cases i v with ⟨_,hv⟩ | ⟨_,hv⟩ <;>
    rcases left_adjSwap_cases i y with ⟨_,hy⟩ | ⟨_,hy⟩
  · have hn : ¬ BruhatCover v (adjSwap i * y) := by
      intro h
      have hh := bruhatCover_mixed h hv (by simp [hy])
      exact hvy (mul_left_cancel hh)
    simp [coverCoeff, hv, hy, hn]
    omega
  · simp [hv, show inversionLength (adjSwap i * y) ≠ inversionLength y + 1 by omega]
    omega
  · have hz : inversionLength (adjSwap i * y) = inversionLength (adjSwap i * (adjSwap i * y)) + 1 := by simpa using hy
    simp [hy, hv.symm, coverCoeff, coverWeight_left hv.symm hz]
  · have hn : ¬ BruhatCover (adjSwap i * v) y := by
      intro hc
      have hh := bruhatCover_mixed hc (by simp [hv]) hy
      exact hvy (by simpa using hh)
    simp [hn, coverCoeff, hv.symm, show inversionLength (adjSwap i * y) ≠ inversionLength y + 1 by omega]

/-- The non-diagonal terms cancel by pairing covers under the simple reflection. -/
private theorem commutator (i : Fin (n-1)) (F : Perm n → Coeff n) (v : Perm n) :
    raiseOp (simpleOp i F) v - simpleOp i (raiseOp F) v =
    ((if inversionLength (adjSwap i * v) = inversionLength v + 1 then coverCoeff v (adjSwap i * v) else 0) -
     (if inversionLength v = inversionLength (adjSwap i * v) + 1 then coverCoeff (adjSwap i * v) v else 0)) * F v := by
  classical
  let A := fun y : Perm n =>
    if inversionLength (adjSwap i * y) = inversionLength y + 1 then coverCoeff v (adjSwap i * y) else 0
  let B := fun y : Perm n =>
    if inversionLength v = inversionLength (adjSwap i * v) + 1 then coverCoeff (adjSwap i * v) y else 0
  have ha : raiseOp (simpleOp i F) v = ∑ y, A y * F y := by
    unfold raiseOp
    apply Fintype.sum_equiv (Equiv.mulLeft (adjSwap i))
    intro y
    simp [A, simpleOp, mul_ite, ite_mul]
  have hb : simpleOp i (raiseOp F) v = ∑ y, B y * F y := by
    unfold simpleOp B raiseOp
    split_ifs <;> simp
  rw [ha,hb,← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · ring
  · intro y _ h
    change A y * F y - B y * F y = 0
    rw [show A y = B y from commutator_off i v y h, sub_self]
  · simp

private theorem H_poly_eval_single (p : Perm n) (x : Fin n) :
    MvPolynomial.eval (fun j => if j = x then (1:ℚ) else 0) (H_poly p) =
      ((n - 1 - (p⁻¹ x).val : ℕ) : ℚ) := by
  classical
  simp only [H_poly, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_ite, mul_one, mul_zero,
    ← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem H_poly_injective : Function.Injective (H_poly (n := n)) := by
  intro p q hh
  apply inv_injective
  apply Equiv.ext
  intro x
  have H := congrArg (MvPolynomial.eval fun j => if j = x then (1:ℚ) else 0) hh
  rw [H_poly_eval_single,H_poly_eval_single] at H
  have he : n - 1 - (p⁻¹ x).val = n - 1 - (q⁻¹ x).val := by exact_mod_cast H
  apply Fin.ext
  have hp := (p⁻¹ x).isLt
  have hq := (q⁻¹ x).isLt
  omega

private theorem H_poly_rename (v : Perm n) (i : Fin (n-1)) :
    MvPolynomial.rename (adjSwap i) (H_poly v) = H_poly (adjSwap i * v) := by
  simp [H_poly,Algebra.smul_def,Equiv.Perm.mul_apply]

private theorem H_poly_comm_diagonal (v : Perm n) (i : Fin (n-1)) :
    H_poly (adjSwap i * v) - H_poly v =
      simpleRoot i *
        ((if inversionLength (adjSwap i * v) = inversionLength v + 1 then coverCoeff v (adjSwap i * v) else 0) -
         (if inversionLength v = inversionLength (adjSwap i * v) + 1 then coverCoeff (adjSwap i * v) v else 0)) := by
  have H (w : Perm n) (h : w⁻¹ (adjacentPositions i).1 < w⁻¹ (adjacentPositions i).2)
      (hl : inversionLength (adjSwap i * w) = inversionLength w + 1) :
      H_poly (adjSwap i * w) - H_poly w = simpleRoot i * coverCoeff w (adjSwap i * w) := by
    rw [coverCoeff, coverWeight_eq h (left_swap_right _ _) hl, left_swap_right, H_poly_swap_sub _ h]
    simp [simpleRoot, Algebra.smul_def, mul_comm]
  rcases left_adjSwap_cases i v with ⟨h,hl⟩ | ⟨h,hl⟩
  · simp only [if_pos hl, if_neg (show inversionLength v ≠ inversionLength (adjSwap i * v) + 1 by omega), sub_zero]
    exact H v h hl
  · have hh := H (adjSwap i * v) (by simpa [mul_inv_rev,adjSwap,Equiv.Perm.mul_apply] using h)
        (by simpa using hl.symm)
    simp only [adjSwap_mul_cancel] at hh
    simp only [if_pos hl.symm, if_neg (show inversionLength (adjSwap i * v) ≠ inversionLength v + 1 by omega), zero_sub]
    linear_combination -hh

theorem localization_nil (v : Perm n) : localization v [] = if v = 1 then 1 else 0 := by
  classical
  by_cases hv : v = 1
  · subst v
    simpa using localization_diag_word (p := (1 : Perm n)) (word := []) ⟨rfl, inversionLength_one.symm⟩
  · simpa [hv] using localization_eq_zero_of_length (word := []) (p := (1 : Perm n)) ⟨rfl,inversionLength_one.symm⟩ hv (by simp)

/-- The cover commutator gives the deletion identity for arbitrary words. -/
theorem deletion_word (word : List (Fin (n-1))) (v : Perm n) :
    (H_poly (wordProduct word) - H_poly v) * localization v word =
    raiseOp (fun z => localization z word) v := by
  classical
  induction word generalizing v with
  | nil =>
    have h0 (p : Perm n) : coverCoeff p 1 = 0 := by
      have hh : ¬ BruhatCover p 1 := by
        rintro ⟨_,_,_,_,hl⟩
        simp at hl
      simp [coverCoeff,hh]
    simp [raiseOp, localization_nil, mul_ite, h0]
    rintro rfl
    simp
  | cons i l ih =>
    let s := adjSwap i
    let F := fun z => MvPolynomial.rename s (localization z l)
    let E := simpleOp i F
    have act (z : Perm n) : localization z (i :: l) = F z + simpleRoot i * E z := by
      simp only [localization_cons, F, E, simpleOp, s, mul_ite, mul_zero]
    have hF (z : Perm n) : raiseOp F z = (H_poly (s * wordProduct l) - H_poly (s * z)) * F z := by
      have hh := congrArg (MvPolynomial.rename (adjSwap i)) (ih z).symm
      simpa only [raiseOp, map_mul, map_sum, coverCoeff, MvPolynomial.rename_C, map_sub, H_poly_rename] using hh
    have hE (z : Perm n) : simpleOp i (raiseOp F) z = (H_poly (s * wordProduct l) - H_poly z) * E z := by
      simp only [simpleOp, E, s, hF]
      split_ifs <;> simp
    have hc := commutator i F v
    have hd := H_poly_comm_diagonal v i
    rw [hE] at hc
    have he : raiseOp (fun z => localization z (i :: l)) v =
        raiseOp F v + simpleRoot i * raiseOp E v := by
      simp only [raiseOp, act, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring
    rw [he, wordProduct_cons, act, hF]
    change (H_poly (s * wordProduct l) - H_poly v) * (F v + simpleRoot i * E v) =
      (H_poly (s * wordProduct l) - H_poly (s * v)) * F v + simpleRoot i * raiseOp E v
    change raiseOp E v - _ = _ at hc
    linear_combination -(simpleRoot i) * hc + F v * hd

theorem localization_word_indep (v : Perm n) {p : Perm n} {l m : List (Fin (n-1))}
    (hl : IsReducedWordFor l p) (hm : IsReducedWordFor m p) :
    localization v l = localization v m := by
  by_cases hv : p = v
  · subst v
    rw [localization_diag_word hl, localization_diag_word hm, roots_prod_eq_inversions hl,
      roots_prod_eq_inversions hm]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (H_poly_injective.ne hv))
  have h1 := deletion_word l v
  have h2 := deletion_word m v
  rw [hl.1] at h1
  rw [hm.1] at h2
  rw [h1,h2]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hc : BruhatCover v z
  · have hh : inversionLength z = inversionLength v + 1 := by obtain ⟨_,_,_,_,h⟩ := hc; exact h
    have hz := inversionLength_le_bound z
    exact congrArg (coverCoeff v z * ·) (localization_word_indep z hl hm)
  · simp [coverCoeff, hc]
termination_by n * (n - 1) / 2 - inversionLength v
decreasing_by omega

theorem locVal_eq {l : List (Fin (n-1))} {p : Perm n} (hp : IsReducedWordFor l p) (v : Perm n) :
    locVal v p = localization v l := localization_word_indep _ (exists_reducedWord p).choose_spec hp

theorem locVal_eq_zero_of_not_bruhat {p v : Perm n} (h : ¬ Bruhat v p) : locVal v p = 0 := by
  obtain ⟨l,hl⟩ := exists_reducedWord p
  rw [locVal_eq hl]
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with hs
  · exact (h ((bruhat_iff_selectedWord hl v).mpr ⟨S,hs⟩)).elim
  · rfl

theorem locVal_diag (p : Perm n) : locVal p p =
    ∏ x ∈ inversions p, (MvPolynomial.X (p x.1) - MvPolynomial.X (p x.2)) := by
  obtain ⟨l,hl⟩ := exists_reducedWord p
  rw [locVal_eq hl,localization_diag_word hl,roots_prod_eq_position_inversions hl]

theorem locVal_simple_up {p : Perm n} (i : Fin (n-1))
    (h : inversionLength (adjSwap i * p) = inversionLength p + 1) (u : Perm n) :
    locVal u (adjSwap i * p) = MvPolynomial.rename (adjSwap i) (locVal u p) +
    if inversionLength u = inversionLength (adjSwap i * u) + 1 then
      simpleRoot i * MvPolynomial.rename (adjSwap i) (locVal (adjSwap i * u) p) else 0 := by
  obtain ⟨l,hl⟩ := exists_reducedWord p
  have hc : IsReducedWordFor (i :: l) (adjSwap i * p) := ⟨by simp [hl.1], by simp [hl.2,h]⟩
  rw [locVal_eq hc, locVal_eq hl, locVal_eq hl, localization_cons]

theorem simple_rename_simpleRoot (i : Fin (n-1)) :
    MvPolynomial.rename (adjSwap i) (simpleRoot i) = -simpleRoot i := by
  simp [simpleRoot,adjSwap]

theorem locVal_reflect (i : Fin (n-1)) (u p : Perm n) :
    MvPolynomial.rename (adjSwap i) (locVal u (adjSwap i * p)) = locVal u p -
      if inversionLength u = inversionLength (adjSwap i * u) + 1 then
        simpleRoot i * locVal (adjSwap i * u) p else 0 := by
  let s := adjSwap i
  have hs (P : Coeff n) : MvPolynomial.rename s (MvPolynomial.rename s P) = P := by
    rw [MvPolynomial.rename_rename, show (s ∘ s : Fin n → Fin n) = id by
      funext x; exact Equiv.congr_fun (adjSwap_mul_self i) x, MvPolynomial.rename_id_apply]
  rcases left_adjSwap_cases i p with ⟨_,hp⟩ | ⟨_,hp⟩
  · rw [locVal_simple_up i hp]
    split_ifs <;> simp [map_add, map_mul, simple_rename_simpleRoot, hs, s]
    ring
  · have H := locVal_simple_up i (p := s * p) (by simpa [s] using hp.symm) u
    simp only [s,adjSwap_mul_cancel] at H
    by_cases hu : inversionLength u = inversionLength (s * u) + 1
    · have hnot : ¬ inversionLength (s * u) = inversionLength (s * (s * u)) + 1 := by
        simp only [s,adjSwap_mul_cancel] at *
        omega
      have hh := locVal_simple_up i (p := s * p) (by simpa [s] using hp.symm) (s*u)
      simp only [s,adjSwap_mul_cancel] at hu hnot hh ⊢
      simp only [hu, if_true] at H ⊢
      simp only [hnot, if_false, add_zero] at hh
      rw [← hh] at H
      linear_combination -H
    · simpa [hu,s] using H.symm

theorem swapRoot_dvd_rename_sub (a b : Fin n) (P : Coeff n) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ MvPolynomial.rename (Equiv.swap a b) P - P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [map_add]
    ring
  | mul_X P j hp =>
    have hj : (MvPolynomial.X b - MvPolynomial.X a : Coeff n) ∣
        MvPolynomial.X (Equiv.swap a b j) - MvPolynomial.X j := by
      by_cases h : j = a
      · subst j
        simp
      by_cases h' : j = b
      · subst j
        simp only [Equiv.swap_apply_right]
        exact ⟨-1, by ring⟩
      simp [Equiv.swap_apply_of_ne_of_ne h h']
    convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X j))
      (dvd_mul_of_dvd_right hj (MvPolynomial.rename (Equiv.swap a b) P)) using 1
    simp only [map_mul,MvPolynomial.rename_X]
    ring

private theorem simpleRoot_ne_zero (i : Fin (n-1)) : simpleRoot i ≠ 0 := by
  apply sub_ne_zero.mpr
  apply MvPolynomial.X_injective.ne
  simp [adjacentPositions, Fin.ext_iff]

private theorem locVal_simple_all (i : Fin (n-1)) (u p : Perm n) :
    locVal u (adjSwap i * p) = MvPolynomial.rename (adjSwap i) (locVal u p) +
    if inversionLength u = inversionLength (adjSwap i * u) + 1 then
      simpleRoot i * MvPolynomial.rename (adjSwap i) (locVal (adjSwap i * u) p) else 0 := by
  have H := locVal_reflect i u (adjSwap i * p)
  simp only [adjSwap_mul_cancel] at H
  split_ifs with h
  · have hh := locVal_reflect i (adjSwap i * u) (adjSwap i * p)
    simp only [adjSwap_mul_cancel, if_neg (show inversionLength (adjSwap i * u) ≠ inversionLength u + 1 by omega), sub_zero] at hh
    rw [if_pos h, ← hh] at H
    linear_combination -H
  · simpa only [if_neg h, sub_zero, add_zero] using H.symm

theorem locVal_edge_dvd {a b : Fin n} (hab : a < b) (p u : Perm n) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ locVal u (Equiv.swap a b * p) - locVal u p := by
  let i : Fin (n-1) := ⟨a.val, by have := b.isLt; change a.val < b.val at hab; omega⟩
  let c := (adjacentPositions i).2
  have hac : a < c := by change a.val < a.val+1; omega
  have hca : (adjacentPositions i).1 = a := rfl
  have hcb : c ≤ b := by exact (show a.val + 1 ≤ b.val from hab)
  let s := adjSwap i
  have hs : s = Equiv.swap a c := rfl
  by_cases he : c = b
  · rw [← he]
    change simpleRoot i ∣ locVal u (adjSwap i * p) - locVal u p
    rw [locVal_simple_all, add_sub_right_comm]
    apply dvd_add
    · exact swapRoot_dvd_rename_sub a c _
    · split_ifs <;> simp
  · have hlt : c < b := lt_of_le_of_ne hcb he
    have hh : s * (Equiv.swap c b * (s * p)) = Equiv.swap a b * p := by
      rw [← mul_assoc, hs, Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.ne.symm (Ne.symm he), mul_assoc]
      rw [← hs, adjSwap_mul_cancel]
    rw [← hh]
    have hback : p = s * (s * p) := (adjSwap_mul_cancel i p).symm
    conv_rhs => rhs; rw [hback]
    change _ ∣ locVal u (adjSwap i * _) - locVal u (adjSwap i * _)
    rw [locVal_simple_all, locVal_simple_all]
    have hd (v : Perm n) : (MvPolynomial.X b - MvPolynomial.X a : Coeff n) ∣
        MvPolynomial.rename s (locVal v (Equiv.swap c b * (s * p))) - MvPolynomial.rename s (locVal v (s * p)) := by
      have h := locVal_edge_dvd hlt (s * p) v
      obtain ⟨d,hd⟩ := h
      refine ⟨MvPolynomial.rename s d, ?_⟩
      have h' := congrArg (MvPolynomial.rename s) hd
      simpa only [map_sub,map_mul,MvPolynomial.rename_X,hs,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.ne.symm (Ne.symm he)] using h'
    split_ifs
    · convert dvd_add (hd u) (dvd_mul_of_dvd_right (hd (s*u)) (simpleRoot i)) using 1
      ring
    · simpa only [add_zero] using hd u
termination_by b.val - a.val
decreasing_by change b.val - (a.val+1) < b.val - a.val; omega

private noncomputable def colSpan (n : ℕ) : Submodule (Coeff n) (Perm n → Coeff n) :=
  Submodule.span (Coeff n) (Set.range locVal)

private theorem loc_mem (u : Perm n) : locVal u ∈ colSpan n := Submodule.subset_span ⟨_,rfl⟩

private noncomputable def reflFun (i : Fin (n-1)) (F : Perm n → Coeff n) (p : Perm n) : Coeff n :=
  MvPolynomial.rename (adjSwap i) (F (adjSwap i * p))

private theorem span_difference (i : Fin (n-1)) {F : Perm n → Coeff n} (hF : F ∈ colSpan n) :
    ∃ G ∈ colSpan n, ∀ p, F p - reflFun i F p = simpleRoot i * G p := by
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,rfl⟩ := hf
    by_cases h : inversionLength v = inversionLength (adjSwap i * v) + 1
    · exact ⟨_,loc_mem (adjSwap i * v),fun p => by simp [reflFun,locVal_reflect,h]⟩
    · exact ⟨0,(colSpan n).zero_mem,fun p => by simp [reflFun,locVal_reflect,h]⟩
  | zero => exact ⟨0,(colSpan n).zero_mem,fun p => by simp [reflFun]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    refine ⟨a+b,(colSpan n).add_mem ha hb,fun p => ?_⟩
    simp only [reflFun, Pi.add_apply, map_add] at *
    linear_combination ea p + eb p
  | smul c x hx ih =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨d,hd⟩ := swapRoot_dvd_rename_sub (adjacentPositions i).1 (adjacentPositions i).2 c
    change MvPolynomial.rename (adjSwap i) c - c = simpleRoot i * d at hd
    refine ⟨MvPolynomial.rename (adjSwap i) c • a - d • x,
      (colSpan n).sub_mem ((colSpan n).smul_mem _ ha) ((colSpan n).smul_mem _ hx),fun p => ?_⟩
    simp only [reflFun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul] at *
    linear_combination MvPolynomial.rename (adjSwap i) c * ea p - x p * hd

private theorem span_reflect (i : Fin (n-1)) {F : Perm n → Coeff n} (hF : F ∈ colSpan n) :
    reflFun i F ∈ colSpan n := by
  obtain ⟨a,ha,ea⟩ := span_difference i hF
  have he : reflFun i F = F - simpleRoot i • a := by
    funext p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(ea p)
  rw [he]
  exact (colSpan n).sub_mem hF ((colSpan n).smul_mem _ ha)

/-- Descend from a maximal permutation. The reflected lower column is invariant
when the second input has a descent. -/
private theorem products_in_span (b v : Perm n) : locVal b * locVal v ∈ colSpan n := by
  classical
  by_cases h : ∃ i : Fin (n-1), inversionLength (adjSwap i * b) = inversionLength b + 1
  · obtain ⟨i,hi⟩ := h
    let u := adjSwap i * b
    have hu : inversionLength u = inversionLength b + 1 := hi
    have hb : adjSwap i * u = b := adjSwap_mul_cancel _ _
    have bound := inversionLength_le_bound u
    have hprod := products_in_span u v
    obtain ⟨G,hG,eG⟩ := span_difference i hprod
    have eu (p : Perm n) : reflFun i (locVal u) p = locVal u p - simpleRoot i * locVal b p := by
      simp only [reflFun,locVal_reflect,hb,hu,if_true]
    have eqG (p : Perm n) : locVal u p * locVal v p - reflFun i (locVal u) p * reflFun i (locVal v) p =
        simpleRoot i * G p := by simpa [reflFun] using eG p
    by_cases hv : inversionLength v = inversionLength (adjSwap i * v) + 1
    · let z := adjSwap i * v
      have hz : ¬ inversionLength z = inversionLength (adjSwap i * z) + 1 := by
        simp only [z,adjSwap_mul_cancel]
        omega
      have he (p : Perm n) : reflFun i (locVal z) p = locVal z p := by
        simp [reflFun,locVal_reflect,hz]
      have hK := span_reflect i (products_in_span u z)
      have HK : locVal b * locVal v = G - reflFun i (locVal u * locVal z) := by
        funext p
        apply mul_left_cancel₀ (simpleRoot_ne_zero i)
        have ev : reflFun i (locVal v) p = locVal v p - simpleRoot i * locVal z p := by
          simp [reflFun,locVal_reflect,hv,z]
        have e := eqG p
        rw [eu,ev] at e
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [show reflFun i (locVal u * locVal z) p = reflFun i (locVal u) p * reflFun i (locVal z) p by simp [reflFun], eu, he]
        linear_combination e
      exact HK ▸ (colSpan n).sub_mem hG hK
    · have heq : locVal b * locVal v = G := by
        funext p
        apply mul_left_cancel₀ (simpleRoot_ne_zero i)
        have e := eqG p
        rw [eu, show reflFun i (locVal v) p = locVal v p by simp [reflFun,locVal_reflect,hv]] at e
        simp only [Pi.mul_apply]
        linear_combination e
      exact heq ▸ hG
  · have hb := maximal_length_of_no_ascent b h
    have he : locVal b * locVal v = locVal v b • locVal b := by
      funext p
      by_cases hh : b = p
      · subst p
        exact mul_comm _ _
      · have hz : locVal b p = 0 := by
          obtain ⟨l,hl⟩ := exists_reducedWord p
          rw [locVal_eq hl]
          exact localization_eq_zero_of_length hl hh (hb ▸ inversionLength_le_bound p)
        simp [hz]
    rw [he]
    exact (colSpan n).smul_mem _ (loc_mem b)
termination_by n * (n - 1) / 2 - inversionLength b
decreasing_by all_goals omega

theorem expansion_unique (u v : Perm n) : ∃! c, IsProductExpansion u v c := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Coeff n)).mp (products_in_span u v)
  have he : IsProductExpansion u v c := by
    intro p l hl
    have h := congrFun hc p
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, locVal_eq hl] using h.symm
  exact ⟨c,he,fun d hd => expansion_eq hd he⟩

noncomputable def structCoeff (u v : Perm n) : Perm n → Coeff n := (expansion_unique u v).exists.choose

theorem structCoeff_spec (u v : Perm n) : IsProductExpansion u v (structCoeff u v) :=
  (expansion_unique u v).exists.choose_spec

theorem structCoeff_comm (u v w : Perm n) : structCoeff u v w = structCoeff v u w := by
  apply congrFun (expansion_eq (u := u) (v := v) (structCoeff_spec u v) _)
  intro p l hl
  rw [mul_comm]
  exact structCoeff_spec v u p l hl

theorem doubleSupport_iff (u v w : Perm n) : doubleSupport u v w ↔ structCoeff u v w ≠ 0 := by
  constructor
  · rintro ⟨c,hc,hn⟩
    rwa [← expansion_eq hc (structCoeff_spec u v)]
  · exact fun h => ⟨_,structCoeff_spec u v,h⟩

theorem singleSupport_iff (u v w : Perm n) : singleSupport u v w ↔ MvPolynomial.constantCoeff (structCoeff u v w) ≠ 0 := by
  constructor
  · rintro ⟨c,hc,hn⟩
    rwa [← expansion_eq hc (structCoeff_spec u v)]
  · exact fun h => ⟨_,structCoeff_spec u v,h⟩

theorem structCoeff_isHomogeneous (u v w : Perm n) :
    (structCoeff u v w).IsHomogeneous (inversionLength u + inversionLength v - inversionLength w) :=
  (structCoeff_spec u v).coeff_isHomogeneous w

theorem structCoeff_zero_of_length_lt {u v w : Perm n} (h : inversionLength u + inversionLength v < inversionLength w) :
    structCoeff u v w = 0 := (structCoeff_spec u v).zero_of_length_lt h

theorem structCoeff_eq_zero_of_not_bruhat {u v w : Perm n} (h : ¬ (Bruhat u w ∧ Bruhat v w)) :
    structCoeff u v w = 0 := by
  classical
  obtain ⟨l,hl⟩ := exists_reducedWord w
  have H := structCoeff_spec u v w l hl
  simp_rw [← locVal_eq hl] at H
  have hz : locVal u w * locVal v w = 0 := by
    rcases not_and_or.mp h with hh | hh <;> simp [locVal_eq_zero_of_not_bruhat hh]
  rw [hz, Finset.sum_eq_single w] at H
  · exact (mul_eq_zero.mp H.symm).resolve_right (by rw [locVal_eq hl]; exact localization_diag_ne_zero hl)
  · intro z _ hne
    by_cases hb : Bruhat z w
    · have hnot : ¬ (Bruhat u z ∧ Bruhat v z) := fun ⟨hx,hy⟩ => h ⟨hx.trans hb,hy.trans hb⟩
      have hh := hb.eq_or_length_lt.resolve_left hne
      rw [structCoeff_eq_zero_of_not_bruhat hnot, zero_mul]
    · simp [locVal_eq_zero_of_not_bruhat hb]
  · simp
termination_by inversionLength w

theorem structCoeff_diag_self (w : Perm n) : structCoeff w w w = locVal w w := by
  classical
  obtain ⟨l,hl⟩ := exists_reducedWord w
  have H := structCoeff_spec w w w l hl
  simp_rw [← locVal_eq hl] at H
  rw [Finset.sum_eq_single w] at H
  · exact mul_right_cancel₀ (by rw [locVal_eq hl]; exact localization_diag_ne_zero hl) H.symm
  · intro z _ hne
    by_cases h : Bruhat z w
    · have hn : ¬ (Bruhat w z ∧ Bruhat w z) := fun ht => hne (h.antisymm ht.1)
      simp [structCoeff_eq_zero_of_not_bruhat hn]
    · simp [locVal_eq_zero_of_not_bruhat h]
  · simp

end OMA.S_arxiv_2608_17378
