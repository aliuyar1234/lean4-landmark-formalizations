import SchubertAlg.Chevalley
import SchubertGeom.SweepCore

namespace OMA.S_arxiv_2608_17378.Sweep

open Matrix

noncomputable section

variable {n k : ℕ} {R : Type} [CommRing R]

/-- Rows are ordered explicitly, allowing either sign convention for a pivot. -/
def pluckerMinor (A : Sq n R) (h : k ≤ n) (I : Fin k → Fin n) : R :=
  (A.submatrix I (Fin.castLE h)).det

theorem pluckerMinor_mul_upper (A B : Sq n R) (hB : B.IsUpperTriangular)
    (h : k ≤ n) (I : Fin k → Fin n) :
    pluckerMinor (A * B) h I =
      pluckerMinor A h I * ∏ j : Fin k, B (Fin.castLE h j) (Fin.castLE h j) := by
  let c := Fin.castLE h
  have prod : (A * B).submatrix I c = A.submatrix I c * B.submatrix c c := by
    ext i j
    apply Eq.symm
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    apply Fintype.sum_of_injective c (Fin.castLE_injective h) _ (fun l => A (I i) l * B l (c j)) _ (fun _ => rfl)
    intro l hl
    have large : k ≤ l.val := by
      by_contra! hs
      exact hl ⟨⟨l.val,hs⟩,rfl⟩
    have lt : c j < l := (show j.val < l.val from lt_of_lt_of_le j.isLt large)
    exact (congrArg (fun x : R => A (I i) l * x) (hB lt)).trans (mul_zero _)
  have upper : (B.submatrix c c).IsUpperTriangular := fun _ _ lt => hB lt
  exact (congrArg Matrix.det prod).trans (by rw [Matrix.det_mul, Matrix.det_of_isUpperTriangular upper]; rfl)

/-- Cumulative row counts, with the same strict threshold as prefixRank. -/
def rowCount (I : Fin k → Fin n) (r : ℕ) : ℤ :=
  ∑ j : Fin k, if (I j).val < r then 1 else 0

theorem rowCount_pivot (w : Perm n) (h : k ≤ n) (r : ℕ) :
    rowCount (fun j => w (Fin.castLE h j)) r = prefixRank w k r := by
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro l hl
    have large : ¬ l.val < k := fun hs => hl ⟨⟨l.val,hs⟩,rfl⟩
    simp [large]
  · intro j
    simp [j.isLt]

def schubertLocus (w : Perm n) : Set (Sq n R) :=
  {A | ∀ k (h : k ≤ n) (I : Fin k → Fin n), pluckerMinor A h I ≠ 0 →
    ∀ r, prefixRank w k r ≤ rowCount I r}

def oppositeLocus (v : Perm n) : Set (Sq n R) :=
  {A | ∀ k (h : k ≤ n) (I : Fin k → Fin n), pluckerMinor A h I ≠ 0 →
    ∀ r, rowCount I r ≤ prefixRank v k r}

def richardsonLocus (v w : Perm n) : Set (Sq n R) := schubertLocus w ∩ oppositeLocus v

theorem schubertLocus_mono {v w : Perm n} (hv : Bruhat v w) :
    schubertLocus (R := R) v ⊆ schubertLocus w :=
  fun _ h k hk I hn r => ((bruhat_iff_rankBelow _ _).mp hv k r).trans (h k hk I hn r)

theorem oppositeLocus_anti {v w : Perm n} (hv : Bruhat v w) :
    oppositeLocus (R := R) w ⊆ oppositeLocus v :=
  fun _ h k hk I hn r => (h k hk I hn r).trans ((bruhat_iff_rankBelow _ _).mp hv k r)

/-- On the root line based at z, add t times column b to column a. -/
def rootLine (z : Perm n) (a b : Fin n) (t : R) : Sq n R :=
  fun r j => (if z j = r then 1 else 0) + (if j = a ∧ z b = r then t else 0)

theorem rootLine_base_minor (z : Perm n) (a b : Fin n) (hab : a < b) (t : R) (h : k ≤ n) :
    pluckerMinor (rootLine z a b t) h (fun j => z (Fin.castLE h j)) = 1 := by
  let c := Fin.castLE h
  let M := (rootLine z a b t).submatrix (fun j => z (c j)) c
  have lower : M.IsLowerTriangular := by
    intro i j hij
    change (if z (c j) = z (c i) then (1:R) else 0) + _ = 0
    have lt : c i < c j := hij
    have no : ¬ (c j = a ∧ z b = z (c i)) := by
      rintro ⟨he,hz⟩
      exact lt.asymm (he ▸ (z.injective hz ▸ hab))
    rw [if_neg no]
    simp [lt.ne']
  have diag (i : Fin k) : M i i = 1 := by
    have no : ¬ (c i = a ∧ z b = z (c i)) := by
      rintro ⟨he,hz⟩
      exact hab.ne (he ▸ (z.injective hz).symm)
    change (if z (c i) = z (c i) then (1:R) else 0) + _ = 1
    rw [if_neg no]
    simp
  change M.det = _
  simp [Matrix.det_of_isLowerTriangular _ lower, diag]

theorem rootLine_changed_minor (z : Perm n) (a b : Fin n) (t : R)
    (h : k ≤ n) (ha : a.val < k) (hb : k ≤ b.val) :
    pluckerMinor (rootLine z a b t) h (fun j => (z * Equiv.swap a b) (Fin.castLE h j)) = t := by
  let c := Fin.castLE h
  let s : Fin k := ⟨a.val,ha⟩
  let d := fun j : Fin k => if j = s then t else 1
  have ca (j : Fin k) : c j = a ↔ j = s := by simp [c, s, Fin.ext_iff]
  have cb (j : Fin k) : c j ≠ b := fun he => (Nat.not_lt_of_le hb) (he ▸ j.isLt : b.val < k)
  have matrix : (rootLine z a b t).submatrix (fun j => (z * Equiv.swap a b) (c j)) c =
      Matrix.diagonal d := by
    ext i j
    by_cases hi : i = s
    · subst i
      have cs : c s = a := rfl
      simp [rootLine, cs, (cb j).symm, Matrix.diagonal_apply, d, ca, eq_comm]
    · have ci := (ca i).not.mpr hi
      simp [rootLine, Equiv.swap_apply_of_ne_of_ne ci (cb i), Matrix.diagonal_apply, d, hi,
        (cb i).symm, c, eq_comm]
  change Matrix.det _ = t
  rw [matrix, Matrix.det_diagonal]
  simp [d]

/-- This applies also to the opposite boundary by starting the line at the upper permutation. -/
theorem cover_changed_prefixes {z w : Perm n} {a b : Fin n} (hab : a < b)
    (hw : w = z * Equiv.swap a b) (hl : inversionLength w = inversionLength z + 1) (k : ℕ) :
    (∃ r, prefixRank z k r ≠ prefixRank w k r) ↔ a.val < k ∧ k ≤ b.val := by
  have h := BruhatCover.ascending hab hw hl
  subst w
  constructor
  · rintro ⟨r, hr⟩
    have e := prefixRank_swap_sub z hab h k r
    split_ifs at e with cond
    · exact ⟨cond.1,cond.2.1⟩
    · omega
  · rintro ⟨lo,hi⟩
    refine ⟨(z b).val,?_⟩
    have e := prefixRank_swap_sub z hab h k (z b).val
    rw [if_pos ⟨lo,hi,h,le_rfl⟩] at e
    omega

private def markStep (p : Perm n × List (Fin (n-1) × Bool)) (i : Fin (n-1)) :=
  if p.1 (adjacentPositions i).2 < p.1 (adjacentPositions i).1 then
    (p.1 * adjSwap i, (i,true) :: p.2) else (p.1, (i,false) :: p.2)

def takenLetters (l : List (Fin (n-1) × Bool)) := (l.filter Prod.snd).map Prod.fst

private def colStep {d : ℕ} (p : Sq n (ChartField d) × ℕ) (s : Fin (n-1) × Bool) :=
  let (a,b) := adjacentPositions s.1
  if s.2 then (p.1.submatrix id (Equiv.swap a b),p.2)
  else (p.1.updateCol a (fun r => p.1 r a + parameter d p.2 * p.1 r b),p.2+1)

/-- Each column has a leading one and all entries above that pivot vanish. -/
def lowerPivots (v : Perm n) (A : Sq n R) : Prop :=
  (∀ j, A (v j) j = 1) ∧ ∀ j r, r < v j → A r j = 0

private theorem skipped_pivots {d : ℕ} {v : Perm n} {p : Sq n (ChartField d) × ℕ}
    (i : Fin (n-1)) (h : v (adjacentPositions i).1 < v (adjacentPositions i).2)
    (hp : lowerPivots v p.1) : lowerPivots v (colStep p (i,false)).1 := by
  constructor
  · intro j
    by_cases hj : j = (adjacentPositions i).1
    · subst j; simp [colStep,hp.1,hp.2 _ _ h]
    · simp [colStep,hj,hp.1]
  · intro j r hr
    by_cases hj : j = (adjacentPositions i).1
    · subst j; simp [colStep,hp.2 _ _ hr,hp.2 _ _ (hr.trans h)]
    · simp [colStep,hj,hp.2 _ _ hr]

private theorem taken_pivots {d : ℕ} {v : Perm n} {p : Sq n (ChartField d) × ℕ}
    (i : Fin (n-1)) (hp : lowerPivots (v * adjSwap i) p.1) :
    lowerPivots v (colStep p (i,true)).1 := by
  exact ⟨fun j => by simpa [colStep,adjSwap] using hp.1 (adjSwap i j),
    fun j r h => by simpa [colStep,adjSwap] using hp.2 (adjSwap i j) r (by simpa [adjSwap] using h)⟩

private theorem chartColumns_snoc {d : ℕ} (l : List (Fin (n-1) × Bool)) (s : Fin (n-1) × Bool) (k : ℕ) :
    chartColumns (d := d) (l ++ [s]) k = colStep (chartColumns l k) s := by
  change (l ++ [s]).foldl colStep _ = _
  rw [List.foldl_append]
  rfl

private theorem mark_scan (l : List (Fin (n-1))) (v w : Perm n)
    (red : IsReducedWordFor l w) (below : Bruhat v w) (acc : List (Fin (n-1) × Bool)) :
    ∃ tr, l.reverse.foldl markStep (v,acc) = (1,tr ++ acc) ∧
      IsReducedWordFor (takenLetters tr) v ∧ tr.map Prod.fst = l ∧
      ∀ d off, lowerPivots v (chartColumns (d := d) tr off).1 := by
  induction l using List.reverseRecOn generalizing v w acc with
  | nil =>
    have ew : w = 1 := red.1.symm
    subst w
    have ev := below.eq_of_length_eq (by have := below.length_le; simpa using this)
    subst v
    exact ⟨[],rfl,⟨rfl,inversionLength_one.symm⟩,rfl,fun _ _ =>
      ⟨fun _ => by simp [chartColumns],fun j r h => by change r < j at h; simp [chartColumns,h.ne]⟩⟩
  | append_singleton l i ih =>
    let p := wordProduct l
    have ew : w = p * adjSwap i := by simpa [p] using red.1.symm
    subst w
    have hn : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by simp [adjacentPositions,Fin.ext_iff]
    have ll := inversionLength_wordProduct_le l
    change inversionLength p ≤ l.length at ll
    have len : l.length + 1 = inversionLength (p * adjSwap i) := by simpa using red.2
    have asc : p (adjacentPositions i).1 < p (adjacentPositions i).2 := by
      rcases lt_or_gt_of_ne (p.injective.ne hn) with h | h
      · exact h
      · have := inversionLength_right_adjSwap_down _ _ h
        omega
    have plen := inversionLength_right_adjSwap_up _ _ asc
    have pr : IsReducedWordFor l p := ⟨rfl,by omega⟩
    have lift := (right_lift i asc).mp below
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.foldl_cons]
    by_cases h : v (adjacentPositions i).2 < v (adjacentPositions i).1
    · have vd := inversionLength_right_adjSwap_down _ _ h
      have bv : Bruhat (v * adjSwap i) p := by
        rcases lift with hv | hv
        · apply Bruhat.trans _ hv
          apply Relation.ReflTransGen.single
          exact ⟨(adjacentPositions i).1,(adjacentPositions i).2, Nat.lt_succ_self i.val, by simp [adjSwap,mul_assoc],vd.symm⟩
        · exact hv.1
      obtain ⟨tr,eq,rt,lt,piv⟩ := ih _ _ pr bv ((i,true)::acc)
      refine ⟨tr ++ [(i,true)],by simpa [markStep,h,List.append_assoc] using eq,?_,by simp [lt],fun d off => by rw [chartColumns_snoc]; exact taken_pivots i (piv d off)⟩
      have take : takenLetters (tr ++ [(i,true)]) = takenLetters tr ++ [i] := by
        simp [takenLetters,List.filter_append]
      rw [take]
      exact ⟨by simp [rt.1,mul_assoc],by simpa [rt.2] using vd⟩
    · have va := inversionLength_right_adjSwap_up v i ((lt_or_gt_of_ne (v.injective.ne hn)).resolve_right h)
      have bv : Bruhat v p := lift.resolve_right (fun ⟨_,bad⟩ => by omega)
      obtain ⟨tr,eq,rt,lt,piv⟩ := ih _ _ pr bv ((i,false)::acc)
      refine ⟨tr ++ [(i,false)],by simpa [markStep,h,List.append_assoc] using eq,?_,by simp [lt],fun d off => by rw [chartColumns_snoc]; exact skipped_pivots i ((lt_or_gt_of_ne (v.injective.ne hn)).resolve_right h) (piv d off)⟩
      simpa [takenLetters,List.filter_append] using rt

private theorem markedWord_full {v w : Perm n} (hv : Bruhat v w) :
    IsReducedWordFor (takenLetters (markedWord v (chartWord w))) v ∧
    (markedWord v (chartWord w)).map Prod.fst = chartWord w ∧
    ∀ d off, lowerPivots v (chartColumns (d := d) (markedWord v (chartWord w)) off).1 := by
  have red : IsReducedWordFor (chartWord w) w := by
    simpa [chartWord,exists_reducedWord] using (exists_reducedWord w).choose_spec
  obtain ⟨tr,eq,ht,hl,piv⟩ := mark_scan _ v w red hv []
  have e : markedWord v (chartWord w) = tr := by
    simpa [markedWord,markStep,adjSwap] using congrArg Prod.snd eq
  exact e ▸ ⟨ht,hl,piv⟩

theorem markedWord_spec {v w : Perm n} (hv : Bruhat v w) :
    IsReducedWordFor (takenLetters (markedWord v (chartWord w))) v ∧
    (markedWord v (chartWord w)).length = inversionLength w :=
  ⟨(markedWord_full hv).1,by
    have e := congrArg List.length (markedWord_full hv).2.1
    have red : IsReducedWordFor (chartWord w) w := by
      simpa [chartWord,exists_reducedWord] using (exists_reducedWord w).choose_spec
    simpa [red.2] using e⟩

theorem chartColumns_lowerPivots {v w : Perm n} (hv : Bruhat v w) (d off : ℕ) :
    lowerPivots v (chartColumns (d := d) (markedWord v (chartWord w)) off).1 :=
  (markedWord_full hv).2.2 d off


/-- Finitely many rational functions admit a simultaneous rational specialization
on their generated algebra. -/
theorem range_has_rational_point {d : ℕ} {ι : Type} [Finite ι]
    (φ : MvPolynomial ι ℚ →ₐ[ℚ] ChartField d) : Nonempty (φ.range →ₐ[ℚ] ℚ) := by
  classical
  let P := MvPolynomial (Fin d) ℚ
  let F := ChartField d
  let x (i : ι) := φ (MvPolynomial.X i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) x
  choose num hnum using hb
  let D : P := b.val
  have hn : D ≠ 0 := nonZeroDivisors.ne_zero b.property
  obtain ⟨q,hq⟩ : ∃ q : Fin d → ℚ, MvPolynomial.eval q D ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun r => by simpa using h r)
  let L := Localization.Away D
  let inc := algebraMap P F
  let _ : Algebra ℚ L := ((algebraMap P L).comp (algebraMap ℚ P)).toAlgebra
  have hd : IsUnit (inc D) := isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (IsFractionRing.injective P F).ne hn)
  let j : L →ₐ[ℚ] F := (IsLocalization.Away.lift (S := L) D hd).toRatAlgHom
  have ja (p : P) : j (algebraMap P L p) = inc p := IsLocalization.Away.lift_eq D hd p
  have inj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) j.toRingHom).mpr
    intro a b
    change _ ↔ j _ = j _
    rw [ja,ja]
    exact ⟨fun h => by simpa only [ja] using congrArg j h, fun h => congrArg _ (IsFractionRing.injective P F h)⟩
  let y (i : ι) := algebraMap P L (num i) * IsLocalization.Away.invSelf (S := L) D
  have jy (i : ι) : j (y i) = x i := by
    apply mul_left_cancel₀ hd.ne_zero
    rw [← ja D, ← map_mul]
    have eq : algebraMap P L D * y i = algebraMap P L (num i) := by
      simp only [y, mul_left_comm (algebraMap P L D), IsLocalization.Away.mul_invSelf, mul_one]
    rw [eq,ja,ja]
    simpa only [Algebra.smul_def] using hnum i
  let ψ := MvPolynomial.aeval (R := ℚ) y
  have comp : j.comp ψ = φ := by ext i; simpa [ψ] using jy i
  let spec : L →ₐ[ℚ] ℚ := (IsLocalization.Away.lift (S := L) D (g := MvPolynomial.eval q) (isUnit_iff_ne_zero.mpr hq)).toRatAlgHom
  refine ⟨AlgHom.liftOfSurjective φ.rangeRestrict φ.rangeRestrict_surjective (spec.comp ψ) ?_⟩
  intro p hp
  have zero : φ p = 0 := congrArg Subtype.val (show φ.rangeRestrict p = 0 from hp)
  have hz : ψ p = 0 := inj (by simpa [← comp] using zero)
  change spec (ψ p) = 0
  rw [hz,map_zero]

theorem chartPoints_range_nonempty {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d) :
    (chartPoints φ.rangeRestrict).Nonempty := by
  obtain ⟨e⟩ := range_has_rational_point φ
  let x (p : Entry n) := e (φ.rangeRestrict (MvPolynomial.X p))
  refine ⟨upperMatrix x,⟨fun i => by simp [upperMatrix],fun i j h => by simp [upperMatrix,h.asymm,h.ne']⟩,e,?_⟩
  intro p
  simp [entries,upperMatrix,p.2,x]


private theorem colStep_count {d : ℕ} (l : List (Fin (n-1) × Bool)) (p : Sq n (ChartField d) × ℕ) :
    (l.foldl colStep p).2 = p.2 + (l.filter (! ·.2)).length := by
  induction l generalizing p with
  | nil => simp
  | cons s l ih =>
    cases s with
    | mk i t =>
      cases t <;> simp [colStep,ih]
      omega

theorem chartColumns_offset {d : ℕ} {v w : Perm n} (hv : Bruhat v w) (offset : ℕ) :
    (chartColumns (d := d) (markedWord v (chartWord w)) offset).2 =
      offset + (inversionLength w - inversionLength v) := by
  let l := markedWord v (chartWord w)
  change (l.foldl colStep ((1 : Sq n (ChartField d)),offset)).2 = _
  rw [colStep_count]
  obtain ⟨red,hl⟩ := markedWord_spec hv
  have taken : (l.filter Prod.snd).length = inversionLength v := by
    simpa [takenLetters,l] using red.2
  have split := List.length_eq_length_filter_add (l := l) Prod.snd
  change l.length = inversionLength w at hl
  omega

private def stabPairs (n : ℕ) := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))

private def stabTest (w : Perm n) (p : Fin n × Fin n) : Bool :=
  decide (p.1 < p.2 ∧ w.symm p.1 < w.symm p.2)

private def stabStep (d : ℕ) (w : Perm n) (p : Sq n (ChartField d) × ℕ) (ij : Fin n × Fin n) :=
  if ij.1 < ij.2 ∧ w.symm ij.1 < w.symm ij.2 then (p.1 + Matrix.single ij.1 ij.2 (parameter d p.2),p.2+1) else p

def stabilizerParameters (w : Perm n) := ((stabPairs n).filter (stabTest w)).length

private theorem stabFold_count (d : ℕ) (w : Perm n) (l : List (Fin n × Fin n)) (p : Sq n (ChartField d) × ℕ) :
    (l.foldl (stabStep d w) p).2 = p.2 + (l.filter (stabTest w)).length := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    by_cases h : a.1 < a.2 ∧ w.symm a.1 < w.symm a.2
    · have hh : stabTest w a = true := decide_eq_true h
      simp [ih,stabStep,h,hh]
      omega
    · have hh : stabTest w a = false := decide_eq_false h
      simp [ih,stabStep,h,hh]

theorem stabilizerChart_consumption (d : ℕ) (w : Perm n) (off : ℕ) :
    (stabPairs n).foldl (stabStep d w) ((1 : Sq n (ChartField d)),off) =
      (stabilizerChart d w off, off + stabilizerParameters w) :=
  Prod.ext rfl (stabFold_count d w _ _)

theorem stabilizerParameters_add_inv (w : Perm n) :
    stabilizerParameters w + inversionLength w = Fintype.card (Entry n) := by
  classical
  let A := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let pred := fun p : Fin n × Fin n => w.symm p.1 < w.symm p.2
  have nd : (stabPairs n).Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  have e : ((stabPairs n).filter (stabTest w)).toFinset = A.filter pred := by
    ext ⟨i,j⟩
    simp [A,pred,stabPairs,stabTest]
  have yes : stabilizerParameters w = (A.filter pred).card := by
    rw [← e,List.toFinset_card_of_nodup (nd.filter _)]
    rfl
  have no : A.filter (fun p => ¬ pred p) = inversions w⁻¹ := by
    ext ⟨i,j⟩
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,pred,mem_inversions,Equiv.Perm.inv_def]
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨h,lt_of_le_of_ne (le_of_not_gt hh) (w.symm.injective.ne h.ne')⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,hh.asymm⟩
  have eq := Finset.card_filter_add_card_filter_not (s := A) pred
  rw [no,← inversionLength_eq_card,inversionLength_inv,← yes] at eq
  exact eq.trans (Fintype.card_subtype _).symm

theorem chart_parameter_count {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    let d := chartDim u v w
    let k := (chartColumns (d := d) (markedWord v (chartWord w)) 0).2
    let l := (chartColumns (d := d) (markedWord u (chartWord w)) k).2
    l + stabilizerParameters w = d := by
  dsimp only
  rw [chartColumns_offset hu,chartColumns_offset hv]
  unfold chartDim
  have := stabilizerParameters_add_inv w
  have := hu.length_le
  have := hv.length_le
  omega

theorem stabilizerChart_unitUpper (d : ℕ) (w : Perm n) (offset : ℕ) :
    UnitUpper (stabilizerChart d w offset) := by
  have step (l : List (Fin n × Fin n)) (p : Sq n (ChartField d) × ℕ) (hp : UnitUpper p.1) :
      UnitUpper (l.foldl (stabStep d w) p).1 := by
    induction l generalizing p with
    | nil => exact hp
    | cons ij l ih =>
      apply ih
      unfold stabStep
      split
      · rename_i h
        have lt := h.1
        exact ⟨fun i => by simp [Matrix.single_apply,hp.1]; grind,
          fun i j h => by simp [Matrix.single_apply,hp.2 _ _ h]; grind⟩
      · exact hp
  exact step (stabPairs n) ((1 : Sq n (ChartField d)),offset)
    ⟨fun i => by simp,fun i j h => by simp [h.ne']⟩


def permMat (w : Perm n) : Sq n R :=
  fun i j => if i = w j then 1 else 0

theorem chartColumns_diag (d : ℕ) (w : Perm n) (offset : ℕ) :
    chartColumns (d := d) (markedWord w (chartWord w)) offset = (permMat w,offset) := by
  let l := markedWord w (chartWord w)
  obtain ⟨red,hl⟩ := markedWord_spec (Bruhat.refl w)
  have size : (l.filter Prod.snd).length = l.length := by
    simpa [takenLetters,l,hl] using red.2
  have all := List.length_filter_eq_length_iff.mp size
  have run (t : List (Fin (n-1) × Bool)) (ht : ∀ a ∈ t, a.2 = true) (p : Perm n) :
      t.foldl colStep (permMat (R := ChartField d) p,offset) = (permMat (p * wordProduct (takenLetters t)),offset) := by
    induction t generalizing p with
    | nil => simp [takenLetters]
    | cons s t ih =>
      obtain ⟨i,b⟩ := s
      have hb : b = true := ht (i,b) (by simp)
      subst b
      have eq : colStep (permMat (R := ChartField d) p,offset) (i,true) = (permMat (p * adjSwap i),offset) := rfl
      rw [List.foldl_cons,eq,ih (fun a ha => ht a (by simp [ha])) _]
      simp [takenLetters,mul_assoc]
  have one : permMat (R := ChartField d) (1 : Perm n) = 1 := by ext i j; change (if i = (1 : Perm n) j then (1 : ChartField d) else 0) = _; rw [Matrix.one_apply]; rfl
  change l.foldl colStep (1,offset) = _
  rw [← one, run l all,show wordProduct (takenLetters l) = w from red.1,one_mul]

private theorem fold_fixed {α β : Type} (f : α → β → α) (a : α) (h : ∀ b, f a b = a) (l : List β) :
    l.foldl f a = a := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [h] using ih

theorem echelon_permMat {K : Type} [Field K] (w : Perm n) : echelon w (permMat (R := K) w) = 1 := by
  unfold echelon
  rw [fold_fixed]
  · ext i j
    simp [permMat,Matrix.one_apply]
  · intro j
    rw [fold_fixed]
    · ext i s
      by_cases h : s = j
      · subst s; simp [permMat]
      · simp [h]
    · intro k
      split
      · rename_i h
        have zero : permMat (R := K) w (w k) j = 0 := by simp [permMat,h.ne]
        simp [zero]
      · rfl

theorem transporter_diag (w : Perm n) : transporter w w w = stabilizerChart _ w 0 := by
  simp [transporter,chartColumns_diag,echelon_permMat]


theorem permMat_pivot (w : Perm n) (h : k ≤ n) :
    pluckerMinor (permMat (R := R) w) h (fun j => w (Fin.castLE h j)) = 1 := by
  have eq : (permMat (R := R) w).submatrix (fun j => w (Fin.castLE h j)) (Fin.castLE h) = 1 := by
    ext i j
    simp [permMat,Matrix.one_apply]
  exact (congrArg Matrix.det eq).trans Matrix.det_one

private theorem fixed_minor_rank (w : Perm n) (h : k ≤ n) (I : Fin k → Fin n)
    (hn : pluckerMinor (permMat (R := R) w) h I ≠ 0) (r : ℕ) :
    rowCount I r = prefixRank w k r := by
  classical
  rw [pluckerMinor,Matrix.det_apply] at hn
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have coord (i : Fin k) : I (σ i) = w (Fin.castLE h i) := by
    by_contra he
    have hz : ∏ j, (permMat (R := R) w).submatrix I (Fin.castLE h) (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [permMat,he])
    exact hs (by rw [hz,smul_zero])
  rw [← rowCount_pivot w h]
  apply Eq.symm
  exact Fintype.sum_equiv σ _ _ fun i => by rw [coord]

private theorem prefixRank_cap (w : Perm n) (k r : ℕ) : prefixRank w (min k n) r = prefixRank w k r := by
  unfold prefixRank
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]

theorem permMat_mem_schubert_iff [Nontrivial R] (v w : Perm n) :
    permMat (R := R) v ∈ schubertLocus w ↔ Bruhat v w := by
  constructor
  · intro hm
    apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    let h := min_le_right k n
    have hn := (permMat_pivot (R := R) v h).trans_ne one_ne_zero
    have eq := hm _ h _ hn r
    simpa only [rowCount_pivot,prefixRank_cap] using eq
  · intro hb k h I hn r
    rw [fixed_minor_rank v h I hn]
    exact (bruhat_iff_rankBelow ..).mp hb k r

theorem permMat_mem_opposite_iff [Nontrivial R] (v w : Perm n) :
    permMat (R := R) w ∈ oppositeLocus v ↔ Bruhat v w := by
  constructor
  · intro hm
    apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    let h := min_le_right k n
    have hn := (permMat_pivot (R := R) w h).trans_ne one_ne_zero
    have eq := hm _ h _ hn r
    simpa only [rowCount_pivot,prefixRank_cap] using eq
  · intro hb k h I hn r
    rw [fixed_minor_rank w h I hn]
    exact (bruhat_iff_rankBelow ..).mp hb k r

theorem cover_line_product (z : Perm n) (a b : Fin n) (hab : a < b) (t : R) :
    (∏ j : Fin n, pluckerMinor (rootLine z a b t) (Nat.succ_le_of_lt j.isLt)
      (fun p => (if a ≤ j ∧ j < b then z * Equiv.swap a b else z) (Fin.castLE (Nat.succ_le_of_lt j.isLt) p))) =
        t ^ (b.val - a.val) := by
  classical
  have term (j : Fin n) : pluckerMinor (rootLine z a b t) (Nat.succ_le_of_lt j.isLt)
      (fun p => (if a ≤ j ∧ j < b then z * Equiv.swap a b else z) (Fin.castLE (Nat.succ_le_of_lt j.isLt) p)) =
        if j ∈ Finset.Ico a b then t else 1 := by
    by_cases cond : a ≤ j ∧ j < b
    · simp only [cond,Finset.mem_Ico]
      apply rootLine_changed_minor
      · exact Nat.lt_succ_of_le cond.1
      · exact cond.2
    · simp only [cond,if_false,Finset.mem_Ico]
      exact rootLine_base_minor z a b hab t _
  simp_rw [term]
  rw [Fintype.prod_ite_mem (Finset.Ico a b) (fun _ => t),Finset.prod_const,Fin.card_Ico]


theorem lowerPivots_mem_opposite {A : Sq n R} {v : Perm n} (hp : lowerPivots v A) : A ∈ oppositeLocus v := by
  classical
  intro k h I hn r
  rw [pluckerMinor,Matrix.det_apply] at hn
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have bound (j : Fin k) : v (Fin.castLE h j) ≤ I (σ j) := by
    by_contra! hg
    have hz : ∏ i, A.submatrix I (Fin.castLE h) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hp.2 _ _ hg)
    exact hs (by rw [hz,smul_zero])
  rw [← rowCount_pivot v h]
  calc
    rowCount I r = ∑ j : Fin k, (if (I (σ j)).val < r then (1:ℤ) else 0) :=
      (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (v (Fin.castLE h j)).val ≤ (I (σ j)).val := bound j
      dsimp only
      split_ifs <;> omega

theorem lowerPivots_minor {A : Sq n R} {v : Perm n} (hp : lowerPivots v A) (h : k ≤ n) :
    pluckerMinor A h (fun j => v (Fin.castLE h j)) = 1 := by
  let row := fun j : Fin k => v (Fin.castLE h j)
  let M := A.submatrix row (Fin.castLE h)
  let ord : LinearOrder (Fin k) := LinearOrder.lift' row (v.injective.comp (Fin.castLE_injective h))
  have tri : @Matrix.IsLowerTriangular (Fin k) R _ ord.toLT M := fun _ _ ht => hp.2 _ _ ht
  have diag (i : Fin k) : M i i = 1 := hp.1 _
  change M.det = 1
  rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ ord M tri]
  simp [diag]


/-- Rational specializations separate every nonzero element of the coordinate ring.
Adjoining an inverse forces the specialization to stay in its principal open set. -/
theorem range_point_avoiding {d : ℕ} {ι : Type} [Finite ι] (φ : MvPolynomial ι ℚ →ₐ[ℚ] ChartField d)
    (p : MvPolynomial ι ℚ) (hp : φ p ≠ 0) : ∃ η : φ.range →ₐ[ℚ] ℚ, η (φ.rangeRestrict p) ≠ 0 := by
  let xs : Option ι → ChartField d := fun j => j.elim (φ p)⁻¹ (fun i => φ (MvPolynomial.X i))
  let ψ := MvPolynomial.aeval (R := ℚ) xs
  have cmp : ψ.comp (MvPolynomial.rename (R := ℚ) some) = φ := by
    ext i
    simp [ψ,xs]
  have sub : φ.range ≤ ψ.range := by
    rintro _ ⟨q,rfl⟩
    exact ⟨_,DFunLike.congr_fun cmp q⟩
  let inc := Subalgebra.inclusion sub
  obtain ⟨e⟩ := range_has_rational_point ψ
  let a := inc (φ.rangeRestrict p)
  let b := ψ.rangeRestrict (MvPolynomial.X none)
  have ab : a * b = 1 := by
    apply Subtype.ext
    change φ p * ψ (MvPolynomial.X none) = 1
    simp [ψ,xs,hp]
  refine ⟨e.comp inc,?_⟩
  change e a ≠ 0
  intro zero
  have eq := congrArg e ab
  simp [zero] at eq

theorem mem_chartKer_iff_vanishes {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d)
    (p : MvPolynomial (Entry n) ℚ) : p ∈ RingHom.ker φ.toRingHom ↔
      ∀ G ∈ chartPoints φ.rangeRestrict, MvPolynomial.eval (entries G) p = 0 := by
  constructor
  · intro hp G hG
    obtain ⟨_,η,eq⟩ := hG
    have comp : η.comp φ.rangeRestrict = MvPolynomial.aeval (entries G) := by ext i; simpa using eq i
    have hz : φ.rangeRestrict p = 0 := Subtype.ext (show φ p = 0 from hp)
    change MvPolynomial.aeval (entries G) p = 0
    rw [← comp,AlgHom.comp_apply,hz,map_zero]
  · intro vanish
    change φ p = 0
    by_contra hn
    obtain ⟨η,ne⟩ := range_point_avoiding φ p hn
    let x (i : Entry n) := η (φ.rangeRestrict (MvPolynomial.X i))
    have ev (i : Entry n) : entries (upperMatrix x) i = x i := by simp [entries,upperMatrix,i.2]
    have atPoint : upperMatrix x ∈ chartPoints φ.rangeRestrict :=
      ⟨⟨fun i => by simp [upperMatrix],fun i j h => by simp [upperMatrix,h.asymm,h.ne']⟩,η,fun i => (ev i).symm⟩
    have comp : η.comp φ.rangeRestrict = MvPolynomial.aeval (entries (upperMatrix x)) := by ext i; simp [ev,x]
    exact ne ((DFunLike.congr_fun comp p).trans (vanish _ atPoint))


/-- Pivot columns in the unique reduced representative of an ordinary cell. -/
def cellFrame (w : Perm n) (C : Sq n R) : Prop :=
  (∀ j, C (w j) j = 1) ∧ (∀ j r, w j < r → C r j = 0) ∧ ∀ j i, i < j → C (w i) j = 0

def chartCell {K : Type} [Field K] (w : Perm n) (A : Sq n K) : Prop :=
  ∃ C B : Sq n K, cellFrame w C ∧ B.IsUpperTriangular ∧ B.det ≠ 0 ∧ A = C * B

private def frameNext (C : Sq n R) (a b : Fin n) (t : R) : Sq n R :=
  (C * Matrix.transvection a b t).submatrix id (Equiv.swap a b)

private theorem frameNext_spec {w : Perm n} {C : Sq n R} (hC : cellFrame w C)
    {a b : Fin n} (adj : b.val = a.val + 1) (asc : w a < w b) (t : R) :
    cellFrame (w * Equiv.swap a b) (frameNext C a b t) := by
  have ab : a < b := show a.val < b.val by omega
  have newA (r) : frameNext C a b t r a = C r b + t * C r a := by simp [frameNext]
  have newB (r) : frameNext C a b t r b = C r a := by simp [frameNext,ab.ne]
  have rest (r j) (ha : j ≠ a) (hb : j ≠ b) : frameNext C a b t r j = C r j := by
    simp [frameNext,Equiv.swap_apply_of_ne_of_ne ha hb,hb]
  obtain ⟨diag,below,earlier⟩ := hC
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases ha : j = a
    · subst j; simp [newA,diag,below _ _ asc]
    by_cases hb : j = b
    · subst j; simp [newB,diag]
    · simp [rest _ _ ha hb,Equiv.swap_apply_of_ne_of_ne ha hb,diag]
  · intro j r hr
    by_cases ha : j = a
    · subst j; simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left] at hr
      simp [newA,below _ _ hr,below _ _ (asc.trans hr)]
    by_cases hb : j = b
    · subst j; exact (newB r).trans (below _ _ (by simpa using hr))
    · exact (rest _ _ ha hb).trans (below _ _ (by simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hr))
  · intro j i hij
    by_cases ja : j = a
    · subst j
      have ib : i ≠ b := (hij.trans ab).ne
      simp [Equiv.swap_apply_of_ne_of_ne hij.ne ib,newA,earlier _ _ hij,earlier _ _ (hij.trans ab)]
    by_cases jb : j = b
    · subst j
      by_cases ia : i = a
      · subst i; simp [newB,below _ _ asc]
      · have lt : i < a := by
          change i.val < a.val
          have := Fin.val_ne_of_ne ia
          change i.val < b.val at hij
          omega
        simp [newB,Equiv.swap_apply_of_ne_of_ne ia hij.ne,earlier _ _ lt]
    · rw [rest _ _ ja jb,Equiv.Perm.mul_apply]
      apply earlier
      by_cases ia : i = a
      · subst i
        rw [Equiv.swap_apply_left]
        have := Fin.val_ne_of_ne jb
        change b.val < j.val
        change a.val < j.val at hij
        omega
      by_cases ib : i = b
      · subst i; simpa using ab.trans hij
      · simpa [Equiv.swap_apply_of_ne_of_ne ia ib] using hij


private def frameProduct {K : Type} [Field K] (w : Perm n) (A C B : Sq n K) : Prop :=
  cellFrame w C ∧ B.IsUpperTriangular ∧ B.det ≠ 0 ∧ A = C * B

private def frameCoeff {K : Type} [Field K] (D : Sq n K) (a b : Fin n) := D a a / D b a

private def coeffNext {K : Type} [Field K] (D : Sq n K) (a b : Fin n) :=
  (Matrix.transvection a b (-(frameCoeff D a b)) * D).submatrix (Equiv.swap a b) id

private theorem frameNext_factor {K : Type} [Field K] {C D : Sq n K} {w : Perm n} {a b : Fin n}
    (adj : b.val = a.val + 1) (asc : w a < w b) (frame : cellFrame w C)
    (nz : D b a ≠ 0) (det : D.det ≠ 0)
    (almost : ∀ i j, j < i → ¬ (i = b ∧ j = a) → D i j = 0) :
    frameProduct (w * Equiv.swap a b) (C * D) (frameNext C a b (frameCoeff D a b)) (coeffNext D a b) := by
  let t := D a a / D b a
  let T := Matrix.transvection a b (-t) * D
  let s := Equiv.swap a b
  let H := T.submatrix s id
  have ab : a < b := show a.val < b.val by omega
  have ha (j) : H a j = D b j := by simp [H,T,s,ab.ne']
  have hb (j) : H b j = D a j - t * D b j := by simp [H,T,s,sub_eq_add_neg]
  have hr (i j) (ia : i ≠ a) (ib : i ≠ b) : H i j = D i j := by
    simp [H,T,s,Equiv.swap_apply_of_ne_of_ne ia ib,ia]
  change cellFrame _ _ ∧ H.IsUpperTriangular ∧ H.det ≠ 0 ∧ _ = _ * H
  refine ⟨frameNext_spec frame adj asc t,?_,?_,?_⟩
  · intro i j h
    change j < i at h
    by_cases ia : i = a
    · subst i
      exact (ha j).trans (almost _ _ (h.trans ab) (by simp [h.ne]))
    by_cases ib : i = b
    · subst i
      by_cases ja : j = a
      · subst j; rw [hb]; simp [t,nz]
      have ja' : j < a := by
        have := Fin.val_ne_of_ne ja
        change j.val < b.val at h
        change j.val < a.val
        omega
      rw [hb,almost _ _ ja' (by simp [ab.ne]),almost _ _ h (by simp [ja]),mul_zero,sub_zero]
    · exact (hr _ _ ia ib).trans (almost i j h (by simp [ib]))
  · change (T.submatrix s id).det ≠ 0
    rw [Matrix.det_permute]
    apply mul_ne_zero (by simp [s,ab.ne])
    simpa [T,Matrix.det_mul,ab.ne] using det
  · unfold frameNext
    change C * D = _ * T.submatrix s id
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    dsimp only [T]
    change C * D = (C * Matrix.transvection a b t) * (Matrix.transvection a b (-t) * D)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.transvection a b t),Matrix.transvection_mul_transvection_same _ _ ab.ne,
      add_neg_cancel,Matrix.transvection_zero,Matrix.one_mul]

private theorem column_step_exact {K : Type} [Field K] {C B : Sq n K} {w : Perm n} {a b : Fin n}
    (adj : b.val = a.val + 1) (asc : w a < w b) (frame : cellFrame w C)
    (upper : B.IsUpperTriangular) (det : B.det ≠ 0) :
    (let D := B.submatrix id (Equiv.swap a b)
     frameProduct (w * Equiv.swap a b) ((C * B).submatrix id (Equiv.swap a b))
       (frameNext C a b (frameCoeff D a b)) (coeffNext D a b)) ∧
    ∀ t : K, t ≠ 0 → let D := B * Matrix.transvection b a t
      frameProduct (w * Equiv.swap a b) ((C * B) * Matrix.transvection b a t)
        (frameNext C a b (frameCoeff D a b)) (coeffNext D a b) := by
  have ab : a < b := show a.val < b.val by omega
  have diag (j) : B j j ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular upper] at det
    exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
  constructor
  · have eq : (C * B).submatrix id (Equiv.swap a b) = C * B.submatrix id (Equiv.swap a b) :=
      Matrix.submatrix_mul C B id id _ Function.bijective_id
    rw [eq]
    apply frameNext_factor adj asc frame
    · simpa using diag b
    · rw [Matrix.det_permute']; exact mul_ne_zero (by simp [ab.ne]) det
    · intro i j h exc
      by_cases ja : j = a
      · subst j
        have ne : i ≠ b := fun he => exc ⟨he,rfl⟩
        have lt : b < i := by
          have := Fin.val_ne_of_ne ne
          change a.val < i.val at h
          change b.val < i.val
          omega
        simpa using upper lt
      by_cases jb : j = b
      · subst j; simpa using upper (ab.trans h)
      · simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using upper h
  · intro t ht
    rw [Matrix.mul_assoc]
    apply frameNext_factor adj asc frame
    · simp [upper ab,ht,diag]
    · simpa [Matrix.det_mul,ab.ne'] using det
    · intro i j h exc
      by_cases ja : j = a
      · subst j
        have ne : i ≠ b := fun he => exc ⟨he,rfl⟩
        have lt : b < i := by
          have := Fin.val_ne_of_ne ne
          change a.val < i.val at h
          change b.val < i.val
          omega
        simp [upper h,upper lt]
      · simp [ja,upper h]


private theorem fold_finRange_invariant {α : Type} (f : α → Fin n → α) (init : α)
    (P : ℕ → α → Prop) (h0 : P 0 init) (step : ∀ i x, P i.val x → P (i.val+1) (f x i)) :
    P n ((List.finRange n).foldl f init) := by
  have inv (s : ℕ) (hs : s ≤ n) : P s (((List.finRange n).take s).foldl f init) := by
    induction s with
    | zero => simpa using h0
    | succ s ih =>
      have lt : s < (List.finRange n).length := by simpa using hs
      rw [List.take_succ_eq_append_getElem lt,List.foldl_append]
      have ix : (List.finRange n)[s] = (⟨s,by omega⟩ : Fin n) := by
        apply Fin.ext
        simp
      simp only [List.foldl_cons,List.foldl_nil,ix]
      exact step ⟨s,by omega⟩ _ (ih (by omega))
  simpa only [List.take_of_length_le (show (List.finRange n).length ≤ n by simp)] using inv n le_rfl

private def tailColumn {K : Type} [Field K] (C B : Sq n K) (j r : Fin n) (s : ℕ) :=
  ∑ i : Fin n, if s ≤ i.val then C r i * B i j else 0

private theorem tailColumn_next {K : Type} [Field K] (C B : Sq n K) (j r i : Fin n) :
    tailColumn C B j r i.val = tailColumn C B j r (i.val+1) + C r i * B i j := by
  have eq (l : Fin n) : (if i.val ≤ l.val then C r l * B l j else 0) =
      (if i.val+1 ≤ l.val then C r l * B l j else 0) + (if l = i then C r i * B i j else 0) := by
    by_cases h : l = i
    · subst l; simp
    · have ne := Fin.val_ne_of_ne h
      by_cases le : i.val ≤ l.val
      · have lt : i.val+1 ≤ l.val := by omega
        simp [h,lt,le]
      · have lt : ¬ i.val+1 ≤ l.val := by omega
        simp [h,lt,le]
  simp only [tailColumn,eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem tailColumn_pivot {K : Type} [Field K] {C : Sq n K} {w : Perm n} (frame : cellFrame w C)
    (B : Sq n K) (j i : Fin n) : tailColumn C B j (w i) i.val = B i j := by
  unfold tailColumn
  rw [Finset.sum_eq_single i]
  · simp [frame.1]
  · intro l _ hl
    by_cases h : i.val ≤ l.val
    · have lt : i < l := lt_of_le_of_ne h hl.symm
      simp [h,frame.2.2 _ _ lt]
    · simp [h]
  · simp

private theorem tailColumn_diag {K : Type} [Field K] (C B : Sq n K) (hB : B.IsUpperTriangular)
    (j r : Fin n) : tailColumn C B j r j.val = C r j * B j j := by
  unfold tailColumn
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    by_cases h : j.val ≤ l.val
    · have lt : j < l := lt_of_le_of_ne h hl.symm
      simp [h,hB lt]
    · simp [h]
  · simp

private def elimCol {K : Type} [Field K] (w : Perm n) (j : Fin n) (N : Sq n K) (i : Fin n) :=
  if i < j then N.updateCol j (fun r => N r j - N (w i) j * N r i) else N

private theorem elimCol_result {K : Type} [Field K] {w : Perm n} {C B M : Sq n K}
    (j : Fin n) (frame : cellFrame w C) (upper : B.IsUpperTriangular)
    (prev : ∀ r i, M r i = if i < j then C r i else (C * B) r i) :
    let T := (List.finRange n).foldl (elimCol w j) M
    (∀ r, T r j = C r j * B j j) ∧ ∀ r l, l ≠ j → T r l = M r l := by
  let P (s : ℕ) (N : Sq n K) := (∀ r, N r j = tailColumn C B j r (min s j.val)) ∧
    ∀ r l, l ≠ j → N r l = M r l
  have start : P 0 M := ⟨fun r => by simp [prev,tailColumn,Matrix.mul_apply],fun _ _ _ => rfl⟩
  have step (i : Fin n) (N : Sq n K) (hp : P i.val N) : P (i.val+1) (elimCol w j N i) := by
    by_cases h : i < j
    · refine ⟨?_,fun r l hl => by simpa [elimCol,h,hl] using hp.2 r l hl⟩
      intro r
      have hh : i.val+1 ≤ j.val := h
      have now (a) : N a j = tailColumn C B j a i.val := by simpa [min_eq_left (show i.val ≤ j.val from h.le)] using hp.1 a
      have old : N r i = C r i := by rw [hp.2 r i h.ne,prev,if_pos h]
      simp only [elimCol,if_pos h,Matrix.updateCol_self,now,old,tailColumn_pivot frame,min_eq_left hh]
      rw [tailColumn_next C B j r i]
      ring
    · have le : j.val ≤ i.val := le_of_not_gt h
      simpa only [P,elimCol,if_neg h,min_eq_right le,min_eq_right (Nat.le_succ_of_le le)] using hp
  have inv := fold_finRange_invariant _ _ P start step
  exact ⟨fun r => by simpa only [min_eq_right j.isLt.le,tailColumn_diag C B upper] using inv.1 r,inv.2⟩

theorem echelon_of_cellFrame {K : Type} [Field K] {w : Perm n} {C B : Sq n K}
    (frame : cellFrame w C) (upper : B.IsUpperTriangular) (det : B.det ≠ 0) :
    echelon w (C * B) = C.submatrix id w.symm := by
  let step (M : Sq n K) (j : Fin n) :=
    let T := (List.finRange n).foldl (elimCol w j) M
    T.updateCol j (fun r => T r j / T (w j) j)
  let P (s : ℕ) (M : Sq n K) := ∀ r i, M r i = if i.val < s then C r i else (C * B) r i
  have init : P 0 (C * B) := fun _ _ => by simp
  have next (j : Fin n) (M : Sq n K) (hp : P j.val M) : P (j.val+1) (step M j) := by
    obtain ⟨col,other⟩ := elimCol_result j frame upper hp
    intro r i
    by_cases e : i = j
    · subst i
      have diag : B j j ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular upper] at det
        exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
      simp [step,col,frame.1,diag]
    · have iff : i.val < j.val+1 ↔ i.val < j.val := by have := Fin.val_ne_of_ne e; omega
      simp only [step,Matrix.updateCol_ne e,other r i e,iff]
      exact hp r i
  have result := fold_finRange_invariant step _ P init next
  change ((List.finRange n).foldl step (C * B)).submatrix id w.symm = _
  congr 1
  ext r j
  simpa [j.isLt] using result r j

theorem chartCell_echelon_unitUpper {K : Type} [Field K] {A : Sq n K} {w : Perm n}
    (ha : chartCell w A) : UnitUpper (echelon w A) := by
  obtain ⟨C,B,frame,upper,det,rfl⟩ := ha
  rw [echelon_of_cellFrame frame upper det]
  exact ⟨fun i => by simpa using frame.1 (w.symm i),fun i j h => frame.2.1 _ _ (by simpa using h)⟩


private def definedOver {K : Type} [Field K] (E : Subfield K) (A : Sq n K) := ∀ i j, A i j ∈ E

private theorem recover_frame {K : Type} [Field K] {C : Sq n K} {w : Perm n} {a b : Fin n} {t : K}
    (ab : a < b) (frame : cellFrame w C) (E : Subfield K) (he : definedOver E (frameNext C a b t)) :
    t ∈ E ∧ definedOver E C := by
  have ha (r) : C r b + t * C r a ∈ E := by simpa [frameNext] using he r a
  have hb (r) : C r a ∈ E := by simpa [frameNext,ab.ne] using he r b
  have ht : t ∈ E := by simpa [frame.2.2 _ _ ab,frame.1] using ha (w a)
  refine ⟨ht,fun r j => ?_⟩
  by_cases ja : j = a
  · subst j; exact hb r
  by_cases jb : j = b
  · subst j
    simpa using E.sub_mem (ha r) (E.mul_mem ht (hb r))
  · simpa [frameNext,Equiv.swap_apply_of_ne_of_ne ja jb,jb] using he r j

private theorem coeffNext_over {K : Type} [Field K] (E : Subfield K) {D : Sq n K} {a b : Fin n}
    (he : definedOver E D) (ht : frameCoeff D a b ∈ E) : definedOver E (coeffNext D a b) := by
  intro i j
  change (Matrix.transvection a b (-(frameCoeff D a b)) * D) ((Equiv.swap a b) i) j ∈ E
  by_cases h : (Equiv.swap a b) i = a
  · rw [h,Matrix.transvection_mul_apply_same]
    exact E.add_mem (he _ _) (E.mul_mem (E.neg_mem ht) (he _ _))
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ h]
    exact he _ _

private def recoveredChart {d : ℕ} (w : Perm n) (A : Sq n (ChartField d)) (off stop : ℕ) :=
  ∃ C B, frameProduct w A C B ∧ ∀ E : Subfield (ChartField d), definedOver E C →
    definedOver E B ∧ ∀ j, off ≤ j → j < stop → parameter d j ∈ E

private theorem recovered_step {d : ℕ} {S : Sq n (ChartField d) × ℕ} {off : ℕ} {w : Perm n}
    (i : Fin (n-1)) (take : Bool) (asc : w (adjacentPositions i).1 < w (adjacentPositions i).2)
    (prev : recoveredChart w S.1 off S.2) (budget : (colStep S (i,take)).2 ≤ d) :
    recoveredChart (w * adjSwap i) (colStep S (i,take)).1 off (colStep S (i,take)).2 := by
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have ab : a < b := Nat.lt_succ_self i.val
  obtain ⟨C,B,⟨frame,upper,det,eq⟩,recov⟩ := prev
  have fact := column_step_exact (a := a) (b := b) rfl asc frame upper det
  cases take with
  | true =>
    let D := B.submatrix id (Equiv.swap a b)
    refine ⟨frameNext C a b (frameCoeff D a b),coeffNext D a b,?_,?_⟩
    · change frameProduct _ (S.1.submatrix id (Equiv.swap a b)) _ _
      rw [eq]
      exact fact.1
    · intro E he
      obtain ⟨hx,hc⟩ := recover_frame ab frame E he
      obtain ⟨hb,params⟩ := recov E hc
      exact ⟨coeffNext_over E (fun r j => hb r ((Equiv.swap a b) j)) hx,params⟩
  | false =>
    let t := parameter d S.2
    have nz : t ≠ 0 := by
      change S.2 + 1 ≤ d at budget
      simp only [t,parameter,dif_pos (show S.2 < d from budget)]
      exact fun e => MvPolynomial.X_ne_zero _ ((IsFractionRing.injective _ _) (e.trans (map_zero _).symm))
    let D := B * Matrix.transvection b a t
    let x := frameCoeff D a b
    have eqStep : (colStep S (i,false)).1 = (C * B) * Matrix.transvection b a t := by
      rw [← eq]
      ext r j
      by_cases h : j = a
      · subst j; simp [a,b,t,colStep]
      · change j ≠ (adjacentPositions i).1 at h
        simp [colStep,a,b,h]
    refine ⟨frameNext C a b x,coeffNext D a b,eqStep ▸ fact.2 t nz,?_⟩
    intro E he
    obtain ⟨hx,hc⟩ := recover_frame ab frame E he
    obtain ⟨hb,params⟩ := recov E hc
    have diag (j) : B j j ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular upper] at det
      exact (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
    have recover : B a a / (x * B b b - B a b) = t := by
      dsimp only [x,frameCoeff,D]
      rw [Matrix.mul_transvection_apply_same,Matrix.mul_transvection_apply_same,upper ab,zero_add]
      field_simp [nz,diag]
      ring
    have ht : t ∈ E := recover ▸ E.div_mem (hb a a) (E.sub_mem (E.mul_mem hx (hb b b)) (hb a b))
    refine ⟨coeffNext_over E ?_ hx,?_⟩
    · intro r j
      by_cases h : j = a
      · subst j
        simpa [D] using E.add_mem (hb r a) (E.mul_mem ht (hb r b))
      · simpa [D,h] using hb r j
    · intro j low hi
      change j < S.2+1 at hi
      by_cases hj : j = S.2
      · subst j; exact ht
      · exact params j low (by omega)

private theorem chartColumns_recovered_of_word {d : ℕ} (l : List (Fin (n-1) × Bool)) (w : Perm n)
    (red : IsReducedWordFor (l.map Prod.fst) w) (off : ℕ) (budget : (chartColumns (d := d) l off).2 ≤ d) :
    recoveredChart w (chartColumns (d := d) l off).1 off (chartColumns (d := d) l off).2 := by
  induction l using List.reverseRecOn generalizing w with
  | nil =>
    have ew : w = 1 := red.1.symm
    subst w
    have frame : cellFrame (1 : Perm n) (1 : Sq n (ChartField d)) := by
      exact ⟨fun j => Matrix.one_apply_eq j,fun j r h => Matrix.one_apply_ne (show r ≠ j from h.ne'),
        fun j i h => Matrix.one_apply_ne (show i ≠ j from h.ne)⟩
    refine ⟨1,1,⟨frame,fun i j h => by simp [show i ≠ j from h.ne'],by simp,by simp [chartColumns]⟩,?_⟩
    intro E he
    exact ⟨he,fun j low hi => (Nat.not_lt_of_le low hi).elim⟩
  | append_singleton l s ih =>
    obtain ⟨i,t⟩ := s
    let p := wordProduct (l.map Prod.fst)
    have ew : w = p * adjSwap i := by simpa [p] using red.1.symm
    subst w
    have le := inversionLength_wordProduct_le (l.map Prod.fst)
    have bound : inversionLength p ≤ l.length := by simpa [p] using le
    have len : l.length+1 = inversionLength (p * adjSwap i) := by simpa using red.2
    have hn : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by simp [adjacentPositions,Fin.ext_iff]
    have asc : p (adjacentPositions i).1 < p (adjacentPositions i).2 := by
      rcases lt_or_gt_of_ne (p.injective.ne hn) with h | h
      · exact h
      · have := inversionLength_right_adjSwap_down _ _ h
        omega
    have rise := inversionLength_right_adjSwap_up _ _ asc
    have pr : IsReducedWordFor (l.map Prod.fst) p := ⟨rfl,by simp; omega⟩
    rw [chartColumns_snoc] at budget ⊢
    apply recovered_step i t asc _ budget
    apply ih p pr
    cases t <;> simp [colStep] at budget <;> omega

theorem chartColumns_cell {v w : Perm n} (hv : Bruhat v w) (d off : ℕ)
    (budget : off + (inversionLength w - inversionLength v) ≤ d) :
    chartCell w (chartColumns (d := d) (markedWord v (chartWord w)) off).1 := by
  have red : IsReducedWordFor ((markedWord v (chartWord w)).map Prod.fst) w := by
    rw [(markedWord_full hv).2.1]
    simpa [chartWord,exists_reducedWord] using (exists_reducedWord w).choose_spec
  obtain ⟨C,B,frame,_⟩ := chartColumns_recovered_of_word _ w red off (by simpa only [chartColumns_offset hv] using budget)
  exact ⟨C,B,frame⟩

theorem echelon_unitUpper {v w : Perm n} (hv : Bruhat v w) (d off : ℕ)
    (budget : off + (inversionLength w - inversionLength v) ≤ d) :
    UnitUpper (echelon w (chartColumns (d := d) (markedWord v (chartWord w)) off).1) :=
  chartCell_echelon_unitUpper (chartColumns_cell hv d off budget)

theorem chartCell_right_equivalent {K : Type} [Field K] {A : Sq n K} {w : Perm n} (hA : chartCell w A) :
    ∃ B : Sq n K, B.IsUpperTriangular ∧ B.det ≠ 0 ∧ A = (echelon w A).submatrix id w * B := by
  obtain ⟨C,B,frame,upper,det,rfl⟩ := hA
  refine ⟨B,upper,det,?_⟩
  rw [echelon_of_cellFrame frame upper det]
  congr 1
  ext i j
  simp

theorem chartCell_pivot_ne_zero {K : Type} [Field K] {A : Sq n K} {w : Perm n} (ha : chartCell w A)
    (h : k ≤ n) : pluckerMinor A h (fun i => w (Fin.castLE h i)) ≠ 0 := by
  obtain ⟨C,B,frame,upper,det,rfl⟩ := ha
  let c := Fin.castLE h
  let M := C.submatrix (fun j => w (c j)) c
  have tri : M.IsLowerTriangular := fun _ _ ht => frame.2.2 _ _ ht
  have diag (i : Fin k) : M i i = 1 := frame.1 _
  have one : M.det = 1 := by simp [Matrix.det_of_isLowerTriangular _ tri,diag]
  rw [pluckerMinor_mul_upper _ _ upper,show pluckerMinor C h (fun i => w (Fin.castLE h i)) = 1 from one,one_mul]
  rw [Matrix.det_of_isUpperTriangular upper] at det
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)


private theorem mul_generated_upper {B : Sq n R} (h : B ∈ adjacentGenerated n R) :
    ∀ A : Sq n R, UnitUpper A → UnitUpper (A * B) := by
  induction h using Submonoid.closure_induction with
  | one => simp
  | mem x hx =>
    obtain ⟨i,j,c,adj,rfl⟩ := hx
    exact fun _ hA => hA.transvection (show i.val < j.val by omega) c
  | mul x y _ _ hx hy =>
    intro A hA
    rw [← Matrix.mul_assoc]
    exact hy _ (hx _ hA)

theorem UnitUpper.mul {A B : Sq n R} (ha : UnitUpper A) (hb : UnitUpper B) : UnitUpper (A * B) :=
  mul_generated_upper (unitUpper_generated B hb) A ha

theorem UnitUpper.inv {K : Type} [Field K] {A : Sq n K} (ha : UnitUpper A) : UnitUpper A⁻¹ := by
  obtain ⟨B,hb,eq⟩ := generated_inverse (unitUpper_generated A ha)
  rw [Matrix.inv_eq_right_inv eq]
  have one : UnitUpper (1 : Sq n K) := ⟨fun _ => by simp,fun _ _ h => by simp [h.ne']⟩
  simpa using mul_generated_upper hb 1 one

theorem transporter_unitUpper {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) : UnitUpper (transporter u v w) := by
  let d := chartDim u v w
  let s := (chartColumns (d := d) (markedWord v (chartWord w)) 0).2
  have count := chart_parameter_count hu hv
  change (chartColumns (d := d) (markedWord u (chartWord w)) s).2 + _ = d at count
  rw [chartColumns_offset hu] at count
  have bound : s + (inversionLength w - inversionLength u) ≤ d := by omega
  have vs : s = 0 + (inversionLength w - inversionLength v) := chartColumns_offset hv 0
  exact ((echelon_unitUpper hv d 0 (by omega)).mul (stabilizerChart_unitUpper _ _ _)).mul
    (echelon_unitUpper hu d s bound).inv

theorem cellFrame_mem_schubert {C : Sq n R} {w : Perm n} (hc : cellFrame w C) : C ∈ schubertLocus w := by
  intro k h I hn r
  rw [pluckerMinor,Matrix.det_apply] at hn
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have bound (j : Fin k) : I (σ j) ≤ w (Fin.castLE h j) := by
    by_contra! hg
    have hz : ∏ i, C.submatrix I (Fin.castLE h) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hc.2.1 _ _ hg)
    exact hs (by rw [hz,smul_zero])
  rw [← rowCount_pivot w h]
  calc
    _ ≤ ∑ j : Fin k, (if (I (σ j)).val < r then (1:ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (I (σ j)).val ≤ (w (Fin.castLE h j)).val := bound j
      dsimp only
      split_ifs <;> omega
    _ = _ := Fintype.sum_equiv σ _ _ fun _ => rfl

theorem chartColumns_richardson {v w : Perm n} (hv : Bruhat v w) (d off : ℕ)
    (budget : off + (inversionLength w - inversionLength v) ≤ d) :
    (chartColumns (d := d) (markedWord v (chartWord w)) off).1 ∈ richardsonLocus v w := by
  refine ⟨?_,lowerPivots_mem_opposite (chartColumns_lowerPivots hv d off)⟩
  obtain ⟨C,B,hc,hB,_,eq⟩ := chartColumns_cell hv d off budget
  rw [eq]
  intro k h I hn r
  rw [pluckerMinor_mul_upper _ _ hB] at hn
  exact cellFrame_mem_schubert hc k h I (left_ne_zero_of_mul hn) r


/-- Every skipped parameter is a rational function of the echelon flag entries.
Any subfield containing those entries contains the whole parameter block. -/
theorem chartColumns_recover_parameters {v w : Perm n} (hv : Bruhat v w) (d off : ℕ)
    (budget : off + (inversionLength w - inversionLength v) ≤ d) (E : Subfield (ChartField d))
    (known : ∀ i j, echelon w (chartColumns (d := d) (markedWord v (chartWord w)) off).1 i j ∈ E)
    {k : ℕ} (low : off ≤ k) (high : k < off + (inversionLength w - inversionLength v)) : parameter d k ∈ E := by
  let l := markedWord v (chartWord w)
  have red : IsReducedWordFor (l.map Prod.fst) w := by
    dsimp only [l]
    rw [(markedWord_full hv).2.1]
    simpa [chartWord,exists_reducedWord] using (exists_reducedWord w).choose_spec
  have stop : (chartColumns (d := d) l off).2 = _ := chartColumns_offset hv off
  obtain ⟨C,B,⟨frame,upper,det,eq⟩,recov⟩ := chartColumns_recovered_of_word l w red off (stop ▸ budget)
  change ∀ i j, echelon w (chartColumns (d := d) l off).1 i j ∈ E at known
  rw [eq,echelon_of_cellFrame frame upper det] at known
  exact (recov E (fun i j => by simpa using known i (w j))).2 k low (stop ▸ high)


theorem chartField_eq_of_parameters {d : ℕ} (E : IntermediateField ℚ (ChartField d))
    (hE : ∀ i : Fin d, parameter d i.val ∈ E) : E = ⊤ := by
  let P := MvPolynomial (Fin d) ℚ
  have pol (p : P) : algebraMap P (ChartField d) p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      exact (IsScalarTower.algebraMap_apply ℚ P (ChartField d) c) ▸ E.algebraMap_mem c
    | add a b ha hb => simpa only [map_add] using E.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact E.mul_mem ha (by simpa [parameter,i.isLt,P] using hE i)
  apply top_unique
  intro x _
  obtain ⟨a,b,eq⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors P) x
  rw [← eq,IsFractionRing.mk'_eq_div]
  exact E.div_mem (pol _) (pol _)

/-- The affine echelon coordinates of a single Richardson chart. -/
def flagChartMap (v w : Perm n) :
    MvPolynomial (Fin n × Fin n) ℚ →ₐ[ℚ] ChartField (inversionLength w - inversionLength v) :=
  MvPolynomial.aeval (fun p => echelon w (chartColumns (markedWord v (chartWord w)) 0).1 p.1 p.2)

theorem flagChart_birational {v w : Perm n} (hv : Bruhat v w) :
    IntermediateField.adjoin ℚ ((flagChartMap v w).range : Set (ChartField (inversionLength w - inversionLength v))) = ⊤ := by
  let d := inversionLength w - inversionLength v
  let E := IntermediateField.adjoin ℚ ((flagChartMap v w).range : Set (ChartField (inversionLength w - inversionLength v)))
  apply chartField_eq_of_parameters
  intro i
  apply chartColumns_recover_parameters hv d 0 (by simp [d]) E.toSubfield _ (Nat.zero_le _) (by simp)
  intro r j
  apply IntermediateField.subset_adjoin
  exact ⟨MvPolynomial.X (r,j),by simp [flagChartMap]⟩

theorem flagChart_trdeg {v w : Perm n} (hv : Bruhat v w) :
    Algebra.trdeg ℚ (flagChartMap v w).range = ((inversionLength w - inversionLength v : ℕ) : Cardinal) := by
  let φ := flagChartMap v w
  have eq := adjoin_field_dimension (K := ℚ) (L := ChartField (inversionLength w - inversionLength v))
    (φ.range : Set (ChartField (inversionLength w - inversionLength v)))
  rw [Algebra.adjoin_eq] at eq
  change Algebra.trdeg ℚ φ.range = _
  rw [← eq,show IntermediateField.adjoin ℚ (φ.range : Set (ChartField (inversionLength w - inversionLength v))) = ⊤ from flagChart_birational hv,IntermediateField.topEquiv.trdeg_eq,chart_trdeg]


/-- A nonzero root-line parameter detects both endpoint permutations, even over
a ring containing nilpotents. This applies in particular to first-order tangent vectors. -/
theorem rootLine_schubert_endpoints [Nontrivial R] {z w : Perm n} {a b : Fin n} {t : R}
    (hab : a < b) (asc : z a < z b) (nz : t ≠ 0) (mem : rootLine z a b t ∈ schubertLocus w) :
    Bruhat z w ∧ Bruhat (z * Equiv.swap a b) w := by
  have base (k : ℕ) (hk : k ≤ n) (r : ℕ) : prefixRank w k r ≤ prefixRank z k r := by
    have h := mem k hk _ ((rootLine_base_minor z a b hab t hk).trans_ne one_ne_zero) r
    simpa only [rowCount_pivot] using h
  have other (k : ℕ) (hk : k ≤ n) (r : ℕ) : prefixRank w k r ≤ prefixRank (z * Equiv.swap a b) k r := by
    by_cases h : a.val < k ∧ k ≤ b.val
    · have h' := mem k hk _ ((rootLine_changed_minor z a b t hk h.1 h.2).trans_ne nz) r
      simpa only [rowCount_pivot] using h'
    · have eq := prefixRank_swap_sub z hab asc k r
      rw [if_neg (fun ⟨hl,hu,_⟩ => h ⟨hl,hu⟩)] at eq
      have := base k hk r
      omega
  constructor
  · apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    simpa only [prefixRank_cap] using base (min k n) (min_le_right ..) r
  · apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    simpa only [prefixRank_cap] using other (min k n) (min_le_right ..) r

theorem cover_only_transverse_root [Nontrivial R] {z w : Perm n} (hw : BruhatCover z w)
    {a b : Fin n} (hab : a < b) (asc : z a < z b) {t : R} (ht : t ≠ 0)
    (tangent : rootLine z a b t ∈ schubertLocus w) : z * Equiv.swap a b = w := by
  have below := (rootLine_schubert_endpoints hab asc ht tangent).2
  have lt := (inversionLength_right_swap_up_iff z hab).mpr asc
  obtain ⟨i,j,hij,eq,len⟩ := hw
  exact below.eq_of_length_eq (by have := below.length_le; omega)

theorem rootLine_opposite_endpoints [Nontrivial R] {z v : Perm n} {a b : Fin n} {t : R}
    (hab : a < b) (desc : z b < z a) (nz : t ≠ 0) (mem : rootLine z a b t ∈ oppositeLocus v) :
    Bruhat v z ∧ Bruhat v (z * Equiv.swap a b) := by
  have base (k : ℕ) (hk : k ≤ n) (r : ℕ) : prefixRank z k r ≤ prefixRank v k r := by
    have h := mem k hk _ ((rootLine_base_minor z a b hab t hk).trans_ne one_ne_zero) r
    simpa only [rowCount_pivot] using h
  have other (k : ℕ) (hk : k ≤ n) (r : ℕ) : prefixRank (z * Equiv.swap a b) k r ≤ prefixRank v k r := by
    by_cases h : a.val < k ∧ k ≤ b.val
    · have h' := mem k hk _ ((rootLine_changed_minor z a b t hk h.1 h.2).trans_ne nz) r
      simpa only [rowCount_pivot] using h'
    · have eq := prefixRank_swap_sub (z * Equiv.swap a b) hab (by simpa using desc) k r
      simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at eq
      rw [if_neg (fun ⟨hl,hu,_⟩ => h ⟨hl,hu⟩)] at eq
      have := base k hk r
      omega
  constructor
  · apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    simpa only [prefixRank_cap] using base (min k n) (min_le_right ..) r
  · apply (bruhat_iff_rankBelow ..).mpr
    intro k r
    simpa only [prefixRank_cap] using other (min k n) (min_le_right ..) r

theorem cover_only_opposite_transverse_root [Nontrivial R] {v z : Perm n} (hv : BruhatCover v z)
    {a b : Fin n} (hab : a < b) (desc : z b < z a) {t : R} (ht : t ≠ 0)
    (tangent : rootLine z a b t ∈ oppositeLocus v) : v = z * Equiv.swap a b := by
  have below := (rootLine_opposite_endpoints hab desc ht tangent).2
  have lt := (inversionLength_right_swap_up_iff (z * Equiv.swap a b) hab).mpr (by simpa using desc)
  simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at lt
  obtain ⟨i,j,hij,eq,len⟩ := hv
  exact below.eq_of_length_eq (by have := below.length_le; omega)


private theorem det_with_isolated_column (M : Sq k R) (s : Fin k)
    (col : ∀ i, i ≠ s → M i s = 0) (tri : ∀ i j, i ≠ s → j ≠ s → i < j → M i j = 0)
    (diag : ∀ i, i ≠ s → M i i = 1) : M.det = M s s := by
  let key (i : Fin k) := if i = s then k else i.val
  have inj : Function.Injective key := by
    intro i j h
    have := i.isLt
    have := j.isLt
    unfold key at h
    split_ifs at h <;> omega
  let ord := LinearOrder.lift' key inj
  have lower : @Matrix.IsLowerTriangular (Fin k) R _ ord.toLT M := by
    intro i j h
    change key i < key j at h
    by_cases hj : j = s
    · subst j
      exact col _ (fun e => (e ▸ h).false)
    by_cases hi : i = s
    · subst i
      simp [key,hj] at h
      omega
    · exact tri i j hi hj (by simpa [key,hi,hj] using h)
  rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ ord M lower]
  exact Finset.prod_eq_single s (fun i _ ne => diag i ne) (by simp)

private theorem replaced_pivot_minor {a b : Fin n} (L : Sq n R) (unit : ∀ i, L i i = 1)
    (lower : L.IsLowerTriangular) (h : k ≤ n) (ha : a.val < k) (hb : k ≤ b.val)
    (path : ∀ l t : Fin n, a < l → l < t → t ≤ b → L l a * L t l = 0) :
    (L.submatrix (fun j => Equiv.swap a b (Fin.castLE h j)) (Fin.castLE h)).det = L b a := by
  let c := Fin.castLE h
  let s : Fin k := ⟨a.val,ha⟩
  let M := L.submatrix (fun j => Equiv.swap a b (c j)) c
  let q := fun i : Fin k => if i = s then (1:R) else - L (c i) a
  let v := fun r => ∑ i, q i • M r i
  let N := M.updateCol s v
  have cs : c s = a := rfl
  have cb (i : Fin k) : c i < b := show i.val < b.val from i.isLt.trans_le hb
  have ca (i : Fin k) (ne : i ≠ s) : c i ≠ a := fun e => ne ((Fin.castLE_injective h) (e.trans cs.symm))
  have same (r : Fin k) (ne : r ≠ s) (j) : M r j = L (c r) (c j) := by
    simp [M,Equiv.swap_apply_of_ne_of_ne (ca r ne) (cb r).ne]
  have special (j : Fin k) : M s j = L b (c j) := by simp [M,cs]
  have kill (i : Fin k) (ne : i ≠ s) (t : Fin n) (tb : t ≤ b) (nt : c i ≠ t) :
      q i * L t (c i) = 0 := by
    simp only [q,if_neg ne,neg_mul,neg_eq_zero]
    rcases lt_or_gt_of_ne (ca i ne) with low | high
    · rw [show L (c i) a = 0 from lower low,zero_mul]
    rcases lt_or_gt_of_ne nt with lt | gt
    · exact path _ _ high lt tb
    · rw [show L t (c i) = 0 from lower gt,mul_zero]
  have atS : v s = L b a := by
    unfold v
    rw [Finset.sum_eq_single s]
    · simp [q,special,cs]
    · intro i _ ne
      exact (special i) ▸ kill i ne b le_rfl (cb i).ne
    · simp
  have outside (r : Fin k) (nr : r ≠ s) : v r = 0 := by
    unfold v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s),Finset.sum_eq_single r]
    · simp [q,nr,same r nr,cs,unit]
    · intro i hi ir
      rw [same r nr]
      exact kill i (Finset.ne_of_mem_erase hi) (c r) (cb r).le ((Fin.castLE_injective h).ne ir)
    · simp [nr]
  have original : N.det = M.det := by
    simpa [N,v,q] using Matrix.det_updateCol_sum M s q
  change M.det = _
  rw [← original,det_with_isolated_column N s,show N s s = v s from Matrix.updateCol_self ..,atS]
  · intro i ne
    simpa [N] using outside i ne
  · intro i j hi hj hij
    simp only [N,Matrix.updateCol_ne hj,same i hi]
    exact lower (show c i < c j from hij)
  · intro i ne
    simp [N,ne,same i ne,unit]


private theorem slice_sparse (L : Sq n R) (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular)
    (a b : Fin n) (forbid : ∀ j i : Fin n, j < i → (j,i) ≠ (a,b) → L i j ≠ 0 →
      ∃ (k : ℕ) (h : k ≤ n), j.val < k ∧ k ≤ i.val ∧
        (L.submatrix (fun l => Equiv.swap j i (Fin.castLE h l)) (Fin.castLE h)).det = 0)
    (j i : Fin n) (ji : j < i) (ne : (j,i) ≠ (a,b)) : L i j = 0 := by
  by_contra hn
  obtain ⟨k,h,lo,hi,hz⟩ := forbid j i ji ne hn
  apply hn
  rw [← replaced_pivot_minor L diag lower h lo hi _]
  · exact hz
  · intro l t jl lt ti
    by_cases special : (j,l) = (a,b)
    · have diff : (l,t) ≠ (a,b) := fun h => jl.ne (congrArg Prod.fst (special.trans h.symm))
      rw [slice_sparse L diag lower a b forbid l t lt diff,mul_zero]
    · rw [slice_sparse L diag lower a b forbid j l jl special,zero_mul]
termination_by i.val - j.val
decreasing_by all_goals simp only [Fin.lt_def,Fin.le_def] at *; omega

private theorem swap_rank_off {z : Perm n} {a b : Fin n} (ab : a < b) (k r : ℕ) (off : ¬(a.val < k ∧ k ≤ b.val)) :
    prefixRank (z * Equiv.swap a b) k r = prefixRank z k r := by
  rcases lt_or_gt_of_ne (z.injective.ne ab.ne) with h | h
  · have eq := prefixRank_swap_sub z ab h k r
    rw [if_neg (fun ⟨p,q,_⟩ => off ⟨p,q⟩)] at eq
    omega
  · have eq := prefixRank_swap_sub (z * Equiv.swap a b) ab (by simpa using h) k r
    simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at eq
    rw [if_neg (fun ⟨p,q,_⟩ => off ⟨p,q⟩)] at eq
    omega

private theorem same_swap {z : Perm n} {j i a b : Fin n} (ji : j < i) (ab : a < b)
    (eq : z * Equiv.swap j i = z * Equiv.swap a b) : (j,i) = (a,b) := by
  obtain ⟨rfl,rfl⟩ := cover_positions_unique ji ab eq
  rfl

/-- On the normal slice at a cover the rank equations allow exactly one
matrix entry. The argument is valid over arbitrary commutative rings. -/
theorem schubert_cover_normal_slice {z w : Perm n} {a b : Fin n} (ab : a < b)
    (eq : w = z * Equiv.swap a b) (len : inversionLength w = inversionLength z + 1)
    (L : Sq n R) (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular)
    (normal : ∀ i j, j < i → z i < z j → L i j = 0)
    (mem : L.submatrix z.symm id ∈ schubertLocus w) (j i : Fin n) (ji : j < i) (ne : (j,i) ≠ (a,b)) :
    L i j = 0 := by
  have zw := (bruhat_iff_rankBelow z w).mp (.single ⟨a,b,ab,eq,len⟩)
  apply slice_sparse L diag lower a b _ j i ji ne
  intro l t lt diff nz
  have asc := (lt_or_gt_of_ne (z.injective.ne lt.ne)).resolve_right (fun h => nz (normal _ _ lt h))
  have no : ¬ Bruhat (z * Equiv.swap l t) w := by
    intro below
    have := (inversionLength_right_swap_up_iff z lt).mpr asc
    have := below.length_le
    exact diff (same_swap lt ab ((below.eq_of_length_eq (by omega)).trans eq))
  rw [bruhat_iff_rankBelow] at no
  obtain ⟨k,hk⟩ := not_forall.mp no
  obtain ⟨r,bad⟩ := not_forall.mp hk
  let m := min k n
  have bad' : ¬ prefixRank w m r ≤ prefixRank (z * Equiv.swap l t) m r := by
    simpa only [m,prefixRank_cap] using bad
  have hk : m ≤ n := min_le_right .. 
  have inside : l.val < m ∧ m ≤ t.val := by
    by_contra off
    rw [swap_rank_off lt m r off] at bad'
    exact bad' (zw _ _)
  refine ⟨m,hk,inside.1,inside.2,?_⟩
  by_contra nz'
  apply bad'
  have test := mem m hk (fun s => (z * Equiv.swap l t) (Fin.castLE hk s))
  rw [← rowCount_pivot (z * Equiv.swap l t) hk]
  apply test _ r
  simpa only [pluckerMinor,Matrix.submatrix_submatrix,Function.comp_def,Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply,id_eq] using nz'

theorem opposite_cover_normal_slice {v z : Perm n} {a b : Fin n} (ab : a < b)
    (eq : z = v * Equiv.swap a b) (len : inversionLength z = inversionLength v + 1)
    (L : Sq n R) (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular)
    (normal : ∀ i j, j < i → z j < z i → L i j = 0)
    (mem : L.submatrix z.symm id ∈ oppositeLocus v) (j i : Fin n) (ji : j < i) (ne : (j,i) ≠ (a,b)) :
    L i j = 0 := by
  have vz := (bruhat_iff_rankBelow v z).mp (.single ⟨a,b,ab,eq,len⟩)
  apply slice_sparse L diag lower a b _ j i ji ne
  intro l t lt diff nz
  have desc := (lt_or_gt_of_ne (z.injective.ne lt.ne)).resolve_left (fun h => nz (normal _ _ lt h))
  have no : ¬ Bruhat v (z * Equiv.swap l t) := by
    intro below
    have hh := (inversionLength_right_swap_up_iff (z * Equiv.swap l t) lt).mpr (by simpa using desc)
    simp only [mul_assoc,Equiv.swap_mul_self,mul_one] at hh
    have := below.length_le
    have back : v = z * Equiv.swap a b := by simp [eq,mul_assoc]
    exact diff (same_swap lt ab ((below.eq_of_length_eq (by omega)).symm.trans back))
  rw [bruhat_iff_rankBelow] at no
  obtain ⟨k,hk⟩ := not_forall.mp no
  obtain ⟨r,bad⟩ := not_forall.mp hk
  let m := min k n
  have bad' : ¬ prefixRank (z * Equiv.swap l t) m r ≤ prefixRank v m r := by
    simpa only [m,prefixRank_cap] using bad
  have hm : m ≤ n := min_le_right ..
  have inside : l.val < m ∧ m ≤ t.val := by
    by_contra off
    rw [swap_rank_off lt m r off] at bad'
    exact bad' (vz _ _)
  refine ⟨m,hm,inside.1,inside.2,?_⟩
  by_contra nz'
  apply bad'
  have test := mem m hm (fun s => (z * Equiv.swap l t) (Fin.castLE hm s))
  rw [← rowCount_pivot (z * Equiv.swap l t) hm]
  apply test _ r
  simpa only [pluckerMinor,Matrix.submatrix_submatrix,Function.comp_def,Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply,id_eq] using nz'


private theorem rootLine_minor_rows {z : Perm n} {a b : Fin n} {t : R} {h : k ≤ n} {I : Fin k → Fin n}
    (hn : pluckerMinor (rootLine z a b t) h I ≠ 0) : ∃ σ : Equiv.Perm (Fin k),
      (∀ j, I (σ j) = z (Fin.castLE h j)) ∨ (∀ j, I (σ j) = (z * Equiv.swap a b) (Fin.castLE h j)) := by
  classical
  have inj : Function.Injective I := by
    intro i j he
    by_contra ne
    exact hn (Matrix.det_zero_of_row_eq ne (funext fun l => by simp [he]))
  rw [pluckerMinor,Matrix.det_apply] at hn
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  let c := Fin.castLE h
  have row (j) : I (σ j) = z (c j) ∨ (c j = a ∧ I (σ j) = z b) := by
    by_contra! no
    have e : (rootLine z a b t).submatrix I c (σ j) j = 0 := by
      change (if z (c j) = I (σ j) then (1:R) else 0) + _ = 0
      rw [if_neg no.1.symm,if_neg (fun ⟨ha,hb⟩ => no.2 ha hb.symm),zero_add]
    have zero : ∏ l, (rootLine z a b t).submatrix I c (σ l) l = 0 := Finset.prod_eq_zero (Finset.mem_univ j) e
    exact hs ((congrArg (fun x : R => Equiv.Perm.sign σ • x) zero).trans (smul_zero _))
  refine ⟨σ,?_⟩
  by_cases all : ∀ j, I (σ j) = z (c j)
  · exact Or.inl all
  · obtain ⟨s,ns⟩ := not_forall.mp all
    obtain ⟨sa,sv⟩ := (row s).resolve_left ns
    right
    intro j
    by_cases sj : j = s
    · subst j; simpa [sa,show Fin.castLE h s = a from sa] using sv
    · have ja : c j ≠ a := fun e => sj ((Fin.castLE_injective h) (e.trans sa.symm))
      have old := (row j).resolve_right (fun he => ja he.1)
      have jb : c j ≠ b := fun e => sj (σ.injective (inj (old.trans ((congrArg z e).trans sv.symm))))
      exact (congrArg z (Equiv.swap_apply_of_ne_of_ne ja jb)).symm ▸ old

private theorem rootLine_minor_counts {z : Perm n} {a b : Fin n} {t : R} {h : k ≤ n} {I : Fin k → Fin n}
    (hn : pluckerMinor (rootLine z a b t) h I ≠ 0) (r : ℕ) :
    rowCount I r = prefixRank z k r ∨ rowCount I r = prefixRank (z * Equiv.swap a b) k r := by
  obtain ⟨σ,choices⟩ := rootLine_minor_rows hn
  have counts (p : Perm n) (eq : ∀ j, I (σ j) = p (Fin.castLE h j)) : rowCount I r = prefixRank p k r := by
    rw [← rowCount_pivot p h]
    exact (Fintype.sum_equiv σ _ _ fun j => by rw [eq]).symm
  exact choices.imp (counts _) (counts _)

theorem rootLine_mem_schubert {z w : Perm n} {a b : Fin n} (lo : Bruhat z w) (hi : Bruhat (z * Equiv.swap a b) w) (t : R) :
    rootLine z a b t ∈ schubertLocus w := by
  intro k h I hn r
  rcases rootLine_minor_counts hn r with eq | eq
  · exact eq ▸ (bruhat_iff_rankBelow ..).mp lo k r
  · exact eq ▸ (bruhat_iff_rankBelow ..).mp hi k r

theorem rootLine_mem_opposite {v z : Perm n} {a b : Fin n} (lo : Bruhat v z) (hi : Bruhat v (z * Equiv.swap a b)) (t : R) :
    rootLine z a b t ∈ oppositeLocus v := by
  intro k h I hn r
  rcases rootLine_minor_counts hn r with eq | eq
  · exact eq ▸ (bruhat_iff_rankBelow ..).mp lo k r
  · exact eq ▸ (bruhat_iff_rankBelow ..).mp hi k r


def pivotEntryRows (w : Perm n) (j r : Fin n) : Fin (j.val+1) → Fin n :=
  fun l => if l.val = j.val then r else w (Fin.castLE j.isLt l)

theorem frame_entry_minor {C : Sq n R} {w : Perm n} (frame : cellFrame w C) (r j : Fin n) :
    pluckerMinor C j.isLt (pivotEntryRows w j r) = C r j := by
  let c := Fin.castLE j.isLt
  let M := C.submatrix (pivotEntryRows w j r) c
  have lower : M.IsLowerTriangular := by
    intro l m h
    have lt : l.val < m.val := h
    have ne : l.val ≠ j.val := by have := m.isLt; omega
    change C (if l.val = j.val then r else w (c l)) (c m) = 0
    rw [if_neg ne]
    exact frame.2.2 (c m) (c l) h
  change M.det = _
  rw [Matrix.det_of_isLowerTriangular M lower,Finset.prod_eq_single (Fin.last j.val)]
  · simp [M,c,pivotEntryRows]
    rfl
  · intro l _ hl
    have ne : l.val ≠ j.val := fun he => hl (Fin.ext he)
    simp [M,c,pivotEntryRows,ne,frame.1]
  · simp

theorem echelon_entry_plucker_ratio {K : Type} [Field K] {A : Sq n K} {w : Perm n} (cell : chartCell w A)
    (r j : Fin n) : echelon w A r (w j) = pluckerMinor A j.isLt (pivotEntryRows w j r) /
      pluckerMinor A j.isLt (fun l => w (Fin.castLE j.isLt l)) := by
  have nz := chartCell_pivot_ne_zero cell j.isLt
  obtain ⟨C,B,frame,upper,det,rfl⟩ := cell
  have diag : ∀ l, B l l ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular upper] at det
    exact fun l => (Finset.prod_ne_zero_iff.mp det) _ (Finset.mem_univ _)
  let c := Fin.castLE j.isLt
  let M := C.submatrix (fun l => w (c l)) c
  have tri : M.IsLowerTriangular := fun _ _ ht => frame.2.2 _ _ ht
  have one : M.det = 1 := by
    have dd (i) : M i i = 1 := frame.1 _
    simp [Matrix.det_of_isLowerTriangular _ tri,dd]
  rw [echelon_of_cellFrame frame upper det,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    pluckerMinor_mul_upper _ _ upper,pluckerMinor_mul_upper _ _ upper,frame_entry_minor frame,
    show pluckerMinor C j.isLt (fun l => w (Fin.castLE j.isLt l)) = 1 from one,one_mul]
  exact (mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun l _ => diag _))).symm


/-- Polynomial coordinates for separating tangent and normal entries in a
unit lower-triangular matrix. Smaller subdiagonals determine larger ones. -/
private def splitCoeff (front : Fin n → Fin n → Bool) (L : Sq n R) (i j : Fin n) : R :=
  L i j - ∑ l : Fin n, if _h : j < l ∧ l < i then
    (if front i l then splitCoeff front L i l else 0) *
    (if front l j then 0 else splitCoeff front L l j) else 0
termination_by i.val - j.val
decreasing_by all_goals have h₁ := _h.1; have h₂ := _h.2; simp only [Fin.lt_def] at *; omega

private def lowerFactor (front : Fin n → Fin n → Bool) (L : Sq n R) (first : Bool) : Sq n R :=
  fun i j => if i = j then 1 else if j < i ∧ front i j = first then splitCoeff front L i j else 0

theorem lowerFactor_product (front : Fin n → Fin n → Bool) (L : Sq n R) (diag : ∀ i, L i i = 1)
    (lower : L.IsLowerTriangular) : lowerFactor front L true * lowerFactor front L false = L := by
  let X := lowerFactor front L true
  let Y := lowerFactor front L false
  ext i j
  change ∑ l, X i l * Y l j = L i j
  rcases lt_trichotomy i j with ij | eq | ji
  · rw [show L i j = 0 from lower ij]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge i l with h | h
    · simp [X,lowerFactor,h.ne,h.asymm]
    · have h' := lt_of_le_of_lt h ij
      simp [Y,lowerFactor,h'.ne,h'.asymm]
  · subst j
    rw [Finset.sum_eq_single i]
    · simp [X,Y,lowerFactor,diag]
    · intro l _ ne
      rcases lt_or_gt_of_ne ne with h | h
      · simp [Y,lowerFactor,h.ne,h.asymm]
      · simp [X,lowerFactor,h.ne,h.asymm]
    · simp
  · let mid (l : Fin n) := if j < l ∧ l < i then
        (if front i l then splitCoeff front L i l else 0) *
        (if front l j then 0 else splitCoeff front L l j) else 0
    have entry (l : Fin n) : X i l * Y l j = ((if l = j then X i j else 0) +
        (if l = i then Y i j else 0)) + mid l := by
      by_cases lj : l = j
      · subst l; simp [mid,Y,lowerFactor,ji.ne]
      by_cases li : l = i
      · subst l; simp [mid,X,lowerFactor,ji.ne']
      rcases lt_or_gt_of_ne lj with hj | hj
      · simp [mid,Y,lowerFactor,hj.ne,hj.asymm,li]
      rcases lt_or_gt_of_ne li with hi | hi
      · cases hb : front l j <;> simp [X,Y,lowerFactor,mid,lj,li,hi.ne',hj,hi,hb]
      · simp [mid,X,lowerFactor,hi.ne,hi.asymm,lj,li]
    simp_rw [entry,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have coeff : X i j + Y i j = splitCoeff front L i j := by
      cases hb : front i j <;> simp [X,Y,lowerFactor,ji.ne',ji,hb]
    rw [coeff,splitCoeff]
    change L i j - (∑ l, mid l) + _ = _
    exact sub_add_cancel _ _

/-- The factor on the left acts by ordinary upper row operations after
returning to the original row order. The right factor is the normal slice. -/
theorem split_schubert_patch (z : Perm n) (L : Sq n R) (diag : ∀ i, L i i = 1)
    (lower : L.IsLowerTriangular) :
    ∃ G N : Sq n R, UnitUpper G ∧ (∀ i, N i i = 1) ∧ N.IsLowerTriangular ∧
      (∀ i j, j < i → z i < z j → N i j = 0) ∧ L.submatrix z.symm id = G * N.submatrix z.symm id := by
  let f := fun i j : Fin n => decide (z i < z j)
  let X := lowerFactor f L true
  let N := lowerFactor f L false
  refine ⟨X.submatrix z.symm z.symm,N,⟨fun i => by simp [X,lowerFactor],?_⟩,
    fun i => by simp [N,lowerFactor],?_,?_,?_⟩
  · intro i j h
    simp [X,lowerFactor,f,h.ne',h.asymm]
  · intro i j h
    change i < j at h
    simp [N,lowerFactor,h.ne,h.asymm]
  · intro i j h hz
    simp [N,lowerFactor,f,h.ne',hz]
  · rw [Matrix.submatrix_mul_equiv,show X * N = L from lowerFactor_product f L diag lower]

theorem split_opposite_patch (z : Perm n) (L : Sq n R) (diag : ∀ i, L i i = 1)
    (lower : L.IsLowerTriangular) :
    ∃ G N : Sq n R, UnitUpper G.transpose ∧ (∀ i, N i i = 1) ∧ N.IsLowerTriangular ∧
      (∀ i j, j < i → z j < z i → N i j = 0) ∧ L.submatrix z.symm id = G * N.submatrix z.symm id := by
  let f := fun i j : Fin n => decide (z j < z i)
  let X := lowerFactor f L true
  let N := lowerFactor f L false
  refine ⟨X.submatrix z.symm z.symm,N,⟨fun i => by simp [X,lowerFactor],?_⟩,
    fun i => by simp [N,lowerFactor],?_,?_,?_⟩
  · intro i j h
    simp [X,lowerFactor,f,h.ne,h.asymm]
  · intro i j h
    change i < j at h
    simp [N,lowerFactor,h.ne,h.asymm]
  · intro i j h hz
    simp [N,lowerFactor,f,h.ne',hz]
  · rw [Matrix.submatrix_mul_equiv,show X * N = L from lowerFactor_product f L diag lower]


theorem sparse_matrix_rootLine (z : Perm n) {a b : Fin n} (ab : a < b) (L : Sq n R)
    (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular)
    (zero : ∀ j i, j < i → (j,i) ≠ (a,b) → L i j = 0) :
    L.submatrix z.symm id = rootLine z a b (L b a) := by
  ext r j
  obtain ⟨i,rfl⟩ := z.surjective r
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,rootLine,Equiv.apply_eq_iff_eq]
  rcases lt_trichotomy j i with lt | eq | gt
  · by_cases edge : j = a ∧ b = i
    · obtain ⟨rfl,rfl⟩ := edge
      simp [lt.ne]
    · have ne : (j,i) ≠ (a,b) := fun h => edge ⟨congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩
      simp [lt.ne,edge,zero j i lt ne]
  · subst i
    simp [diag,show ¬(j = a ∧ b = j) from fun ⟨u,v⟩ => ab.ne' (v.trans u)]
  · have ne : ¬(j = a ∧ b = i) := by rintro ⟨rfl,rfl⟩; exact ab.asymm gt
    simp [gt.ne',ne,show L i j = 0 from lower gt]


def removeCoverEntry (L : Sq n R) (a b : Fin n) : Sq n R :=
  L * Matrix.transvection b a (-L b a)

theorem cover_patch_left_inverse (X : Sq n R) {a b : Fin n} (ab : a < b) (t : R)
    (zero : X b a = 0) (one : X b b = 1) :
    (X * Matrix.transvection b a t) b a = t ∧ removeCoverEntry (X * Matrix.transvection b a t) a b = X := by
  have eq : (X * Matrix.transvection b a t) b a = t := by simp [zero,one]
  exact ⟨eq,by simp [removeCoverEntry,eq,Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ab.ne']⟩

theorem cover_patch_right_inverse (L : Sq n R) {a b : Fin n} (ab : a < b) :
    removeCoverEntry L a b * Matrix.transvection b a (L b a) = L := by
  simp [removeCoverEntry,Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ab.ne']

theorem rootLine_eq_matrix (z : Perm n) (a b : Fin n) (t : R) :
    rootLine z a b t = (Matrix.transvection b a t).submatrix z.symm id := by
  ext i j
  obtain ⟨r,rfl⟩ := z.surjective i
  simp only [rootLine,Matrix.transvection,Matrix.submatrix_apply,Matrix.add_apply,Matrix.one_apply,
    Matrix.single_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,id_eq]
  split_ifs <;> grind


theorem pluckerMinor_column_root (A : Sq n R) (I : Fin k → Fin n) (h : k ≤ n) {a b : Fin n} (ab : a < b) (t : R) :
    pluckerMinor (A * Matrix.transvection b a t) h I =
      pluckerMinor A h I + if a.val < k ∧ k ≤ b.val then
        t * (A.submatrix I (fun l => Equiv.swap a b (Fin.castLE h l))).det else 0 := by
  let c := Fin.castLE h
  let M := A.submatrix I c
  by_cases ha : a.val < k
  · let s : Fin k := ⟨a.val,ha⟩
    have cs : c s = a := rfl
    let v := fun i : Fin k => A (I i) b
    have eq : (A * Matrix.transvection b a t).submatrix I c = M.updateCol s (fun i => M i s + t * v i) := by
      ext i j
      by_cases js : j = s
      · subst j; simp [M,v,cs]
      · have ja := (Fin.castLE_injective h).ne js
        simp [M,js,show c j ≠ a from ja]
    unfold pluckerMinor
    change ((A * Matrix.transvection b a t).submatrix I c).det = _
    rw [eq,show (fun i => M i s + t * v i) = (fun i => M i s) + t • v from rfl,
      Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self]
    by_cases hb : k ≤ b.val
    · have rep : M.updateCol s v = A.submatrix I (fun l => Equiv.swap a b (Fin.castLE h l)) := by
        ext i j
        by_cases js : j = s
        · subst j
          simp [v,show Fin.castLE h s = a from cs]
        · have ja : c j ≠ a := (Fin.castLE_injective h).ne js
          have jb : c j ≠ b := fun he => (Nat.not_lt_of_le hb) (he ▸ j.isLt : b.val < k)
          simp only [Matrix.updateCol_ne js,Matrix.submatrix_apply]
          exact congrArg (A (I i)) (Equiv.swap_apply_of_ne_of_ne ja jb).symm
      rw [if_pos ⟨ha,hb⟩,rep]
    · let u : Fin k := ⟨b.val,lt_of_not_ge hb⟩
      have ne : u ≠ s := fun e => ab.ne' (congrArg (fun x : Fin k => c x) e)
      have zero : (M.updateCol s v).det = 0 := Matrix.det_updateCol_eq_zero ne
      rw [if_neg (fun h => hb h.2),zero,mul_zero]
  · have eq : (A * Matrix.transvection b a t).submatrix I c = M := by
      ext i j
      have ja : c j ≠ a := fun e => ha (e ▸ j.isLt : a.val < k)
      simp [M,ja]
    exact (congrArg Matrix.det eq).trans (by rw [if_neg (fun p => ha p.1),add_zero]; rfl)


end

end OMA.S_arxiv_2608_17378.Sweep
