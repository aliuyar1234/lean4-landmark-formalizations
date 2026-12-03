import SchubertAlg.Chevalley
import SchubertGeom.SweepCore

namespace OMA.S_arxiv_2608_17378.Sweep.StabilizerDiag

open Matrix MvPolynomial GradedDegree

noncomputable section

variable {n : ℕ}

private def markStep (p : Perm n × List (Fin (n-1) × Bool)) (i : Fin (n-1)) :=
  if p.1 (adjacentPositions i).2 < p.1 (adjacentPositions i).1 then
    (p.1 * adjSwap i, (i,true) :: p.2) else (p.1, (i,false) :: p.2)

def skips (l : List (Fin (n-1) × Bool)) := (l.filter (! ·.2)).length

private theorem scan (l : List (Fin (n-1))) (z w : Perm n) (red : IsReducedWordFor l w) (below : Bruhat z w)
    (acc : List (Fin (n-1) × Bool)) :
    skips (l.reverse.foldl markStep (z,acc)).2 + inversionLength z = inversionLength w + skips acc ∧
    (z = w → (l.reverse.foldl markStep (z,acc)).2 = (l.map (·,true)) ++ acc) := by
  induction l using List.reverseRecOn generalizing z w acc with
  | nil =>
    obtain ⟨rfl,_⟩ := red
    have h := below.length_le
    simp only [wordProduct_nil,inversionLength_one,Nat.le_zero] at h
    simp [h]
  | append_singleton l i ih =>
    let p := wordProduct l
    have e : w = p * adjSwap i := by simpa [p] using red.1.symm
    subst w
    have ne : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := by simp [adjacentPositions,Fin.ext_iff]
    have len := inversionLength_wordProduct_le l
    change inversionLength p ≤ l.length at len
    have eq : l.length+1 = inversionLength (p * adjSwap i) := by simpa using red.2
    have up : p (adjacentPositions i).1 < p (adjacentPositions i).2 := by
      rcases lt_or_gt_of_ne (p.injective.ne ne) with h|h
      · exact h
      · have := inversionLength_right_adjSwap_down _ _ h; omega
    have plen := inversionLength_right_adjSwap_up _ _ up
    have red' : IsReducedWordFor l p := ⟨rfl,by omega⟩
    have lift := (right_lift i up).mp below
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.foldl_cons]
    by_cases h : z (adjacentPositions i).2 < z (adjacentPositions i).1
    · have down := inversionLength_right_adjSwap_down z i h
      have bz : Bruhat (z * adjSwap i) p := by
        rcases lift with hv|hv
        · apply Bruhat.trans _ hv
          exact Relation.ReflTransGen.single ⟨(adjacentPositions i).1,(adjacentPositions i).2,Nat.lt_succ_self i.val,by simp [adjSwap,mul_assoc],down.symm⟩
        · exact hv.1
      obtain ⟨H,D⟩ := ih _ _ red' bz ((i,true)::acc)
      simp only [markStep,h,if_true]
      constructor
      · simp [skips,markStep] at H ⊢; omega
      · rintro rfl
        simpa [markStep] using D (by simp [mul_assoc])
    · have va := inversionLength_right_adjSwap_up z i ((lt_or_gt_of_ne (z.injective.ne ne)).resolve_right h)
      have bz := lift.resolve_right (fun ⟨_,bad⟩ => by omega)
      obtain ⟨H,_⟩ := ih _ _ red' bz ((i,false)::acc)
      simp only [markStep,h,if_false]
      constructor
      · simp [skips,markStep] at H ⊢; omega
      · rintro rfl; simp [adjSwap,Equiv.Perm.mul_apply,up] at h

private theorem chartWord_red (w : Perm n) : IsReducedWordFor (chartWord w) w := by
  simpa [chartWord,exists_reducedWord] using (exists_reducedWord w).choose_spec

theorem skips_marked {z w : Perm n} (hz : Bruhat z w) :
    skips (markedWord z (chartWord w)) + inversionLength z = inversionLength w := by
  simpa [markedWord,markStep,adjSwap,skips] using (scan _ z w (chartWord_red w) hz []).1

theorem markedWord_diag (w : Perm n) : markedWord w (chartWord w) = (chartWord w).map (·,true) := by
  simpa [markedWord,markStep,adjSwap] using (scan _ w w (chartWord_red w) (Bruhat.refl w) []).2 rfl

def permMat {R : Type} [Zero R] [One R] (w : Perm n) : Sq n R :=
  fun i j => if i = w j then 1 else 0

def colStep {d : ℕ} (p : Sq n (ChartField d) × ℕ) (s : Fin (n-1) × Bool) :=
  let (a,b) := adjacentPositions s.1
  if s.2 then (p.1.submatrix id (Equiv.swap a b),p.2)
  else (p.1.updateCol a (fun r => p.1 r a + parameter d p.2 * p.1 r b),p.2+1)

theorem chartColumns_diag (d : ℕ) (w : Perm n) (offset : ℕ) :
    chartColumns (d := d) (markedWord w (chartWord w)) offset = (permMat w,offset) := by
  have run (l : List (Fin (n-1))) (v : Perm n) :
      (l.map (·,true)).foldl colStep (permMat (R := ChartField d) v,offset) =
        (permMat (v * wordProduct l),offset) := by
    induction l generalizing v with
    | nil => simp
    | cons i l ih =>
      change (l.map (·,true)).foldl colStep (permMat (v * adjSwap i),offset) = _
      rw [ih,wordProduct_cons,mul_assoc]
  have one : permMat (R := ChartField d) (1 : Perm n) = 1 := by
    ext i j; rw [Matrix.one_apply]; rfl
  rw [markedWord_diag]
  change ((chartWord w).map (·,true)).foldl colStep (1,offset) = _
  rw [← one,run,(chartWord_red w).1,one_mul]

theorem echelon_permMat {K : Type} [Field K] (w : Perm n) : echelon w (permMat (R := K) w) = 1 := by
  unfold echelon
  rw [List.foldl_fixed']
  · ext i j
    simp [permMat,Matrix.one_apply]
  · intro j
    rw [List.foldl_fixed']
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

private def pairs (n : ℕ) := (List.finRange n).product (List.finRange n)
private def test (w : Perm n) (p : Fin n × Fin n) := decide (p.1 < p.2 ∧ w.symm p.1 < w.symm p.2)
def freePairs (w : Perm n) := (pairs n).filter (test w)

theorem mem_freePairs (w : Perm n) (p : Fin n × Fin n) :
    p ∈ freePairs w ↔ p.1 < p.2 ∧ w.symm p.1 < w.symm p.2 := by rcases p with ⟨i,j⟩; simp [freePairs,pairs,test]

theorem freePairs_nodup (w : Perm n) : (freePairs w).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

theorem freePairs_length (w : Perm n) : (freePairs w).length = chartDim w w w := by
  classical
  let A := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let pred := fun p : Fin n × Fin n => w.symm p.1 < w.symm p.2
  have e : (freePairs w).toFinset = A.filter pred := by
    ext p; simp [A,pred,mem_freePairs]
  have no : A.filter (fun p => ¬ pred p) = inversions w⁻¹ := by
    ext ⟨i,j⟩
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,pred,mem_inversions,Equiv.Perm.inv_def]
    exact and_congr_right fun h => ⟨fun hh => lt_of_le_of_ne (le_of_not_gt hh) (w.symm.injective.ne h.ne'), LT.lt.asymm⟩
  have eq := Finset.card_filter_add_card_filter_not (s := A) pred
  rw [← e,List.toFinset_card_of_nodup (freePairs_nodup w),no,← inversionLength_eq_card,inversionLength_inv] at eq
  have sz : Fintype.card (Entry n) = A.card := Fintype.card_subtype _
  unfold chartDim; omega

private def addPair (d : ℕ) (p : Sq n (ChartField d) × ℕ) (ij : Fin n × Fin n) :=
  (p.1 + Matrix.single ij.1 ij.2 (parameter d p.2),p.2+1)

private theorem fold_entry (d : ℕ) (l : List (Fin n × Fin n)) (hl : l.Nodup)
    (p : Sq n (ChartField d) × ℕ) (a : Fin n × Fin n) :
    (l.foldl (addPair d) p).1 a.1 a.2 =
      p.1 a.1 a.2 + if a ∈ l then parameter d (p.2 + l.idxOf a) else 0 := by
  induction l generalizing p with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons,ih hl.of_cons]
    by_cases h : a = b
    · subst b; simp [addPair,hl.notMem]
    · have h' : b ≠ a := Ne.symm h
      have nz : ¬(b.1 = a.1 ∧ b.2 = a.2) := fun z => h' (Prod.ext z.1 z.2)
      simp [addPair,nz,h,h',Nat.add_assoc,Nat.add_comm 1]

theorem stabilizer_all_entries (w : Perm n) (d k : ℕ) (i j : Fin n) :
    stabilizerChart d w k i j = (1 : Sq n (ChartField d)) i j +
      if (i,j) ∈ freePairs w then parameter d (k + (freePairs w).idxOf (i,j)) else 0 := by
  have e := (List.foldl_filter (l := pairs n) (p := test w) (f := addPair d) (init := (1,k))).symm
  simpa only [stabilizerChart,pairs,List.product,test,addPair,freePairs,decide_eq_true_eq] using
    (congrArg (fun x : Sq n (ChartField d) × ℕ => x.1 i j) e).trans
      (fold_entry d (freePairs w) (freePairs_nodup w) (1,k) (i,j))

theorem stabilizer_entry (w : Perm n) (d k : ℕ) (p : Entry n) :
    stabilizerChart d w k p.1.1 p.1.2 =
      if p.val ∈ freePairs w then parameter d (k + (freePairs w).idxOf p.val) else 0 := by
  simpa [p.2.ne] using stabilizer_all_entries w d k p.1.1 p.1.2

def freeSet (w : Perm n) : Finset (Entry n) :=
  Finset.univ.filter fun p => w.symm p.1.1 < w.symm p.1.2

private def coordVar (w : Perm n) (i : Fin (chartDim w w w)) : Entry n :=
  let p := (freePairs w)[i.val]'(by rw [freePairs_length]; exact i.isLt)
  ⟨p,((mem_freePairs w p).mp (List.getElem_mem _)).1⟩

private theorem index_coordVar (w : Perm n) (i : Fin (chartDim w w w)) :
    (freePairs w).idxOf (coordVar w i).val = i.val :=
  (freePairs_nodup w).idxOf_getElem _ _

private def coordProject (w : Perm n) : MvPolynomial (Entry n) ℚ →ₐ[ℚ] MvPolynomial (Fin (chartDim w w w)) ℚ :=
  aeval fun p => if h : p.val ∈ freePairs w then
    X ⟨(freePairs w).idxOf p.val, freePairs_length w ▸ List.idxOf_lt_length_of_mem h⟩ else 0

private theorem project_var (w : Perm n) (i : Fin (chartDim w w w)) :
    coordProject w (X (coordVar w i)) = X i := by
  have h : (coordVar w i).val ∈ freePairs w := List.getElem_mem _
  simp only [coordProject,aeval_X,dif_pos h]
  congr 1
  exact Fin.ext (index_coordVar w i)

private theorem chartMap_diag (w : Perm n) : chartMap w w w =
    (IsScalarTower.toAlgHom ℚ _ _).comp (coordProject w) := by
  ext p
  simp only [chartMap,aeval_X,transporter_diag,stabilizer_entry,zero_add,AlgHom.comp_apply,
    coordProject,IsScalarTower.coe_toAlgHom']
  by_cases h : p.val ∈ freePairs w
  · have hi : (freePairs w).idxOf p.val < chartDim w w w := freePairs_length w ▸ List.idxOf_lt_length_of_mem h
    simp [h,parameter,hi]
  · simp [h]

theorem genericDegree_diag (w : Perm n) : genericDegree (chartMap w w w) = 1 := by
  let d := chartDim w w w
  let E := IntermediateField.adjoin ℚ ((chartMap w w w).range : Set (ChartField d))
  have mem (p : MvPolynomial (Fin d) ℚ) : algebraMap _ (ChartField d) p ∈ E := by
    apply IntermediateField.subset_adjoin
    refine ⟨rename (coordVar w) p,?_⟩
    rw [chartMap_diag]
    have eq : (coordProject w).comp (rename (coordVar w)) = AlgHom.id ℚ _ := by ext i; simp [project_var]
    exact congrArg (algebraMap _ (ChartField d)) (DFunLike.congr_fun eq p)
  have top : E = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,b,h⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin d) ℚ)) x
    rw [← h, IsFractionRing.mk'_eq_div]
    exact E.div_mem (mem a) (mem b)
  change Module.finrank E _ = _
  exact (congrArg (fun L : IntermediateField ℚ (ChartField d) => Module.finrank L (ChartField d)) top).trans IntermediateField.finrank_top

section Coordinates

variable {ι : Type} [DecidableEq ι]

def coordIdeal (s : Finset ι) : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (X '' {i | i ∉ s})

private def project (s : Finset ι) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
  aeval fun i => if i ∈ s then X i else 0

private theorem coordIdeal_ker (s : Finset ι) : coordIdeal s = RingHom.ker (project s).toRingHom := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change project s (X i) = 0
    simp [project,show i ∉ s from hi]
  · intro p hp
    let π := Ideal.Quotient.mkₐ ℚ (coordIdeal s)
    have eq : π.comp (project s) = π := by
      ext i
      by_cases h : i ∈ s
      · simp [project,h]
      · have hz : π (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,h,rfl⟩)
        simp [project,h,hz]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [← DFunLike.congr_fun eq p,AlgHom.comp_apply, show project s p = 0 from hp,map_zero]

omit [DecidableEq ι] in
private theorem coordHom (s : Finset ι) (wt : ι → ℕ) :
    let _ := weightedGradedAlgebra ℚ wt
    (coordIdeal s).IsHomogeneous (weightedHomogeneousSubmodule ℚ wt) := by
  let _ := weightedGradedAlgebra ℚ wt
  apply Ideal.homogeneous_span
  rintro _ ⟨i,_,rfl⟩
  exact ⟨_,isWeightedHomogeneous_X ℚ wt i⟩

end Coordinates

theorem chartMap_diag_ker (w : Perm n) :
    RingHom.ker (chartMap w w w).toRingHom = coordIdeal (freeSet w) := by
  rw [coordIdeal_ker]
  have eq : (rename (coordVar w)).comp (coordProject w) = project (freeSet w) := by
    apply MvPolynomial.algHom_ext
    intro p
    have mem : p.val ∈ freePairs w ↔ p ∈ freeSet w := by simp [mem_freePairs,freeSet,p.2]
    by_cases h : p.val ∈ freePairs w
    · simp only [AlgHom.comp_apply,coordProject,aeval_X,dif_pos h,rename_X,project,if_pos (mem.mp h)]
      congr 1
      apply Subtype.ext
      exact List.getElem_idxOf _
    · simp [coordProject,project,h,mt mem.mpr h]
  ext p
  change chartMap w w w p = 0 ↔ project (freeSet w) p = 0
  rw [chartMap_diag,← eq,AlgHom.comp_apply,AlgHom.comp_apply]
  have inj : Function.Injective (coordVar w) := fun a b h =>
    Fin.ext (by simpa only [index_coordVar] using congrArg (fun p : Entry n => (freePairs w).idxOf p.val) h)
  exact ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).trans (map_eq_zero_iff _ (rename_injective _ inj)).symm)

section Hilbert

variable {ι : Type} [DecidableEq ι] [fi : Fintype ι]

omit [DecidableEq ι] in
include fi in
theorem coordSeries (wt : ι → ℕ) (hw : ∀ i, 0 < wt i) (s : Finset ι) :
    Represents (quotientSeries (weightedHomogeneousSubmodule ℚ wt) (coordIdeal s))
      (∏ i ∈ s, (1 - q ^ wt i)⁻¹) := by
  classical
  let G := weightedHomogeneousSubmodule ℚ wt
  let _ := weightedGradedAlgebra ℚ wt
  let _ (m : ℕ) : FiniteDimensional ℚ (G m) :=
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ wt (fun i => (hw i).ne') m)
  induction s using Finset.induction_on with
  | empty =>
    let I := coordIdeal (∅ : Finset ι)
    have mem (p : MvPolynomial ι ℚ) : p ∈ I ↔ constantCoeff p = 0 := by
      change p ∈ Ideal.span _ ↔ _
      rw [mem_ideal_span_X_image]
      constructor
      · intro h
        by_contra hn
        obtain ⟨i,_,hi⟩ := h 0 (mem_support_iff.mpr hn)
        exact hi rfl
      · intro hp m hm
        have hn : m ≠ 0 := fun e => (mem_support_iff.mp hm) (e ▸ hp)
        obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (fun i => m i) ≠ 0 from fun e => hn (DFunLike.ext' e))
        exact ⟨i, by simp, hi⟩
    let T := (lcoeff (σ := ι) ℚ 0).comp (G 0).subtype
    have ker : pieceIdeal G I 0 = LinearMap.ker T := by ext x; exact mem x.val
    have surj : Function.Surjective T := fun a => ⟨⟨C a,isWeightedHomogeneous_C _ _⟩, by simp [T]⟩
    have rank : pieceRank G I 0 = 1 := by
      unfold pieceRank
      rw [ker,(T.quotKerEquivOfSurjective surj).finrank_eq,Module.finrank_self]
    have eq := quotient_series_constant G I (fun m hm p h => (mem p).mpr (by
      by_contra hn
      have hh := (mem_weightedHomogeneousSubmodule ℚ wt m p).mp h hn
      simp only [map_zero] at hh
      omega))
    change Represents (quotientSeries G I) _
    rw [eq,rank]; simp [GradedDegree.Represents]
  | insert i s hi ih =>
    let I := coordIdeal (insert i s)
    have x : X i ∉ I := by
      rw [show I = _ from coordIdeal_ker (insert i s)]
      simp [RingHom.mem_ker,project]
    have prime : I.IsPrime := by rw [show I = _ from coordIdeal_ker (insert i s)]; exact RingHom.ker_isPrime _
    have colon : I.colon {X i} = I := by
      ext p
      rw [Submodule.mem_colon_singleton]
      exact ⟨fun h => (prime.mem_or_mem h).resolve_right x,fun h => I.mul_mem_right _ h⟩
    have cut : I ⊔ Ideal.span {X i} = coordIdeal s := by
      change Ideal.span _ ⊔ Ideal.span _ = Ideal.span _
      rw [← Ideal.span_union]
      congr 1
      ext p
      simp only [Set.mem_union,Set.mem_image,Set.mem_ofPred_eq,Finset.mem_insert,not_or,Set.mem_singleton_iff]
      constructor
      · rintro (⟨j,⟨_,hj⟩,rfl⟩|rfl)
        · exact ⟨j,hj,rfl⟩
        · exact ⟨i,hi,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases e : j = i
        · simp [e]
        · exact Or.inl ⟨j,⟨e,hj⟩,rfl⟩
    have eq := colon_series G (coordHom (insert i s) wt) (isWeightedHomogeneous_X ℚ wt i)
    change quotientSeries G (I ⊔ Ideal.span {X i}) + _ * quotientSeries G (I.colon {X i}) = quotientSeries G I at eq
    rw [cut,colon] at eq
    have nz : 1 - PowerSeries.X ^ wt i ≠ (0 : Series) := by
      intro e
      have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) e
      simp [(hw i).ne'] at hh
    have nF := (map_ne_zero_iff seriesMap (IsFractionRing.injective Series SeriesField)).mpr nz
    change Represents (quotientSeries G I) _
    unfold GradedDegree.Represents at ih ⊢
    rw [Finset.prod_insert hi,map_mul,map_inv₀,ih, map_sub,map_pow,map_one,expansion_X]
    rw [← map_one seriesMap,← map_pow,← map_sub, inv_mul_eq_iff_eq_mul₀ nF]
    rw [← map_mul]
    congr 1
    linear_combination eq

omit [DecidableEq ι] [Fintype ι] in
theorem coordLeading (wt : ι → ℕ) (hw : ∀ i, 0 < wt i) (s : Finset ι) :
    Leading s.card (∏ i ∈ s, (1 - q ^ wt i)⁻¹) (∏ i ∈ s, (wt i : ℚ)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Leading] using Regular.ofPoly (1 : Polynomial ℚ)
  | insert i s hi ih => simpa only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.add_comm 1] using (weighted_variable (hw i)).mul ih

end Hilbert

theorem freeSet_card (w : Perm n) : (freeSet w).card = chartDim w w w := by
  rw [← freePairs_length,← List.toFinset_card_of_nodup (freePairs_nodup w)]
  apply Finset.card_bij (fun p _ => p.val)
  · intro p hp; simpa [mem_freePairs,p.2] using (Finset.mem_filter.mp hp).2
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro p hp
    obtain ⟨h,k⟩ := (mem_freePairs w p).mp (List.mem_toFinset.mp hp)
    exact ⟨⟨p,h⟩,by simp [freeSet,k],rfl⟩

theorem diag_localization (f : Fin n → ℤ) (hf : StrictMono f) (w : Perm n) :
    (∏ i ∈ (freeSet w)ᶜ, (entryWeight f i : ℚ)) = eval (fun i => (f i : ℚ)) (locVal w w) := by
  classical
  obtain ⟨l,h⟩ := exists_reducedWord w
  rw [locVal_eq h,localization_diag_word h,roots_prod_eq_inversions h,map_prod]
  apply Finset.prod_bij (fun p _ => p.val)
  · intro p hp
    have ne := w.symm.injective.ne p.2.ne'
    have h' : ¬ w.symm p.1.1 < w.symm p.1.2 := by simpa [freeSet] using hp
    exact (mem_inversions _ _).mpr ⟨p.2, lt_of_le_of_ne (le_of_not_gt h') ne⟩
  · intro _ _ _ _ eq; exact Subtype.ext eq
  · intro p hp
    obtain ⟨h₁,h₂⟩ := (mem_inversions _ _).mp hp
    refine ⟨⟨p,h₁⟩,?_,rfl⟩
    simpa [freeSet] using (show w.symm p.2 ≤ w.symm p.1 from h₂.le)
  · intro p _
    simp only [map_sub,eval_X,entryWeight]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hf p.2).le)

theorem M_geom_diag (f : Fin n → ℤ) (hf : StrictMono f) (w : Perm n) :
    M_geom Bruhat f hf w w w = eval (fun i => (f i : ℚ)) (locVal w w) := by
  classical
  let φ := chartMap w w w
  let wt := entryWeight f
  let s := freeSet w
  have hw := entryWeight_pos hf
  let _ := weightedGradedAlgebra ℚ wt
  have eq : RingHom.ker φ.toRingHom = coordIdeal s := chartMap_diag_ker w
  obtain ⟨F,rep,lead⟩ := imageWeight_of_homogeneous φ wt hw (by
    rw [eq]; exact fun p hp m => weightedHomogeneousComponent_mem_of_mem ℚ wt (coordHom s wt) hp m)
  have dim : primeDimension ℚ (RingHom.ker φ.toRingHom) = s.card := by
    have hdim := (genericDegree_pos_iff φ).mp (by simp [φ,genericDegree_diag])
    exact (congrArg Cardinal.toNat (Ideal.quotientKerEquivRange φ).trdeg_eq).trans (hdim.trans (freeSet_card w).symm)
  rw [eq] at rep
  have rat := coordSeries wt hw s
  have e := GradedDegree.expansion.injective (rep.trans rat.symm)
  rw [e,dim] at lead
  have val := lead.unique (coordLeading wt hw s)
  rw [M_geom,if_pos ⟨Bruhat.refl w,Bruhat.refl w⟩,genericDegree_diag,Nat.cast_one,mul_one,← diag_localization f hf w]
  change (∏ i, (wt i : ℚ)) * imageWeight φ wt hw = _
  rw [val,← Finset.prod_mul_prod_compl s (fun i => (wt i : ℚ)),Finset.prod_inv_distrib]
  have nz : (∏ i ∈ s, (wt i : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hw i).ne'
  field_simp
  rfl


end
end OMA.S_arxiv_2608_17378.Sweep.StabilizerDiag
