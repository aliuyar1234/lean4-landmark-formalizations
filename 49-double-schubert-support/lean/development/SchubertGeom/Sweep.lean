import SchubertGeom.FlagCharts
import SchubertGeom.TorusSwap

namespace OMA.S_arxiv_2608_17378.Sweep

open PhaseTwo

noncomputable section

variable {n : ℕ}

private def tight (u v w : Perm n) :=
  Bruhat u w ∧ Bruhat v w ∧ codimImage u v w + inversionLength w = inversionLength u + inversionLength v

theorem support_iff_tight_of_table
    (table : ∀ (f : Fin n → ℤ) (hf : StrictMono f),
      DivisorTable (schubertCoverData (fun i => (f i : ℚ)) (fun _ _ h => Int.cast_lt.mpr (hf h)))
        (M_geom Bruhat f hf)) (u v w : Perm n) :
    doubleSupport u v w ↔ Bruhat u w ∧ Bruhat v w ∧
      codimImage u v w + inversionLength w = inversionLength u + inversionLength v := by
  classical
  let M (f : Fin n → ℤ) := if hf : StrictMono f then M_geom Bruhat f hf else 0
  apply master_bridge u v w _ M
  · intro f hf
    simpa [M,hf] using table f hf
  · intro f hf h
    simpa [M,hf] using (M_geom_pos_iff Bruhat (fun _ _ h => h.length_le) f hf u v w).mpr h
  · intro f hf h
    simpa [M,hf] using M_geom_zero_of_not_tight Bruhat (fun _ _ h => h.length_le) f hf u v w h

theorem assemble_of_table_and_sweeps
    (table : ∀ (f : Fin n → ℤ) (hf : StrictMono f),
      DivisorTable (schubertCoverData (fun i => (f i : ℚ)) (fun _ _ h => Int.cast_lt.mpr (hf h)))
        (M_geom Bruhat f hf))
    (up : ∀ {b u v w : Perm n}, leftCover b u → Bruhat u w → Bruhat v w →
      codimImage u v w ≤ codimImage b v w + 1)
    (down : ∀ {u v w : Perm n}, Bruhat u w → Bruhat v w → 0 < codimImage u v w →
      ∃ b, leftCover b u ∧ codimImage b v w + 1 = codimImage u v w)
    (u v w : Perm n) :
    doubleSupport u v w ↔ ∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧ singleSupport u d w ∧ singleSupport b v w := by
  have bridge (p q z : Perm n) : doubleSupport p q z ↔ tight p q z := support_iff_tight_of_table table p q z
  apply PhaseTwo.assemble Bruhat _ _ _ u v w
  · intro x y z hx
    exact ((bridge _ _ _).mp (single_to_double hx)).1
  · intro b x y z hs
    apply hs.induction (P := fun x => Bruhat x z → doubleSupport b y z → doubleSupport x y z)
    · exact fun _ h => h
    · intro p q hc ih hq hb
      obtain ⟨_,hy,he⟩ := (bridge _ _ _).mp (ih (Bruhat.trans (.single hc.toBruhatCover) hq) hb)
      exact (bridge _ _ _).mpr ⟨hq,hy,PhaseTwo.up_tight he hc.choose_spec.2 (up hc hq hy)
        (dimension_bound_of_length _ _ _ hq.length_le)⟩
  · intro x y z hx
    apply PhaseTwo.ordinary_suffix y z (fun p => codimImage p y z) (fun ha hb => ha.trans hb) _ _ hx
    · intro p hp hzero
      have he := ((bridge _ _ _).mp hp).2.2
      exact (singleSupport_iff_double_and_length ..).mpr ⟨hp,by omega⟩
    · intro p hp hn
      obtain ⟨hz,hy,he⟩ := (bridge _ _ _).mp hp
      obtain ⟨b,hb,hk⟩ := down hz hy (Nat.pos_of_ne_zero hn)
      exact ⟨b,hb.toSuffix,(bridge _ _ _).mpr ⟨Bruhat.trans (.single hb.toBruhatCover) hz,hy,
        PhaseTwo.down_tight he hb.choose_spec.2 hk.symm⟩,by omega⟩

theorem imageDim_eq_of_kernel {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C] (φ : A →ₐ[ℚ] B) (ψ : A →ₐ[ℚ] C)
    (h : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom) : imageDim φ = imageDim ψ := by
  let e := (Ideal.quotientKerEquivRange φ).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℚ h).trans (Ideal.quotientKerEquivRange ψ))
  exact congrArg Cardinal.toNat e.trdeg_eq

theorem rangeSweep_le {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d) (i j : Fin n) :
    imageDim (genericSweep φ.rangeRestrict i j) ≤ imageDim φ + 1 := by
  apply swept_dim_le
  apply (trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).trans_lt
  rw [MvPolynomial.trdeg_of_isDomain]
  simp

theorem exists_outside_range {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d)
    (small : imageDim φ < Fintype.card (Entry n)) :
    ∃ G ∉ chartPoints φ.rangeRestrict, UnitUpper G := by
  classical
  have ni : ¬ Function.Injective φ := by
    intro hi
    have e := AlgEquiv.ofInjective φ hi
    have eq := congrArg Cardinal.toNat e.trdeg_eq
    rw [MvPolynomial.trdeg_of_isDomain] at eq
    exact small.ne (by simpa [imageDim] using eq.symm)
  obtain ⟨p,hp,hz⟩ : ∃ p ≠ 0, φ p = 0 := by
    by_contra! h
    apply ni
    intro a b hab
    apply sub_eq_zero.mp
    by_contra he
    exact h _ he (by simp [hab])
  obtain ⟨v,hv⟩ : ∃ v, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun r => by simpa using h r)
  refine ⟨upperMatrix v,?_,?_⟩
  · rintro ⟨_,η,he⟩
    have e : η.comp φ.rangeRestrict = MvPolynomial.aeval v := by
      ext i
      simpa [entries,upperMatrix,i.2] using he i
    apply hv
    change MvPolynomial.aeval v p = 0
    rw [← e,AlgHom.comp_apply]
    have hzero : φ.rangeRestrict p = 0 := Subtype.ext hz
    rw [hzero,map_zero]
  · exact ⟨fun i => by simp [upperMatrix],fun i j h => by simp [upperMatrix,h.asymm,h.ne']⟩

theorem exists_rangeSweep_succ {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d)
    (small : imageDim φ < Fintype.card (Entry n)) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧ imageDim (genericSweep φ.rangeRestrict i j) = imageDim φ + 1 :=
  exists_growing_adjacent φ.rangeRestrict φ.rangeRestrict_surjective (chartPoints_range_nonempty φ)
    (exists_outside_range φ small)


section RowAction

open Matrix

variable {R : Type} [CommRing R] {k : ℕ}

private theorem minor_injective {A : Sq n R} {h : k ≤ n} {I : Fin k → Fin n}
    (hn : pluckerMinor A h I ≠ 0) : Function.Injective I := by
  intro i j he
  by_contra hij
  exact hn (Matrix.det_zero_of_row_eq hij (funext fun _ => by simp [he]))

private theorem minor_row_step (A : Sq n R) (h : k ≤ n) (I : Fin k → Fin n) (hi : Function.Injective I)
    (a b : Fin n) (c : R) (s : Fin k) (hs : I s = a) :
    pluckerMinor (transvection a b c * A) h I =
      pluckerMinor A h I + c * pluckerMinor A h (Function.update I s b) := by
  let M := A.submatrix I (Fin.castLE h)
  let v := fun j : Fin k => A b (Fin.castLE h j)
  have old : (transvection a b c * A).submatrix I (Fin.castLE h) =
      M.updateRow s (M s + c • v) := by
    ext i j
    by_cases e : i = s
    · subst i
      simp [M,v,hs]
    · have ne := fun hh : I i = a => e (hi (hh.trans hs.symm))
      simpa only [M,Matrix.submatrix_apply,Matrix.updateRow_ne e] using Matrix.transvection_mul_apply_of_ne _ _ _ _ ne c A
  have rep : A.submatrix (Function.update I s b) (Fin.castLE h) = M.updateRow s v := by
    ext i j
    by_cases e : i = s <;> simp [e,M,v]
  unfold pluckerMinor
  rw [old,rep,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]

private theorem rowCount_stays {I : Fin k → Fin n} {s : Fin k} {a b : Fin n}
    (hs : I s = a) (adj : b.val = a.val + 1) {r : ℕ} (hr : r ≠ b.val) :
    rowCount (Function.update I s b) r = rowCount I r := by
  unfold rowCount
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = s
  · subst j
    simp only [Function.update_self,hs]
    split_ifs <;> omega
  · simp [e]

private theorem rowCount_step (I : Fin k → Fin n) (hi : Function.Injective I) (a : Fin n) :
    rowCount I a.val ≤ rowCount I (a.val+1) ∧ rowCount I (a.val+1) ≤ rowCount I a.val + 1 := by
  classical
  have eq : rowCount I (a.val+1) = rowCount I a.val + ∑ j : Fin k, (if I j = a then (1:ℤ) else 0) := by
    unfold rowCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  rw [eq]
  by_cases e : ∃ s, I s = a
  · obtain ⟨s,rfl⟩ := e
    simp [hi.eq_iff]
  · have ne (s) : I s ≠ a := fun he => e ⟨s,he⟩
    simp [ne]

private theorem pivotRank_step (u : Perm n) (k : ℕ) (a : Fin n) :
    prefixRank u k (a.val+1) = prefixRank u k a.val + (if (u.symm a).val < k then 1 else 0) := by
  unfold prefixRank
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (u.symm a)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (u.symm a))]
  simp only [Equiv.apply_symm_apply, Nat.lt_succ_self, and_true, lt_self_iff_false, and_false,if_false,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ne : (u j).val ≠ a.val := fun he => Finset.ne_of_mem_erase hj ((Equiv.eq_symm_apply u).mpr (Fin.ext he))
  split_ifs <;> omega

theorem upperRoot_preserves_opposite {A : Sq n R} {u : Perm n} {a b : Fin n} (adj : b.val = a.val+1)
    (asc : u.symm a < u.symm b) (hA : A ∈ oppositeLocus u) (c : R) :
    transvection a b c * A ∈ oppositeLocus u := by
  intro k hk I hn
  have hi := minor_injective hn
  have off (r : ℕ) (hr : r ≠ b.val) : rowCount I r ≤ prefixRank u k r := by
    by_cases he : pluckerMinor A hk I = 0
    · by_cases occurs : ∃ s, I s = a
      · obtain ⟨s,hs⟩ := occurs
        rw [minor_row_step _ _ _ hi _ _ _ _ hs,he,zero_add] at hn
        rw [← rowCount_stays hs adj hr]
        exact hA _ hk _ (right_ne_zero_of_mul hn) r
      · have ne (i) : I i ≠ a := fun h => occurs ⟨i,h⟩
        have eq : (transvection a b c * A).submatrix I (Fin.castLE hk) = A.submatrix I (Fin.castLE hk) := by
          ext i j
          simp [ne]
        exact (hn ((congrArg Matrix.det eq).trans he)).elim
    · exact hA _ hk I he r
  intro r
  by_cases e : r = b.val
  · subst r
    have low := off a.val (by omega)
    have high := off (b.val+1) (by omega)
    rw [pivotRank_step] at high
    rw [adj,pivotRank_step] at high ⊢
    have ha := rowCount_step I hi a
    have hb := (rowCount_step I hi b).1
    rw [adj] at hb
    change (u.symm a).val < (u.symm b).val at asc
    split_ifs at * <;> omega
  · exact off r e

theorem upperRoot_descent_subset {A : Sq n R} {u : Perm n} (i : Fin (n-1))
    (desc : inversionLength (adjSwap i * u) + 1 = inversionLength u)
    (ha : A ∈ oppositeLocus u) (c : R) :
    transvection (adjacentPositions i).1 (adjacentPositions i).2 c * A ∈ oppositeLocus (adjSwap i * u) := by
  have cov : leftCover (adjSwap i * u) u := ⟨i,by simp,desc.symm⟩
  apply upperRoot_preserves_opposite rfl _ (oppositeLocus_anti (.single cov.toBruhatCover) ha)
  rcases left_adjSwap_cases i (adjSwap i * u) with up | down
  · exact up.1
  · have h := down.2
    rw [adjSwap_mul_cancel] at h
    omega

theorem upperRoot_preserves_schubert {A : Sq n R} {w : Perm n} {a b : Fin n} (hab : a < b)
    (hA : A ∈ schubertLocus w) (c : R) : transvection a b c * A ∈ schubertLocus w := by
  intro k hk I hn r
  by_cases he : pluckerMinor A hk I = 0
  · by_cases occurs : ∃ s, I s = a
    · obtain ⟨s,hs⟩ := occurs
      rw [minor_row_step _ _ _ (minor_injective hn) _ _ _ _ hs,he,zero_add] at hn
      apply (hA _ hk _ (right_ne_zero_of_mul hn) r).trans
      apply Finset.sum_le_sum
      intro i _
      by_cases eq : i = s
      · subst i
        simp only [Function.update_self,hs]
        change a.val < b.val at hab
        split_ifs <;> omega
      · simp [eq]
    · have ne (i) : I i ≠ a := fun h => occurs ⟨i,h⟩
      have eq : (transvection a b c * A).submatrix I (Fin.castLE hk) = A.submatrix I (Fin.castLE hk) := by
        ext i j
        simp [ne]
      exact (hn ((congrArg Matrix.det eq).trans he)).elim
  · exact hA _ hk I he r

theorem upperRoot_richardson_ascent {A : Sq n R} {u w : Perm n} (i : Fin (n-1))
    (asc : inversionLength (adjSwap i * u) = inversionLength u + 1)
    (ha : A ∈ richardsonLocus u w) (c : R) :
    transvection (adjacentPositions i).1 (adjacentPositions i).2 c * A ∈ richardsonLocus u w := by
  refine ⟨upperRoot_preserves_schubert (Nat.lt_succ_self i.val) ha.1 c,
    upperRoot_preserves_opposite rfl ?_ ha.2 c⟩
  rcases left_adjSwap_cases i u with h | h
  · exact h.1
  · omega

theorem upperRoot_richardson_descent {A : Sq n R} {u w : Perm n} (i : Fin (n-1))
    (desc : inversionLength (adjSwap i * u) + 1 = inversionLength u)
    (ha : A ∈ richardsonLocus u w) (c : R) :
    transvection (adjacentPositions i).1 (adjacentPositions i).2 c * A ∈ richardsonLocus (adjSwap i * u) w :=
  ⟨upperRoot_preserves_schubert (Nat.lt_succ_self i.val) ha.1 c,upperRoot_descent_subset i desc ha.2 c⟩

theorem lowerRoot_preserves_opposite {A : Sq n R} {v : Perm n} {a b : Fin n} (hab : b < a)
    (hA : A ∈ oppositeLocus v) (c : R) : transvection a b c * A ∈ oppositeLocus v := by
  intro k hk I hn r
  by_cases he : pluckerMinor A hk I = 0
  · by_cases occurs : ∃ s, I s = a
    · obtain ⟨s,hs⟩ := occurs
      rw [minor_row_step _ _ _ (minor_injective hn) _ _ _ _ hs,he,zero_add] at hn
      apply le_trans _ (hA _ hk _ (right_ne_zero_of_mul hn) r)
      apply Finset.sum_le_sum
      intro i _
      by_cases eq : i = s
      · subst i
        simp only [Function.update_self,hs]
        change b.val < a.val at hab
        split_ifs <;> omega
      · simp [eq]
    · have ne (i) : I i ≠ a := fun h => occurs ⟨i,h⟩
      have eq : (transvection a b c * A).submatrix I (Fin.castLE hk) = A.submatrix I (Fin.castLE hk) := by
        ext i j
        simp [ne]
      exact (hn ((congrArg Matrix.det eq).trans he)).elim
  · exact hA _ hk I he r

theorem upper_schubert_iff {G A : Sq n R} {w : Perm n} (hG : UnitUpper G) :
    G * A ∈ schubertLocus w ↔ A ∈ schubertLocus w := by
  have act {X : Sq n R} (gen : X ∈ adjacentGenerated n R) : ∀ B ∈ schubertLocus w, X * B ∈ schubertLocus w := by
    induction gen using Submonoid.closure_induction with
    | one => simp
    | mem x hx =>
      obtain ⟨i,j,c,adj,rfl⟩ := hx
      exact fun _ h => upperRoot_preserves_schubert (show i.val < j.val by omega) h _
    | mul x y _ _ hx hy => intro B h; rw [Matrix.mul_assoc]; exact hx _ (hy _ h)
  have gen := unitUpper_generated _ hG
  obtain ⟨H,hH,eq⟩ := generated_inverse gen
  refine ⟨fun h => ?_,act gen _⟩
  simpa only [← Matrix.mul_assoc,mul_eq_one_comm.mp eq,Matrix.one_mul] using act hH _ h

theorem lower_opposite_iff {G A : Sq n R} {v : Perm n} (hG : UnitUpper G.transpose) :
    G * A ∈ oppositeLocus v ↔ A ∈ oppositeLocus v := by
  have act {X : Sq n R} (gen : X ∈ adjacentGenerated n R) : ∀ B ∈ oppositeLocus v, X.transpose * B ∈ oppositeLocus v := by
    induction gen using Submonoid.closure_induction with
    | one => simp
    | mem x hx =>
      obtain ⟨i,j,c,adj,rfl⟩ := hx
      intro B h
      rw [show (Matrix.transvection i j c).transpose = Matrix.transvection j i c by simp [Matrix.transvection]]
      exact lowerRoot_preserves_opposite (show i.val < j.val by omega) h _
    | mul x y _ _ hx hy => intro B h; rw [Matrix.transpose_mul,Matrix.mul_assoc]; exact hy _ (hx _ h)
  have gen := unitUpper_generated _ hG
  obtain ⟨H,hH,eq⟩ := generated_inverse gen
  have prod := congrArg Matrix.transpose eq
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at prod
  exact ⟨fun h => by simpa only [← Matrix.mul_assoc,prod,Matrix.one_mul] using act hH _ h,
    fun h => by simpa only [Matrix.transpose_transpose] using act gen _ h⟩

end RowAction


theorem sweep_ker_range {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d) (i j : Fin n) :
    RingHom.ker (genericSweep φ.rangeRestrict i j).toRingHom = RingHom.ker (genericSweep φ i j).toRingHom := by
  let ψ := Polynomial.mapAlgHom φ.range.val
  have eq : ψ.comp (genericSweep φ.rangeRestrict i j) = genericSweep φ i j := by
    ext p
    by_cases h : p.1.2 = j
    · simp only [AlgHom.comp_apply,genericSweep,MvPolynomial.aeval_X,entries,sweepMatrix,h,
        Matrix.mul_transvection_apply_same, Matrix.map_apply,ψ,Polynomial.coe_mapAlgHom,
        Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
      congr 2 <;> unfold upperMatrix <;> split <;> simp
    · simp [ψ,genericSweep,entries,sweepMatrix,h,upperMatrix,p.2]
  have inj : Function.Injective ψ := Polynomial.map_injective _ Subtype.val_injective
  ext p
  change _ = 0 ↔ genericSweep φ i j p = 0
  rw [← eq,AlgHom.comp_apply,← map_zero ψ,inj.eq_iff]
  rfl

def sweptIndex (i : Fin (n-1)) (u : Perm n) :=
  if inversionLength (adjSwap i * u) < inversionLength u then adjSwap i * u else u

def chartSweepKernels (u v w : Perm n) : Prop :=
  ∀ i : Fin (n-1), RingHom.ker (genericSweep (chartMap u v w) (adjacentPositions i).1
      (adjacentPositions i).2).toRingHom = RingHom.ker (chartMap (sweptIndex i u) v w).toRingHom

theorem codim_up_le_of_kernels {u v w b : Perm n} (hs : chartSweepKernels u v w) (hc : leftCover b u) :
    codimImage u v w ≤ codimImage b v w + 1 := by
  obtain ⟨i,he,hl⟩ := hc
  have eq : adjSwap i * u = b := by rw [he,adjSwap_mul_cancel]
  have idx : sweptIndex i u = b := by simp [sweptIndex,eq,hl]
  let φ := chartMap u v w
  have dim := imageDim_eq_of_kernel _ _ ((sweep_ker_range φ _ _).trans (hs i))
  let dimOf := fun x : Perm n => imageDim (chartMap x v w)
  change _ = dimOf (sweptIndex i u) at dim
  rw [idx] at dim
  have bound := rangeSweep_le φ (adjacentPositions i).1 (adjacentPositions i).2
  rw [dim] at bound
  unfold codimImage
  change imageDim (chartMap b v w) ≤ imageDim (chartMap u v w) + 1 at bound
  omega

theorem exists_growing_descent_of_kernels {u v w : Perm n} (hs : chartSweepKernels u v w)
    (pos : 0 < codimImage u v w) :
    ∃ b, leftCover b u ∧ codimImage b v w + 1 = codimImage u v w := by
  let φ := chartMap u v w
  have sm : imageDim φ < Fintype.card (Entry n) := Nat.sub_pos_iff_lt.mp pos
  obtain ⟨a,b,hab,grow⟩ := exists_rangeSweep_succ φ sm
  let i : Fin (n-1) := ⟨a.val,by have := b.isLt; omega⟩
  have ha : (adjacentPositions i).1 = a := Fin.ext rfl
  have hb : (adjacentPositions i).2 = b := Fin.ext hab
  have eq := imageDim_eq_of_kernel _ _ ((sweep_ker_range φ _ _).trans (hs i))
  rw [ha,hb,grow] at eq
  let dimOf := fun x : Perm n => imageDim (chartMap x v w)
  change dimOf u + 1 = dimOf (sweptIndex i u) at eq
  have hd : inversionLength (adjSwap i * u) < inversionLength u := by
    by_contra hn
    rw [show sweptIndex i u = u from if_neg hn] at eq
    omega
  rw [show sweptIndex i u = _ from if_pos hd] at eq
  have len := left_adjSwap_cases i u
  refine ⟨_,⟨i,(adjSwap_mul_cancel i u).symm,by omega⟩,?_⟩
  unfold codimImage
  have bound := image_le_entries (chartMap (adjSwap i * u) v w)
  change imageDim (chartMap u v w) + 1 = imageDim (chartMap (adjSwap i * u) v w) at eq
  omega


theorem mem_sweepKer_iff_vanishes {d : ℕ} (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] ChartField d)
    (i j : Fin n) (p : MvPolynomial (Entry n) ℚ) : p ∈ RingHom.ker (genericSweep φ i j).toRingHom ↔
      ∀ G ∈ chartPoints φ.rangeRestrict, ∀ c : ℚ, MvPolynomial.eval (entries (G * Matrix.transvection i j c)) p = 0 := by
  rw [← sweep_ker_range]
  let q := genericSweep φ.rangeRestrict i j p
  have spec (G : Sq n ℚ) (hg : UnitUpper G) (η : φ.range →ₐ[ℚ] ℚ)
      (he : ∀ l, η (φ.rangeRestrict (MvPolynomial.X l)) = entries G l) (c : ℚ) :
      Polynomial.aevalTower η c q = MvPolynomial.eval (entries (G * Matrix.transvection i j c)) p := by
    have eq := sweep_specialize φ.rangeRestrict η c i j
    simp_rw [he] at eq
    rw [upperMatrix_entries G hg] at eq
    exact DFunLike.congr_fun eq p
  change q = 0 ↔ _
  constructor
  · intro h G hG c
    obtain ⟨hg,η,he⟩ := hG
    rw [← spec G hg η he c,h,map_zero]
  · intro vanish
    ext m
    by_contra hn
    obtain ⟨z,hz⟩ := φ.rangeRestrict_surjective (q.coeff m)
    have ne : φ z ≠ 0 := by
      intro h
      have ez : φ.rangeRestrict z = 0 := Subtype.ext h
      exact hn (by rw [← hz,ez,Polynomial.coeff_zero])
    obtain ⟨η,nonzero⟩ := range_point_avoiding φ z ne
    let x (l : Entry n) := η (φ.rangeRestrict (MvPolynomial.X l))
    let G := upperMatrix x
    have hg : UnitUpper G := ⟨fun l => by simp [G,upperMatrix],fun a b h => by simp [G,upperMatrix,h.asymm,h.ne']⟩
    have he (l) : η (φ.rangeRestrict (MvPolynomial.X l)) = entries G l := by simp [G,entries,upperMatrix,l.2,x]
    have zero : q.map η.toRingHom = 0 := by
      apply Polynomial.funext
      intro c
      rw [Polynomial.eval_zero,Polynomial.eval_map]
      exact (spec G hg η he c).trans (vanish G ⟨hg,η,he⟩ c)
    have co := congrArg (fun r : Polynomial ℚ => r.coeff m) zero
    apply nonzero
    rw [hz]
    simpa using co


def incidenceImage (u v w : Perm n) : Set (Sq n ℚ) :=
  {G | UnitUpper G ∧ ∃ Y : Sq n ℚ, Y.det ≠ 0 ∧ Y ∈ richardsonLocus u w ∧ G * Y ∈ richardsonLocus v w}

def incidenceDense (u v w : Perm n) : Prop :=
  ∀ p : MvPolynomial (Entry n) ℚ, p ∈ RingHom.ker (chartMap u v w).toRingHom ↔
    ∀ G ∈ incidenceImage u v w, MvPolynomial.eval (entries G) p = 0

def translatePolynomial (i j : Fin n) (c : ℚ) : MvPolynomial (Entry n) ℚ →ₐ[ℚ] MvPolynomial (Entry n) ℚ :=
  MvPolynomial.aeval (entries ((upperMatrix MvPolynomial.X) * Matrix.transvection i j (MvPolynomial.C c)))

private theorem translate_eval (i j : Fin n) (c : ℚ) (G : Sq n ℚ) (hG : UnitUpper G)
    (p : MvPolynomial (Entry n) ℚ) : MvPolynomial.eval (entries G) (translatePolynomial i j c p) =
      MvPolynomial.eval (entries (G * Matrix.transvection i j c)) p := by
  let e := MvPolynomial.aeval (R := ℚ) (entries G)
  have matrix : (upperMatrix (MvPolynomial.X (R := ℚ) (σ := Entry n))).map e = G := by
    rw [← upperMatrix_entries G hG]
    ext a b
    by_cases h : a < b
    · simp [upperMatrix,h,e,entries]
    · simp [upperMatrix,h,apply_ite]
  have eq : e.comp (translatePolynomial i j c) = MvPolynomial.aeval (entries (G * Matrix.transvection i j c)) := by
    ext z
    simp only [AlgHom.comp_apply,translatePolynomial,MvPolynomial.aeval_X,entries]
    change e.toRingHom.mapMatrix _ _ _ = _
    rw [map_mul]
    rw [show e.toRingHom.mapMatrix (upperMatrix MvPolynomial.X) = G from matrix]
    have et : e.toRingHom.mapMatrix (Matrix.transvection i j (MvPolynomial.C c)) = Matrix.transvection i j c := by
      ext a b
      change e (Matrix.transvection i j _ a b) = _
      simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply]
      split_ifs <;> simp [e]
    rw [et]
  exact DFunLike.congr_fun eq p

theorem mem_sweepKer_iff_incidence {u v w : Perm n} (dense : incidenceDense u v w)
    (i j : Fin n) (p : MvPolynomial (Entry n) ℚ) :
    p ∈ RingHom.ker (genericSweep (chartMap u v w) i j).toRingHom ↔
      ∀ G ∈ incidenceImage u v w, ∀ c : ℚ, MvPolynomial.eval (entries (G * Matrix.transvection i j c)) p = 0 := by
  rw [mem_sweepKer_iff_vanishes]
  constructor
  · intro hm G hG c
    rw [← translate_eval i j c G hG.1 p]
    apply (dense _).mp _ G hG
    apply (mem_chartKer_iff_vanishes _ _).mpr
    intro U hU
    rw [translate_eval i j c U hU.1]
    exact hm U hU c
  · intro hm U hU c
    rw [← translate_eval i j c U hU.1 p]
    apply (mem_chartKer_iff_vanishes _ _).mp _ U hU
    apply (dense _).mpr
    intro G hG
    rw [translate_eval i j c G hG.1]
    exact hm G hG c

private theorem right_move_incidence {u b v w : Perm n} (i : Fin (n-1))
    (move : ∀ Y ∈ richardsonLocus (R := ℚ) u w, ∀ c : ℚ,
      Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c * Y ∈ richardsonLocus b w)
    {G : Sq n ℚ} (hG : G ∈ incidenceImage u v w) (c : ℚ) :
    G * Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c ∈ incidenceImage b v w := by
  let a := (adjacentPositions i).1
  let j := (adjacentPositions i).2
  have lt : a < j := Nat.lt_succ_self i.val
  obtain ⟨hg,Y,det,hy,hx⟩ := hG
  refine ⟨hg.transvection lt c,Matrix.transvection a j (-c) * Y,?_,move _ hy _,?_⟩
  · simpa [Matrix.det_mul,lt.ne] using det
  · simpa [a,j,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.transvection a j c),
      Matrix.transvection_mul_transvection_same _ _ lt.ne] using hx

theorem ascent_sweep_ker {u v w : Perm n} (dense : incidenceDense u v w) (i : Fin (n-1))
    (asc : inversionLength (adjSwap i * u) = inversionLength u + 1) :
    RingHom.ker (genericSweep (chartMap u v w) (adjacentPositions i).1 (adjacentPositions i).2).toRingHom =
      RingHom.ker (chartMap u v w).toRingHom := by
  ext p
  rw [mem_sweepKer_iff_incidence dense,dense]
  constructor
  · exact fun h G hG => by simpa using h G hG 0
  · intro h G hG c
    exact h _ (right_move_incidence i (fun _ hy s => upperRoot_richardson_ascent i asc hy s) hG c)

/-- Vanishing on the incidence points whose source flag can be moved to the
higher opposite Richardson locus suffices to test vanishing on the full incidence. -/
def descentIncidenceDense (u v w : Perm n) (i : Fin (n-1)) : Prop :=
  ∀ p : MvPolynomial (Entry n) ℚ,
    (∀ G ∈ incidenceImage (adjSwap i * u) v w, (∃ c : ℚ,
      G * Matrix.transvection (adjacentPositions i).1 (adjacentPositions i).2 c ∈ incidenceImage u v w) →
      MvPolynomial.eval (entries G) p = 0) →
    ∀ G ∈ incidenceImage (adjSwap i * u) v w, MvPolynomial.eval (entries G) p = 0

theorem descent_sweep_ker {u v w : Perm n} (i : Fin (n-1))
    (desc : inversionLength (adjSwap i * u) + 1 = inversionLength u)
    (old : incidenceDense u v w) (new : incidenceDense (adjSwap i * u) v w)
    (liftable : descentIncidenceDense u v w i) :
    RingHom.ker (genericSweep (chartMap u v w) (adjacentPositions i).1 (adjacentPositions i).2).toRingHom =
      RingHom.ker (chartMap (adjSwap i * u) v w).toRingHom := by
  ext p
  rw [mem_sweepKer_iff_incidence old,new]
  constructor
  · intro h
    apply liftable
    rintro G _ ⟨c,hc⟩
    have ne : (adjacentPositions i).1 ≠ (adjacentPositions i).2 := (Nat.lt_succ_self i.val).ne ∘ congrArg Fin.val
    simpa [Matrix.mul_assoc,Matrix.transvection_mul_transvection_same _ _ ne] using h _ hc (-c)
  · intro h G hG c
    exact h _ (right_move_incidence i (fun _ hy s => upperRoot_richardson_descent i desc hy s) hG c)

structure sweepDensity (n : ℕ) : Prop where
  incidence : ∀ (u v w : Perm n), Bruhat u w → Bruhat v w → incidenceDense u v w
  descent : ∀ (u v w : Perm n) (i : Fin (n-1)), Bruhat u w → Bruhat v w →
    inversionLength (adjSwap i * u) + 1 = inversionLength u → descentIncidenceDense u v w i

theorem chartSweepKernels_of_density (density : sweepDensity n) {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    chartSweepKernels u v w := by
  intro i
  let kerOf := fun x : Perm n => RingHom.ker (chartMap x v w).toRingHom
  change _ = kerOf (sweptIndex i u)
  rcases left_adjSwap_cases i u with up | down
  · rw [show sweptIndex i u = u from if_neg (by omega)]
    exact ascent_sweep_ker (density.incidence _ _ _ hu hv) i up.2
  · have hc : leftCover (adjSwap i * u) u := ⟨i,by simp,down.2.symm⟩
    rw [show sweptIndex i u = adjSwap i * u from if_pos (by omega)]
    exact descent_sweep_ker i down.2 (density.incidence _ _ _ hu hv)
      (density.incidence _ _ _ (Bruhat.trans (.single hc.toBruhatCover) hu) hv)
      (density.descent _ _ _ i hu hv down.2)

theorem codim_up_le (density : sweepDensity n) {b u v w : Perm n} (hc : leftCover b u) (hu : Bruhat u w) (hv : Bruhat v w) :
    codimImage u v w ≤ codimImage b v w + 1 :=
  codim_up_le_of_kernels (chartSweepKernels_of_density density hu hv) hc

theorem exists_growing_descent (density : sweepDensity n) {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (pos : 0 < codimImage u v w) : ∃ b, leftCover b u ∧ codimImage b v w + 1 = codimImage u v w :=
  exists_growing_descent_of_kernels (chartSweepKernels_of_density density hu hv) pos


private theorem transporter_sections {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    let d := chartDim u v w
    let V := chartColumns (d := d) (markedWord v (chartWord w)) 0
    UnitUpper (echelon w V.1) ∧ UnitUpper (echelon w (chartColumns (d := d) (markedWord u (chartWord w)) V.2).1) := by
  let d := chartDim u v w
  let s := (chartColumns (d := d) (markedWord v (chartWord w)) 0).2
  have count := chart_parameter_count hu hv
  change (chartColumns (d := d) (markedWord u (chartWord w)) s).2 + _ = d at count
  rw [chartColumns_offset hu] at count
  have e : s = 0 + (inversionLength w - inversionLength v) := chartColumns_offset hv 0
  exact ⟨echelon_unitUpper hv d 0 (by omega),echelon_unitUpper hu d s (by omega)⟩

theorem codimImage_swap {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    codimImage u v w = codimImage v u w :=
  TorusSwap.codimImage_swap u v w hu hv (transporter_sections hu hv).1 (transporter_sections hu hv).2

theorem M_geom_swap (f : Fin n → ℤ) (hf : StrictMono f) (u v w : Perm n) :
    M_geom Bruhat f hf u v w = M_geom Bruhat f hf v u w :=
  TorusSwap.M_geom_swap f hf u v w (fun hu hv => (transporter_sections hu hv).1) (fun hu hv => (transporter_sections hu hv).2)

def divisorStep (n : ℕ) : Prop :=
  ∀ (f : Fin n → ℤ) (hf : StrictMono f) (u v w : Perm n), Bruhat u w → Bruhat v w → v ≠ w →
    let t := fun i => (f i : ℚ)
    (MvPolynomial.eval t (H_poly w) - MvPolynomial.eval t (H_poly v)) * M_geom Bruhat f hf u v w =
      (∑ z ∈ higherCovers v, coverWeight v z * M_geom Bruhat f hf u z w) -
        ∑ z ∈ lowerCovers w, coverWeight z w * M_geom Bruhat f hf u v z

theorem main_of_divisorStep (density : ∀ n : ℕ, sweepDensity n) (divisor_step : ∀ n : ℕ, divisorStep n) :
    ∀ (n : ℕ) (u v w : Perm n), doubleSupport u v w ↔ ∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧ singleSupport u d w ∧ singleSupport b v w := by
  intro n u v w
  apply assemble_of_table_and_sweeps _ (codim_up_le (density n)) (exists_growing_descent (density n))
  intro f hf
  refine ⟨?_,M_geom_swap f hf,StabilizerDiag.M_geom_diag f hf,?_⟩
  · intro a b z h
    change ¬ (Bruhat a z ∧ Bruhat b z) at h
    simp [M_geom,h]
  · exact fun hu hv hn => divisor_step n f hf _ _ _ hu hv hn


private def overField {K : Type} [Field K] (E : Subfield K) (A : Sq n K) := ∀ i j, A i j ∈ E

private theorem over_mul {K : Type} [Field K] {E : Subfield K} {A B : Sq n K}
    (ha : overField E A) (hb : overField E B) : overField E (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact E.sum_mem fun l _ => E.mul_mem (ha i l) (hb l j)

private theorem over_inv {K : Type} [Field K] {E : Subfield K} {A : Sq n K}
    (ha : overField E A) (unit : UnitUpper A) : overField E A⁻¹ := by
  let B : Sq n E := fun i j => ⟨A i j,ha i j⟩
  have ub : UnitUpper B := ⟨fun i => Subtype.ext (unit.1 i),fun i j h => Subtype.ext (unit.2 i j h)⟩
  have eq := TorusSwap.map_upper_inverse E.subtype B ub
  change _ = A⁻¹ at eq
  exact fun i j => (congrArg (fun M : Sq n K => M i j) eq) ▸ (B⁻¹ i j).property

private theorem over_minor {K : Type} [Field K] {E : Subfield K} {A : Sq n K} (ha : overField E A)
    {k : ℕ} (h : k ≤ n) (I : Fin k → Fin n) : pluckerMinor A h I ∈ E := by
  let M : Sq k E := fun i j => ⟨A (I i) (Fin.castLE h j),ha _ _⟩
  change (E.subtype.mapMatrix M).det ∈ E
  rw [← E.subtype.map_det M]
  exact M.det.property

private theorem norm_over {K : Type} [Field K] {E : Subfield K} {A : Sq n K} {w : Perm n}
    (cell : chartCell w A) (ha : overField E A) : overField E (echelon w A) := by
  intro i j
  obtain ⟨l,rfl⟩ := w.surjective j
  rw [echelon_entry_plucker_ratio cell]
  exact E.div_mem (over_minor ha _ _) (over_minor ha _ _)

private theorem canon_frame {K : Type} [Field K] {w : Perm n} {A : Sq n K} (ha : chartCell w A) :
    cellFrame w ((echelon w A).submatrix id w) := by
  obtain ⟨C,B,hc,hB,det,rfl⟩ := ha
  rw [echelon_of_cellFrame hc hB det]
  have e : (C.submatrix id w.symm).submatrix id w = C := by ext; simp
  rw [e]
  exact hc

private theorem stab_reindex_upper (d : ℕ) (w : Perm n) (k : ℕ) :
    UnitUpper ((stabilizerChart d w k).submatrix w w) := by
  refine ⟨fun i => (stabilizerChart_unitUpper d w k).1 _,?_⟩
  intro i j h
  change stabilizerChart d w k (w i) (w j) = 0
  rw [StabilizerDiag.stabilizer_all_entries]
  simp [StabilizerDiag.mem_freePairs,w.injective.ne h.ne',h.asymm]

private theorem incidence_source_recovery {K : Type} [Field K] {w : Perm n} {E : Subfield K} {V U H : Sq n K}
    (uv : UnitUpper V) (uu : UnitUpper U) (uh : UnitUpper H) (wh : UnitUpper (H.submatrix w w))
    (cu : cellFrame w (U.submatrix id w)) (knownV : overField E V)
    (knownG : overField E (V * H * U⁻¹)) : overField E U ∧ overField E H := by
  let G := V * H * U⁻¹
  let D := H.submatrix w w
  let Y := (G⁻¹ * V).submatrix id w
  have hu := TorusSwap.upper_inverse uu
  have hg := TorusSwap.upper_inverse ((uv.mul uh).mul hu.1)
  have eq : G * U = V * H := by simp [G,Matrix.mul_assoc,hu.2.2]
  have back : G⁻¹ * V * H = U := by
    rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,hg.2.2,Matrix.one_mul]
  have sd : Y * D = U.submatrix id w := by
    change (G⁻¹ * V).submatrix id w * H.submatrix w w = _
    rw [Matrix.submatrix_mul_equiv,back]
  have hD := TorusSwap.upper_inverse wh
  have Yeq : Y = U.submatrix id w * D⁻¹ := by
    rw [← sd,Matrix.mul_assoc,show D * D⁻¹ = 1 from hD.2.1,Matrix.mul_one]
  have upper : D⁻¹.IsUpperTriangular := fun _ _ ht => hD.1.2 _ _ ht
  have det : D⁻¹.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular upper]
    have diag (i) : D⁻¹ i i = 1 := hD.1.1 i
    simp [diag]
  have Ycell : chartCell w Y := ⟨_,_,cu,upper,det,Yeq⟩
  have Yover : overField E Y := fun r j => over_mul (over_inv knownG ((uv.mul uh).mul uu.inv)) knownV r (w j)
  have Uover := norm_over Ycell Yover
  rw [Yeq,echelon_of_cellFrame cu upper det] at Uover
  have Du : overField E U := fun r j => by simpa using Uover r j
  refine ⟨Du,?_⟩
  have hV := TorusSwap.upper_inverse uv
  have he : V⁻¹ * (G * U) = H := by rw [eq,← Matrix.mul_assoc,hV.2.2,Matrix.one_mul]
  exact he ▸ over_mul (over_inv knownV uv) (over_mul knownG Du)

def targetSection (u v w : Perm n) : Sq n (ChartField (chartDim u v w)) :=
  echelon w (chartColumns (markedWord v (chartWord w)) 0).1

theorem incidence_chart_generates {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (E : IntermediateField ℚ (ChartField (chartDim u v w)))
    (target : ∀ i j, targetSection u v w i j ∈ E) (group : ∀ i j, transporter u v w i j ∈ E) : E = ⊤ := by
  let d := chartDim u v w
  let A := chartColumns (d := d) (markedWord v (chartWord w)) 0
  let B := chartColumns (d := d) (markedWord u (chartWord w)) A.2
  let V := echelon w A.1
  let U := echelon w B.1
  let H := stabilizerChart d w B.2
  obtain ⟨uv,uu⟩ := transporter_sections hu hv
  have count : B.2 + stabilizerParameters w = d := chart_parameter_count hu hv
  have e1 : A.2 = 0 + (inversionLength w - inversionLength v) := chartColumns_offset hv 0
  have e2 : B.2 = A.2 + (inversionLength w - inversionLength u) := chartColumns_offset hu A.2
  have b2 : A.2 + (inversionLength w - inversionLength u) ≤ d := by omega
  have b1 : 0 + (inversionLength w - inversionLength v) ≤ d := by omega
  have cu := canon_frame (chartColumns_cell hu d A.2 b2)
  obtain ⟨source,stab⟩ := incidence_source_recovery (E := E.toSubfield) uv uu
    (stabilizerChart_unitUpper d w B.2) (stab_reindex_upper d w B.2) cu target group
  apply chartField_eq_of_parameters
  intro i
  by_cases first : i.val < A.2
  · exact chartColumns_recover_parameters hv d 0 b1 E.toSubfield target (Nat.zero_le _) (e1 ▸ first)
  by_cases second : i.val < B.2
  · exact chartColumns_recover_parameters hu d A.2 b2 E.toSubfield source (Nat.le_of_not_gt first) (e2 ▸ second)
  let pairs := StabilizerDiag.freePairs w
  have size : pairs.length = stabilizerParameters w := rfl
  let idx := i.val - B.2
  have hi : idx < pairs.length := by dsimp [idx]; have := i.isLt; change i.val < d at this; omega
  let a := pairs[idx]'hi
  have amem : a ∈ StabilizerDiag.freePairs w := List.getElem_mem hi
  have got := stab a.1 a.2
  change stabilizerChart d w B.2 a.1 a.2 ∈ E at got
  have lt := ((StabilizerDiag.mem_freePairs w a).mp amem).1
  have ix : pairs.idxOf a = idx := (StabilizerDiag.freePairs_nodup w).idxOf_getElem idx hi
  rw [StabilizerDiag.stabilizer_all_entries,if_pos amem,Matrix.one_apply_ne lt.ne,zero_add] at got
  have sum : B.2 + idx = i.val := by dsimp [idx]; omega
  simpa only [show (StabilizerDiag.freePairs w).idxOf (a.1,a.2) = idx from ix,sum] using got


abbrev FlagMinorIndex (n : ℕ) := (j : Fin n) → Fin (j.val+1) → Fin n

def segrePivot (w : Perm n) : FlagMinorIndex n := fun j l => w (Fin.castLE j.isLt l)

def incidenceSegre (u v w : Perm n) (I : FlagMinorIndex n) : ChartField (chartDim u v w) :=
  ∏ j : Fin n, pluckerMinor ((targetSection u v w).submatrix id w) j.isLt (I j)

private theorem fullPivot_eq_one {K : Type} [Field K] {w : Perm n} {C : Sq n K} (frame : cellFrame w C) (k : ℕ) (h : k ≤ n) :
    pluckerMinor C h (fun i => w (Fin.castLE h i)) = 1 := by
  let c := Fin.castLE h
  let M := C.submatrix (fun j => w (c j)) c
  have tri : M.IsLowerTriangular := fun _ _ ht => frame.2.2 _ _ ht
  have diag (i) : M i i = 1 := frame.1 _
  change M.det = _
  simp [Matrix.det_of_isLowerTriangular _ tri,diag]

private theorem incidence_target_frame {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    cellFrame w ((targetSection u v w).submatrix id w) := by
  have hb : 0 + (inversionLength w - inversionLength v) ≤ chartDim u v w := by
    have hc := chart_parameter_count hu hv
    dsimp only at hc
    rw [chartColumns_offset hu,chartColumns_offset hv] at hc
    omega
  exact canon_frame (chartColumns_cell hv _ _ hb)

theorem incidenceSegre_pivot {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    incidenceSegre u v w (segrePivot w) = 1 := by
  unfold incidenceSegre segrePivot
  simp [fullPivot_eq_one (incidence_target_frame hu hv)]

theorem incidenceSegre_generates {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    IntermediateField.adjoin ℚ (((chartMap u v w).range : Set (ChartField (chartDim u v w))) ∪
      Set.range (fun I => incidenceSegre u v w I / incidenceSegre u v w (segrePivot w))) = ⊤ := by
  let E := IntermediateField.adjoin ℚ (((chartMap u v w).range : Set (ChartField (chartDim u v w))) ∪
    Set.range (fun I => incidenceSegre u v w I / incidenceSegre u v w (segrePivot w)))
  apply incidence_chart_generates hu hv
  · intro r j
    obtain ⟨l,rfl⟩ := w.surjective j
    let I : FlagMinorIndex n := Function.update (segrePivot w) l (pivotEntryRows w l r)
    have factor (k : Fin n) (hk : k ≠ l) : pluckerMinor ((targetSection u v w).submatrix id w) k.isLt (I k) = 1 := by
      rw [show I k = segrePivot w k from Function.update_of_ne hk ..]
      exact fullPivot_eq_one (incidence_target_frame hu hv) _ k.isLt
    have eq : incidenceSegre u v w I = targetSection u v w r (w l) := by
      rw [incidenceSegre,Finset.prod_eq_single l (fun k _ hk => factor k hk) (by simp)]
      simp only [I,Function.update_self]
      exact frame_entry_minor (incidence_target_frame hu hv) r l
    apply IntermediateField.subset_adjoin
    exact Or.inr ⟨I,by simp only [incidenceSegre_pivot hu hv,div_one,eq]⟩
  · intro r j
    rcases lt_trichotomy r j with h | h | h
    · apply IntermediateField.subset_adjoin
      exact Or.inl ⟨MvPolynomial.X ⟨(r,j),h⟩,by simp [chartMap]⟩
    · subst j
      rw [(transporter_unitUpper hu hv).1]
      exact E.one_mem
    · rw [(transporter_unitUpper hu hv).2 _ _ h]
      exact E.zero_mem


private theorem cover_patch_formula {R : Type} [CommRing R] (z : Perm n) {a b : Fin n} (ab : a < b) (L : Sq n R) :
    L.submatrix z.symm id =
      (removeCoverEntry L a b).submatrix z.symm z.symm * rootLine z a b (L b a) := by
  rw [rootLine_eq_matrix,Matrix.submatrix_mul_equiv,cover_patch_right_inverse L ab]

private theorem recover_cover_action {R : Type} [CommRing R] (z : Perm n) {a b : Fin n} (ab : a < b)
    {G L : Sq n R} (t : R) (diag : G (z b) (z b) = 1) (zero : G (z b) (z a) = 0)
    (eq : L.submatrix z.symm id = G * rootLine z a b t) :
    (removeCoverEntry L a b).submatrix z.symm z.symm = G := by
  let X := G.submatrix z z
  have prod : L = X * Matrix.transvection b a t := by
    have e := congrArg (fun M : Sq n R => M.submatrix z id) eq
    rw [rootLine_eq_matrix] at e
    rw [Matrix.submatrix_mul _ _ z z id z.bijective] at e
    have cancel (A : Sq n R) : (A.submatrix z.symm id).submatrix z id = A := by ext; simp
    rw [cancel,cancel] at e
    exact e
  have rm := (cover_patch_left_inverse X ab t zero diag).2
  rw [prod,rm]
  ext i j
  simp [X]

theorem schubert_cover_patch {R : Type} [CommRing R] {z w : Perm n} {a b : Fin n} (ab : a < b)
    (eq : w = z * Equiv.swap a b) (len : inversionLength w = inversionLength z + 1)
    (L : Sq n R) (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular) :
    L.submatrix z.symm id ∈ schubertLocus w ↔ UnitUpper ((removeCoverEntry L a b).submatrix z.symm z.symm) := by
  have cover : BruhatCover z w := ⟨a,b,ab,eq,len⟩
  have asc := BruhatCover.ascending ab eq len
  constructor
  · intro hm
    obtain ⟨G,N,hG,dN,tN,nN,prod⟩ := split_schubert_patch z L diag lower
    have inz := (upper_schubert_iff hG).mp (prod ▸ hm)
    have line := sparse_matrix_rootLine z ab N dN tN (schubert_cover_normal_slice ab eq len N dN tN nN inz)
    rw [line] at prod
    rw [recover_cover_action z ab _ (hG.1 _) (hG.2 _ _ asc) prod]
    exact hG
  · intro shape
    rw [cover_patch_formula z ab,upper_schubert_iff shape]
    exact rootLine_mem_schubert (.single cover) (eq ▸ Bruhat.refl _) _

theorem opposite_cover_patch {R : Type} [CommRing R] {v z : Perm n} {a b : Fin n} (ab : a < b)
    (eq : z = v * Equiv.swap a b) (len : inversionLength z = inversionLength v + 1)
    (L : Sq n R) (diag : ∀ i, L i i = 1) (lower : L.IsLowerTriangular) :
    L.submatrix z.symm id ∈ oppositeLocus v ↔ UnitUpper ((removeCoverEntry L a b).submatrix z.symm z.symm).transpose := by
  have cover : BruhatCover v z := ⟨a,b,ab,eq,len⟩
  have desc : z b < z a := by rw [eq]; simpa using BruhatCover.ascending ab eq len
  constructor
  · intro hm
    obtain ⟨G,N,hG,dN,tN,nN,prod⟩ := split_opposite_patch z L diag lower
    have inz := (lower_opposite_iff hG).mp (prod ▸ hm)
    have line := sparse_matrix_rootLine z ab N dN tN (opposite_cover_normal_slice ab eq len N dN tN nN inz)
    rw [line] at prod
    rw [recover_cover_action (G := G) z ab _ (show G (z b) (z b) = 1 from hG.1 _) (show G (z b) (z a) = 0 from hG.2 (z a) (z b) desc) prod]
    exact hG
  · intro shape
    rw [cover_patch_formula z ab,lower_opposite_iff shape]
    exact rootLine_mem_opposite (.single cover) (by simp [eq,mul_assoc,Bruhat.refl]) _


private theorem mul_permMat {R : Type} [CommRing R] (G : Sq n R) (z : Perm n) :
    G * permMat z = G.submatrix id z := by
  ext i j
  simp [Matrix.mul_apply,permMat]

private theorem principal_minor_lower {R : Type} [CommRing R] {G : Sq n R} (hG : UnitUpper G.transpose)
    (z : Perm n) {k : ℕ} (h : k ≤ n) :
    (G.submatrix (fun l => z (Fin.castLE h l)) (fun l => z (Fin.castLE h l))).det = 1 := by
  have hp : lowerPivots z (G.submatrix id z) := ⟨fun i => hG.1 (z i),fun j r lt => hG.2 (z j) r lt⟩
  exact lowerPivots_minor hp h

private theorem principal_minor_upper {R : Type} [CommRing R] {G : Sq n R} (hG : UnitUpper G)
    (z : Perm n) {k : ℕ} (h : k ≤ n) :
    (G.submatrix (fun l => z (Fin.castLE h l)) (fun l => z (Fin.castLE h l))).det = 1 := by
  rw [← Matrix.det_transpose,Matrix.transpose_submatrix]
  exact principal_minor_lower (G := G.transpose) (by simpa using hG) z h

private theorem cover_translated_minor {R : Type} [CommRing R] (z : Perm n) (G : Sq n R) {a b : Fin n} (ab : a < b)
    {k : ℕ} (h : k ≤ n) (t : R)
    (principal : ∀ p : Perm n, (G.submatrix (fun l => p (Fin.castLE h l)) (fun l => p (Fin.castLE h l))).det = 1)
    (van : a.val < k → k ≤ b.val →
      pluckerMinor (G * permMat z) h (fun l => (z * Equiv.swap a b) (Fin.castLE h l)) = 0) :
    pluckerMinor (G * rootLine z a b t) h
      (fun l => (if a.val < k ∧ k ≤ b.val then z * Equiv.swap a b else z) (Fin.castLE h l)) =
        if a.val < k ∧ k ≤ b.val then t else 1 := by
  have line : rootLine z a b t = permMat z * Matrix.transvection b a t := by
    ext i j
    by_cases ja : j = a
    · subst j
      simp only [rootLine,Matrix.mul_transvection_apply_same,permMat]
      split_ifs <;> grind
    · simp [rootLine,permMat,ja,eq_comm]
  rw [line,← Matrix.mul_assoc,pluckerMinor_column_root _ _ _ ab]
  split_ifs with hit
  · rw [van hit.1 hit.2,mul_permMat]
    have pr := principal (z * Equiv.swap a b)
    change 0 + t * (G.submatrix (fun l => (z * Equiv.swap a b) (Fin.castLE h l))
      (fun l => (z * Equiv.swap a b) (Fin.castLE h l))).det = t
    rw [pr,mul_one,zero_add]
  · rw [mul_permMat,add_zero]
    exact principal z

theorem cover_patch_product {R : Type} [CommRing R] [Nontrivial R] {z : Perm n} {a b : Fin n} (ab : a < b)
    (G : Sq n R) (side : (UnitUpper G ∧ z a < z b) ∨ (UnitUpper G.transpose ∧ z b < z a)) (t : R) :
    (∏ j : Fin n, pluckerMinor (G * rootLine z a b t) j.isLt
      (fun p => (if a ≤ j ∧ j < b then z * Equiv.swap a b else z) (Fin.castLE j.isLt p))) =
        t ^ (b.val - a.val) := by
  have term (j : Fin n) : pluckerMinor (G * rootLine z a b t) j.isLt
      (fun p => (if a ≤ j ∧ j < b then z * Equiv.swap a b else z) (Fin.castLE j.isLt p)) =
        if j ∈ Finset.Ico a b then t else 1 := by
    have test := cover_translated_minor z G ab j.isLt t
    have cmp : (a.val < j.val+1 ∧ j.val+1 ≤ b.val) ↔ a ≤ j ∧ j < b := by
      change (_ ↔ a.val ≤ j.val ∧ j.val < b.val)
      omega
    simp only [Finset.mem_Ico,← cmp]
    apply test
    · intro p
      exact side.elim (fun h => principal_minor_upper h.1 p _) (fun h => principal_minor_lower h.1 p _)
    · intro lo hi
      by_contra nz
      rcases side with ⟨upper,asc⟩ | ⟨lower,desc⟩
      · have base := (upper_schubert_iff (A := permMat z) (w := z) upper).mpr
          ((permMat_mem_schubert_iff z z).mpr (.refl z))
        have bound := base _ _ _ nz (z b).val
        rw [rowCount_pivot] at bound
        have eq := prefixRank_swap_sub z ab asc j.val.succ (z b).val
        rw [if_pos ⟨lo,hi,asc,le_rfl⟩] at eq
        omega
      · have base := (lower_opposite_iff (A := permMat z) (v := z) lower).mpr
          ((permMat_mem_opposite_iff z z).mpr (.refl z))
        have bound := base _ _ _ nz (z a).val
        rw [rowCount_pivot] at bound
        have eq := prefixRank_swap_sub (z * Equiv.swap a b) ab (by simpa using desc) j.val.succ (z a).val
        simp only [mul_assoc,Equiv.swap_mul_self,mul_one,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at eq
        rw [if_pos ⟨lo,hi,desc,le_rfl⟩] at eq
        exact (not_lt_of_ge bound) (sub_pos.mp (eq ▸ (by decide : (0:ℤ) < 1)))
  simp_rw [term]
  rw [Fintype.prod_ite_mem (Finset.Ico a b) (fun _ => t),Finset.prod_const,Fin.card_Ico]


end

end OMA.S_arxiv_2608_17378.Sweep
