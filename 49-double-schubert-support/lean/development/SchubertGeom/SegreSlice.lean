import SchubertGeom.GradedDegree
import SchubertGeom.SweepCore

namespace OMA.S_arxiv_2608_17378.SegreSlice

open MvPolynomial GradedDegree

noncomputable section

abbrev Ambient (K ι κ : Type*) [CommSemiring K] := MvPolynomial (ι ⊕ κ) K
abbrev Base (K ι : Type*) [CommSemiring K] := MvPolynomial ι K
abbrev BiDegree := Lex (ℤ × ℤ)

variable {K ι κ : Type*} [Field K]

def pDeg : ι ⊕ κ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def shiftedWeight (C : ℕ) (w : ι → ℕ) (μ : κ → ℤ) : ι ⊕ κ → ℕ :=
  Sum.elim w (fun k => ((C : ℤ) + μ k).toNat)

theorem shiftedWeight_pos {C : ℕ} {w : ι → ℕ} {μ : κ → ℤ} (hw : ∀ i, 0 < w i)
    (hC : ∀ k, 0 < (C : ℤ) + μ k) : ∀ x, 0 < shiftedWeight C w μ x
  | .inl i => hw i
  | .inr k => by change 0 < ((C : ℤ) + μ k).toNat; have := hC k; omega

def biWeight (v : ι ⊕ κ → ℕ) (x : ι ⊕ κ) : BiDegree := toLex ((pDeg x : ℤ), (v x : ℤ))

abbrev biPiece (K : Type*) [Field K] (v : ι ⊕ κ → ℕ) :=
  weightedHomogeneousSubmodule K (biWeight v)

local instance biGrading (v : ι ⊕ κ → ℕ) : GradedAlgebra (biPiece K v) :=
  weightedGradedAlgebra K (biWeight v)

def IsBihomogeneous (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) : Prop :=
  I.IsHomogeneous (biPiece K v)

theorem monomial_bidegree (v : ι ⊕ κ → ℕ) (m : (ι ⊕ κ) →₀ ℕ) :
    Finsupp.weight (biWeight v) m =
      toLex ((Finsupp.weight pDeg m : ℤ), (Finsupp.weight v m : ℤ)) := by
  induction m using Finsupp.induction_linear with
  | zero => simp; rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy, Nat.cast_add]
    rfl
  | single i n =>
    simp only [Finsupp.weight_single, nsmul_eq_mul, Nat.cast_mul]
    change ((n • ((pDeg i : ℤ), (v i : ℤ))) : ℤ × ℤ) = _
    simp; rfl

theorem mem_biPiece {v : ι ⊕ κ → ℕ} {p : Ambient K ι κ} {j : BiDegree} :
    p ∈ biPiece K v j ↔ ∀ m ∈ p.support,
      (Finsupp.weight pDeg m : ℤ) = (ofLex j).1 ∧
      (Finsupp.weight v m : ℤ) = (ofLex j).2 := by
  simp only [biPiece, mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous,
    mem_support_iff, monomial_bidegree]
  constructor
  · intro h m hm
    exact ⟨congrArg (fun t : BiDegree => (ofLex t).1) (h hm),
      congrArg (fun t : BiDegree => (ofLex t).2) (h hm)⟩
  · intro h m hm
    exact Prod.ext (h m hm).1 (h m hm).2

theorem biPiece_le_scalar (v : ι ⊕ κ → ℕ) (j : BiDegree) :
    biPiece K v j ≤ weightedHomogeneousSubmodule K v (ofLex j).2.toNat := by
  intro p hp m hm
  have e := (mem_biPiece.mp hp m (mem_support_iff.mpr hm)).2
  omega

theorem biPiece_finite [Finite ι] [Finite κ] (v : ι ⊕ κ → ℕ) (hv : ∀ x, 0 < v x)
    (j : BiDegree) : FiniteDimensional K (biPiece K v j) := by
  let _ : FiniteDimensional K (weightedHomogeneousSubmodule K v (ofLex j).2.toNat) :=
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg K v (fun i => (hv i).ne') _)
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective (biPiece_le_scalar v j))

def sliceSeries (w : ι → ℕ) (μ : κ → ℤ) (C : ℕ) (I : Ideal (Ambient K ι κ)) (l : ℕ) :
    Series := PowerSeries.mk fun s => (pieceRank (biPiece K (shiftedWeight C w μ)) I
      (toLex ((l : ℤ), (s : ℤ))) : ℚ)

theorem bihomogeneous_prime_factors [Fintype ι] [Fintype κ] {v : ι ⊕ κ → ℕ}
    (hv : ∀ x, 0 < v x) (I : Ideal (Ambient K ι κ)) (hi : IsBihomogeneous v I) :
    ∃ L, PrimeFactorList (biPiece K v) I L := by
  let _ := biPiece_finite (K := K) v hv
  exact prime_factors _ _ hi

def projGe (K : Type*) [Field K] (l : ℕ) : Ideal (Ambient K ι κ) :=
  Ideal.span ((fun m => monomial m (1 : K)) '' {m | l ≤ Finsupp.weight pDeg m})

theorem mem_projGe {l : ℕ} {p : Ambient K ι κ} :
    p ∈ projGe K l ↔ ∀ m ∈ p.support, l ≤ Finsupp.weight pDeg m := by
  rw [projGe, mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    obtain ⟨a, ha, ham⟩ := h m hm
    obtain ⟨b, rfl⟩ := le_iff_exists_add.mp ham
    change l ≤ Finsupp.weight pDeg a at ha
    exact ha.trans (by simp)
  · exact fun h m hm => ⟨m, h m hm, le_rfl⟩

theorem projGe_homogeneous {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (v : ι ⊕ κ → M) (l : ℕ) :
    letI := weightedGradedAlgebra K v
    (projGe (ι := ι) (κ := κ) K l).IsHomogeneous (weightedHomogeneousSubmodule K v) := by
  let _ := weightedGradedAlgebra K v
  intro n p hp
  refine (weightedDecomposition.decompose'_apply K v p n).symm ▸ ?_
  apply mem_projGe.mpr
  intro m hm
  rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hm
  exact mem_projGe.mp hp m hm.1

def irrelevant (K : Type*) [Field K] : Ideal (Ambient K ι κ) :=
  Ideal.span (Set.range fun k : κ => X (Sum.inr k : ι ⊕ κ))

def baseKernel (I : Ideal (Ambient K ι κ)) : Ideal (Base K ι) :=
  I.comap (rename (R := K) Sum.inl).toRingHom

theorem IsBihomogeneous.component_mem {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)}
    (hi : IsBihomogeneous v I) {p : Ambient K ι κ} (hp : p ∈ I)
    (u : ι ⊕ κ → ℕ) (coord : BiDegree → ℤ)
    (hcoord : ∀ m : (ι ⊕ κ) →₀ ℕ, (Finsupp.weight u m : ℤ) = coord (Finsupp.weight (biWeight v) m))
    (n : ℕ) : weightedHomogeneousComponent u n p ∈ I := by
  classical
  apply (mem_iff_weightedHomogeneousComponent_mem K (biWeight v) hi _).mpr
  intro j
  have e : weightedHomogeneousComponent (biWeight v) j (weightedHomogeneousComponent u n p) =
      if coord j = (n : ℤ) then weightedHomogeneousComponent (biWeight v) j p else 0 := by
    ext m
    by_cases h : Finsupp.weight (biWeight v) m = j
    · have he := (hcoord m).trans (congrArg coord h)
      by_cases hn : Finsupp.weight u m = n
      · simp [coeff_weightedHomogeneousComponent, h, hn, ← he]
      · simp [coeff_weightedHomogeneousComponent, h, hn, ← he]
    · split <;> simp [coeff_weightedHomogeneousComponent, h]
  rw [e]
  split
  · exact weightedHomogeneousComponent_mem_of_mem K (biWeight v) hi hp j
  · exact I.zero_mem

theorem IsBihomogeneous.scalar_mem {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)}
    (hi : IsBihomogeneous v I) {p : Ambient K ι κ} (hp : p ∈ I) (s : ℕ) :
    weightedHomogeneousComponent v s p ∈ I :=
  hi.component_mem hp v (fun j => (ofLex j).2) (fun m => by rw [monomial_bidegree]; rfl) s

theorem IsBihomogeneous.projective_mem {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)}
    (hi : IsBihomogeneous v I) {p : Ambient K ι κ} (hp : p ∈ I) (l : ℕ) :
    weightedHomogeneousComponent pDeg l p ∈ I :=
  hi.component_mem hp pDeg (fun j => (ofLex j).1) (fun m => by rw [monomial_bidegree]; rfl) l

theorem bihomogeneous_iff {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)} :
    IsBihomogeneous v I ↔
      (∀ p ∈ I, ∀ l, weightedHomogeneousComponent pDeg l p ∈ I) ∧
      (∀ p ∈ I, ∀ s, weightedHomogeneousComponent v s p ∈ I) := by
  classical
  refine ⟨fun h => ⟨fun _ => h.projective_mem, fun _ => h.scalar_mem⟩, ?_⟩
  rintro ⟨hp, hs⟩ j p h
  refine (weightedDecomposition.decompose'_apply K (biWeight v) p j).symm ▸ ?_
  by_cases hn : 0 ≤ (ofLex j).1 ∧ 0 ≤ (ofLex j).2
  · have e : weightedHomogeneousComponent (biWeight v) j p =
        weightedHomogeneousComponent pDeg (ofLex j).1.toNat
          (weightedHomogeneousComponent v (ofLex j).2.toNat p) := by
      ext m
      simp only [coeff_weightedHomogeneousComponent, monomial_bidegree]
      have cond : toLex ((Finsupp.weight pDeg m : ℤ), (Finsupp.weight v m : ℤ)) = j ↔
          Finsupp.weight pDeg m = (ofLex j).1.toNat ∧ Finsupp.weight v m = (ofLex j).2.toNat := by
        change (_, _) = ofLex j ↔ _
        rw [Prod.ext_iff]
        dsimp
        omega
      rw [if_congr cond rfl rfl]
      split_ifs <;> tauto
    rw [e]
    exact hp _ (hs _ h _) _
  · suffices e : weightedHomogeneousComponent (biWeight v) j p = 0 by rw [e]; exact I.zero_mem
    ext m
    rw [coeff_zero, coeff_weightedHomogeneousComponent, if_neg]
    intro he
    rw [monomial_bidegree] at he
    subst j
    exact hn ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

theorem projGe_component_mem {p : Ambient K ι κ} {l : ℕ} (h : p ∈ projGe K l)
    (v : ι ⊕ κ → ℕ) (s : ℕ) : weightedHomogeneousComponent v s p ∈ projGe K l := by
  classical
  apply mem_projGe.mpr
  intro m hm
  rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hm
  exact mem_projGe.mp h _ hm.1

theorem projGe_remove {p : Ambient K ι κ} {l : ℕ} (h : p ∈ projGe K l) :
    p - weightedHomogeneousComponent pDeg l p ∈ projGe K (l+1) := by
  classical
  apply mem_projGe.mpr
  intro m hm
  rw [mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent] at hm
  split at hm
  · simp at hm
  · have := mem_projGe.mp h m (mem_support_iff.mpr (by simpa using hm))
    omega

theorem projGe_component_zero {p : Ambient K ι κ} {l : ℕ} (h : p ∈ projGe K (l+1)) :
    weightedHomogeneousComponent pDeg l p = 0 := by
  classical
  ext m
  rw [coeff_zero, coeff_weightedHomogeneousComponent]
  split
  · by_contra hn
    have := mem_projGe.mp h m (mem_support_iff.mpr hn)
    omega
  · rfl

theorem truncation_ranks [Finite ι] [Finite κ] {v : ι ⊕ κ → ℕ} (hv : ∀ x, 0 < v x)
    {I : Ideal (Ambient K ι κ)} (hi : IsBihomogeneous v I) (l s : ℕ) :
    pieceRank (weightedHomogeneousSubmodule K v) (I ⊔ projGe K l) s +
      pieceRank (biPiece K v) I (toLex ((l : ℤ), (s : ℤ))) =
    pieceRank (weightedHomogeneousSubmodule K v) (I ⊔ projGe K (l+1)) s := by
  classical
  let V := weightedHomogeneousSubmodule K v
  let j : BiDegree := toLex ((l : ℤ), (s : ℤ))
  let B := biPiece K v
  let S := pieceIdeal V (I ⊔ projGe K (l+1)) s
  let E := pieceIdeal V (I ⊔ projGe K l) s
  let _ : FiniteDimensional K (V s) := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg K v (fun i => (hv i).ne') _)
  have incl : B j ≤ V s := by simpa [j, V, B] using biPiece_le_scalar (K := K) v j
  let b := Submodule.inclusion incl
  have same (z : B j) : weightedHomogeneousComponent pDeg l z.val = z.val := by
    apply IsWeightedHomogeneous.weightedHomogeneousComponent_same
    intro m hm
    have e := (mem_biPiece.mp z.2 _ (mem_support_iff.mpr hm)).1
    change (_ : ℤ) = (l : ℤ) at e
    exact_mod_cast e
  have ker : (S.mkQ.comp b).ker = pieceIdeal B I j := by
    ext z
    change S.mkQ (b z) = 0 ↔ z.val ∈ I
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hz
      obtain ⟨u, hu, t, ht, eq⟩ := Submodule.mem_sup.mp
        (show z.val ∈ I ⊔ projGe K (l+1) from hz)
      rw [← same z, ← eq, map_add, projGe_component_zero ht, add_zero]
      exact hi.projective_mem hu l
    · exact fun hz => Ideal.mem_sup_left hz
  have sup : E = S ⊔ b.range := by
    apply le_antisymm
    · intro z hz
      obtain ⟨u,hu,t,ht,eq⟩ := Submodule.mem_sup.mp (show z.val ∈ I ⊔ projGe K l from hz)
      let t' := weightedHomogeneousComponent v s t
      let a := weightedHomogeneousComponent pDeg l t'
      have ht' : t' ∈ projGe K l := projGe_component_mem ht v s
      have ha : a ∈ B j := by
        apply mem_biPiece.mpr
        intro m hm
        change m ∈ (weightedHomogeneousComponent pDeg l t').support at hm
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hm
        change (_ : ℤ) = (l : ℤ) ∧ (_ : ℤ) = (s : ℤ)
        exact ⟨by exact_mod_cast hm.2, by exact_mod_cast
          (weightedHomogeneousComponent_isWeightedHomogeneous s t (w := v) (mem_support_iff.mp hm.1))⟩
      have eq' := congrArg (weightedHomogeneousComponent v s) eq
      rw [map_add, IsWeightedHomogeneous.weightedHomogeneousComponent_same z.2] at eq'
      let az := b ⟨a,ha⟩
      refine Submodule.mem_sup.mpr ⟨z-az, ?_, az, ⟨⟨a,ha⟩,rfl⟩, sub_add_cancel _ _⟩
      change z.val - a ∈ I ⊔ projGe K (l+1)
      rw [← eq', add_sub_assoc]
      exact Submodule.add_mem_sup (hi.scalar_mem hu s) (projGe_remove ht')
    · apply sup_le
      · apply Submodule.comap_mono
        intro p hp
        exact (sup_le_sup_left (fun f (hf : f ∈ projGe K (l+1)) =>
          mem_projGe.mpr fun m hm => (Nat.le_succ l).trans (mem_projGe.mp hf m hm)) I) hp
      · rintro _ ⟨y,rfl⟩
        apply Ideal.mem_sup_right
        exact mem_projGe.mpr fun m hm => by
          have e := (mem_biPiece.mp y.2 m hm).1
          change (_ : ℤ) = (l : ℤ) at e
          omega
  have h := (b.range.map S.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotientSup S b.range).finrank_eq, ← sup,
    ← LinearMap.range_comp, ← (S.mkQ.comp b).quotKerEquivRange.finrank_eq, ker] at h
  exact h

theorem slice_rational [Fintype ι] [Fintype κ] {w : ι → ℕ} {μ : κ → ℤ} {C : ℕ}
    (hw : ∀ i, 0 < w i) (hC : ∀ k, 0 < (C : ℤ) + μ k) {I : Ideal (Ambient K ι κ)}
    (hi : IsBihomogeneous (shiftedWeight C w μ) I) (l : ℕ) :
    HasWeightedPresentation (sliceSeries w μ C I l) := by
  let v := shiftedWeight C w μ
  have hv := shiftedWeight_pos hw hC
  let V := weightedHomogeneousSubmodule K v
  let _ : GradedAlgebra V := weightedGradedAlgebra K v
  let _ (s : ℕ) : FiniteDimensional K (V s) := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg K v (fun i => (hv i).ne') s)
  have homog : I.IsHomogeneous V := fun s p hp =>
    (weightedDecomposition.decompose'_apply K v p s).symm ▸ hi.scalar_mem hp s
  have present (m : ℕ) := quotient_rational V (I ⊔ projGe K m)
    (homog.sup (projGe_homogeneous v m))
  suffices e : sliceSeries w μ C I l =
      quotientSeries V (I ⊔ projGe K (l+1)) - quotientSeries V (I ⊔ projGe K l) by
    rw [e]
    exact (present _).sub (present _)
  ext s
  rw [map_sub]
  simp only [quotientSeries, sliceSeries, PowerSeries.coeff_mk]
  have e := truncation_ranks hv hi l s
  apply eq_sub_of_add_eq'
  exact_mod_cast e

theorem slice_represents [Fintype ι] [Fintype κ] {w : ι → ℕ} {μ : κ → ℤ} {C : ℕ}
    (hw : ∀ i, 0 < w i) (hC : ∀ k, 0 < (C : ℤ) + μ k) {I : Ideal (Ambient K ι κ)}
    (hi : IsBihomogeneous (shiftedWeight C w μ) I) (l : ℕ) :
    ∃ F, Represents (sliceSeries w μ C I l) F := by
  obtain ⟨_,F,_,hr,_⟩ := (slice_rational hw hC hi l).bounded
  exact ⟨F,hr⟩

theorem mem_irrelevant [Fintype ι] [Fintype κ] {p : Ambient K ι κ} :
    p ∈ irrelevant K ↔ p ∈ projGe K 1 := by
  classical
  have setEq : Set.range (fun k : κ => X (R := K) (Sum.inr k : ι ⊕ κ)) =
      X '' (Set.range (Sum.inr : κ → ι ⊕ κ)) := Set.range_comp X Sum.inr
  rw [irrelevant, setEq, mem_ideal_span_X_image, mem_projGe]
  apply forall₂_congr
  intro m _
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.weight_eq_sum, Fintype.sum_sum_type,
    pDeg, Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero,
    zero_add]
  constructor
  · rintro ⟨k,hk⟩
    exact (Nat.one_le_iff_ne_zero.mpr hk).trans (Finset.single_le_sum (f := fun i : κ => m (Sum.inr i)) (fun i _ => Nat.zero_le _) (Finset.mem_univ k))
  · intro h
    by_contra! hz
    have e : ∀ k : κ, m (Sum.inr k) = 0 := hz
    simp [e] at h

theorem irrelevant_rank_zero [Fintype ι] [Fintype κ] {I : Ideal (Ambient K ι κ)}
    (hi : irrelevant K ≤ I) (v : ι ⊕ κ → ℕ) {j : BiDegree} (hj : 0 < (ofLex j).1) :
    pieceRank (biPiece K v) I j = 0 := by
  have top : pieceIdeal (biPiece K v) I j = ⊤ := by
    apply top_unique
    intro y _
    apply hi
    apply mem_irrelevant.mpr
    apply mem_projGe.mpr
    intro m hm
    have := (mem_biPiece.mp y.2 m hm).1
    omega
  unfold pieceRank
  rw [top]
  exact Module.finrank_zero_of_subsingleton

theorem irrelevant_slice_zero [Fintype ι] [Fintype κ] {I : Ideal (Ambient K ι κ)}
    (hi : irrelevant K ≤ I) (w : ι → ℕ) (μ : κ → ℤ) (C : ℕ) {l : ℕ} (hl : 0 < l) :
    sliceSeries w μ C I l = 0 := by
  ext s
  simp only [sliceSeries, PowerSeries.coeff_mk, map_zero]
  rw [irrelevant_rank_zero (j := toLex ((l : ℤ), (s : ℤ))) hi _ (show (0 : ℤ) < (l : ℤ) by exact_mod_cast hl), Nat.cast_zero]

theorem variable_pow_mem_projGe (k : κ) (l : ℕ) :
    X (R := K) (Sum.inr k : ι ⊕ κ) ^ l ∈ projGe K l := by
  apply mem_projGe.mpr
  intro m hm
  have h := (isWeightedHomogeneous_X K (pDeg (ι := ι) (κ := κ)) (Sum.inr k)).pow l
  simpa [pDeg] using (h (mem_support_iff.mp hm)).ge

section Dimension

variable {k α β : Type} [Field k] [Fintype α] [Fintype β]
    {w : α → ℕ} {μ : β → ℤ} {C : ℕ}

theorem slice_pole_bound (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {I : Ideal (Ambient k α β)} (hi : IsBihomogeneous (shiftedWeight C w μ) I) (d : ℕ)
    (bound : ∀ P : Ideal (Ambient k α β), P.IsPrime → I ≤ P → irrelevant k ≤ P →
      primeDimension k P ≤ d) (l : ℕ) : BoundedPole d (sliceSeries w μ C I l) := by
  let v := shiftedWeight C w μ
  let V := weightedHomogeneousSubmodule k v
  let _ : GradedAlgebra V := weightedGradedAlgebra k v
  let _ (s : ℕ) : FiniteDimensional k (V s) := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg k v (fun i => (shiftedWeight_pos hw hC i).ne') s)
  have homog : I.IsHomogeneous V := fun s p hp =>
    (weightedDecomposition.decompose'_apply k v p s).symm ▸ hi.scalar_mem hp s
  have pole (m : ℕ) := quotient_pole_bound V d (I ⊔ projGe k m)
    (homog.sup (projGe_homogeneous v m)) (by
      intro P hp hle
      apply bound P hp (le_sup_left.trans hle)
      apply Ideal.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact hp.mem_of_pow_mem m (hle (Ideal.mem_sup_right (variable_pow_mem_projGe t m))))
  obtain ⟨F,a,rf,hf⟩ := pole (l+1)
  obtain ⟨G,b,rg,hg⟩ := pole l
  refine ⟨F-G,a-b,?_,hf.sub hg⟩
  have e : sliceSeries w μ C I l = quotientSeries V (I ⊔ projGe k (l+1)) -
      quotientSeries V (I ⊔ projGe k l) := by
    ext s
    rw [map_sub]
    simp only [sliceSeries, quotientSeries, PowerSeries.coeff_mk]
    apply eq_sub_of_add_eq'
    exact_mod_cast truncation_ranks (shiftedWeight_pos hw hC) hi l s
  rw [e]
  exact rf.sub rg

theorem prime_slice_pole (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) (l : ℕ) :
    BoundedPole (primeDimension k P - 1) (sliceSeries w μ C P l) := by
  apply slice_pole_bound hw hC hb
  intro Q hQ le hQ'
  have := prime_dimension_lt (K := k) hp hQ (lt_of_le_of_ne le (fun e => hn (e ▸ hQ')))
  omega

end Dimension

abbrev localRingOn {A : Type*} [CommRing A] (I Q : Ideal A) [Q.IsPrime] :=
  Localization.AtPrime Q ⧸ I.map (algebraMap A (Localization.AtPrime Q))

def localMult {A : Type*} [CommRing A] (J Q : Ideal A) : ℕ := by
  classical
  exact if h : Q.IsPrime then (localizedLength (@Ideal.primeCompl _ _ Q h) J).toNat else 0

theorem localMult_prime {A : Type*} [CommRing A] (J Q : Ideal A) [h : Q.IsPrime] :
    localMult J Q = (localizedLength Q.primeCompl J).toNat := by simp [localMult,h]

theorem factor_count {v : ι ⊕ κ → ℕ} {I Q : Ideal (Ambient K ι κ)} [Q.IsPrime]
    [DecidableEq (Ideal (Ambient K ι κ))] {L : List (BiDegree × Ideal (Ambient K ι κ))}
    (factors : PrimeFactorList (biPiece K v) I L) (minimal : I.IsMinimalPrime Q) :
    localMult I Q = (L.filter (fun p => p.2 = Q)).length := by
  rw [localMult_prime, factors.multiplicity minimal, ENat.toNat_natCast]

theorem local_length_section {A : Type*} [CommRing A] (I Q : Ideal A) [Q.IsPrime] (f : A) :
    localizedLength Q.primeCompl (I ⊔ Ideal.span {f}) =
      Module.length (localRingOn I Q) (localRingOn I Q ⧸
        Ideal.span {algebraMap A (localRingOn I Q) f}) := by
  let S := Localization.AtPrime Q
  let U := I.map (algebraMap A S)
  let V := (Ideal.span {f}).map (algebraMap A S)
  rw [localizedLength_eq, Ideal.map_sup]
  change Module.length S (S ⧸ U ⊔ V) = _
  rw [← (DoubleQuot.quotQuotEquivQuotSupₐ S U V).toLinearEquiv.length_eq]
  rw [Module.length_eq_of_surjective (R := S ⧸ U) (Ideal.Quotient.mk_surjective)]
  refine (Submodule.quotEquivOfEq _ _ ?_).length_eq
  change V.map (Ideal.Quotient.mk U) = Ideal.span _
  dsimp [V]
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  rfl

theorem localMult_eq_of_dvr_order {A : Type*} [CommRing A] (I Q : Ideal A) [Q.IsPrime]
    [IsDomain (localRingOn I Q)] [IsDiscreteValuationRing (localRingOn I Q)] (f : A)
    (π : localRingOn I Q) (u : (localRingOn I Q)ˣ) (r : ℕ)
    (gen : Ideal.span {π} = IsLocalRing.maximalIdeal (localRingOn I Q))
    (eq : algebraMap A (localRingOn I Q) f = u * π ^ r) :
    localMult (I ⊔ Ideal.span {f}) Q = r := by
  rw [localMult_prime, local_length_section, eq, Ideal.span_singleton_mul_left_unit u.isUnit,
    ← Ideal.span_singleton_pow, gen, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rfl

theorem localMult_eq_of_parameter_product {A τ : Type*} [CommRing A] (I Q : Ideal A) [Q.IsPrime]
    [IsDomain (localRingOn I Q)] [IsDiscreteValuationRing (localRingOn I Q)]
    (f : A) (s : Finset τ) (m : τ → localRingOn I Q) (u : (localRingOn I Q)ˣ)
    (gen : ∀ i ∈ s, Ideal.span {m i} = IsLocalRing.maximalIdeal (localRingOn I Q))
    (eq : algebraMap A (localRingOn I Q) f = u * ∏ i ∈ s, m i) :
    localMult (I ⊔ Ideal.span {f}) Q = s.card := by
  classical
  have H : Ideal.span {∏ i ∈ s, m i} = IsLocalRing.maximalIdeal (localRingOn I Q)^s.card := by
    clear eq
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,← Ideal.span_singleton_mul_span_singleton,gen i (by simp),
        ih (fun j hj => gen j (Finset.mem_insert_of_mem hj)),Finset.card_insert_of_notMem hi,pow_succ']
  rw [localMult_prime,local_length_section,eq,Ideal.span_singleton_mul_left_unit u.isUnit,H,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast]

def sliceAt (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) (l : ℤ) : Series :=
  PowerSeries.mk fun s => (pieceRank (biPiece K v) I (toLex (l, (s : ℤ))) : ℚ)

theorem rank_zero_of_negative (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) (j : BiDegree)
    (h : (ofLex j).1 < 0 ∨ (ofLex j).2 < 0) : pieceRank (biPiece K v) I j = 0 := by
  have sub : Subsingleton (biPiece K v j) := by
    apply subsingleton_of_forall_eq (0 : biPiece K v j)
    intro x
    apply Subtype.ext
    ext m
    rw [Submodule.coe_zero, coeff_zero]
    by_contra hm
    obtain ⟨hp,hs⟩ := mem_biPiece.mp x.2 m (mem_support_iff.mpr hm)
    omega
  exact Module.finrank_zero_of_subsingleton

theorem slice_colon [Finite ι] [Finite κ] {v : ι ⊕ κ → ℕ} (hv : ∀ i, 0 < v i)
    {I : Ideal (Ambient K ι κ)} (hi : IsBihomogeneous v I)
    {p a : ℕ} {x : Ambient K ι κ} (hx : x ∈ biPiece K v (toLex ((p : ℤ), (a : ℤ))))
    (l : ℤ) :
    sliceAt v I l = sliceAt v (I ⊔ Ideal.span {x}) l +
      PowerSeries.X ^ a * sliceAt v (I.colon {x}) (l-p) := by
  let _ := biPiece_finite (K := K) v hv
  ext s
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  let i : BiDegree := toLex (l-p, (s : ℤ)-a)
  have e := piece_divisor (biPiece K v) hi i hx
  have eq : i + toLex ((p : ℤ), (a : ℤ)) = toLex (l, (s : ℤ)) := by
    apply Prod.ext
    · exact sub_add_cancel l (p : ℤ)
    · exact sub_add_cancel (s : ℤ) (a : ℤ)
  rw [eq] at e
  simp only [sliceAt, PowerSeries.coeff_mk]
  split <;> rename_i hn
  · have eq' : toLex (l-p, ((s-a : ℕ) : ℤ)) = i := by
      simp only [Int.ofNat_sub hn, i]
    rw [eq']
    exact_mod_cast e.symm
  · rw [rank_zero_of_negative v _ i (Or.inr (show (s : ℤ)-a < 0 by omega)), add_zero] at e
    simpa using congrArg (Nat.cast : ℕ → ℚ) e.symm

def HasSliceLead (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) (l : ℤ) (d : ℕ) (a : ℚ) :=
  ∃ F, Represents (sliceAt v I l) F ∧ Leading d F a

def Stable (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) (d : ℕ) (a : ℚ) :=
  ∀ᶠ l : ℕ in Filter.atTop, HasSliceLead v I l d a

theorem stable_unique {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)} {d : ℕ} {a b : ℚ}
    (h : Stable v I d a) (h' : Stable v I d b) : a = b := by
  obtain ⟨l,hl,h'l⟩ := (h.and h').exists
  obtain ⟨F,rf,hf⟩ := hl
  obtain ⟨G,rg,hg⟩ := h'l
  obtain rfl := expansion.injective (rf.trans rg.symm)
  exact hf.unique hg

theorem stable_cut [Finite ι] [Finite κ] {v : ι ⊕ κ → ℕ} (hv : ∀ i, 0 < v i)
    {I : Ideal (Ambient K ι κ)} (hi : IsBihomogeneous v I)
    {p s : ℕ} {x : Ambient K ι κ} (hx : x ∈ biPiece K v (toLex ((p : ℤ), (s : ℤ))))
    {d : ℕ} {a b : ℚ}
    (ha : Stable v (I ⊔ Ideal.span {x}) d a) (hb : Stable v (I.colon {x}) d b) :
    Stable v I d (a+b) := by
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp hb
  filter_upwards [ha, Filter.eventually_ge_atTop (L+p)] with l hl hle
  obtain ⟨F,rf,hf⟩ := hl
  obtain ⟨G,rg,hg⟩ := hL (l-p) (by omega)
  rw [Int.ofNat_sub (show p ≤ l by omega)] at rg
  refine ⟨F + q^s*G, ?_, hf.add (by simpa using hg.shift (s : ℤ))⟩
  rw [slice_colon hv hi hx]
  change expansion (F + q^s*G) = _
  rw [map_add, rf, show expansion (q ^ s * G) = _ from rg.shift s, map_add]

theorem stable_of_additive [Fintype ι] [Fintype κ] {v : ι ⊕ κ → ℕ}
    (hv : ∀ i, 0 < v i) (J : Ideal (Ambient K ι κ)) (d : ℕ)
    (m : Ideal (Ambient K ι κ) → ℚ) (top : m ⊤ = 0)
    (cut : ∀ I, J ≤ I → IsBihomogeneous v I → ∀ j x, x ∈ biPiece K v j →
      m (I ⊔ Ideal.span {x}) + m (I.colon {x}) = m I)
    (h : ∀ P : Ideal (Ambient K ι κ), J ≤ P → IsBihomogeneous v P → P.IsPrime →
      Stable v P d (m P)) (hj : IsBihomogeneous v J) : Stable v J d (m J) := by
  apply homogeneous_prime_induction (biPiece K v) (fun I => J ≤ I → Stable v I d (m I)) _ _ _ J hj le_rfl
  · intro _
    rw [top]
    apply Filter.Eventually.of_forall
    intro l
    refine ⟨0, ?_, Leading.zero _⟩
    have e : sliceAt v (⊤ : Ideal (Ambient K ι κ)) l = 0 := by
      ext s
      simp only [sliceAt, PowerSeries.coeff_mk, map_zero, Nat.cast_eq_zero]
      have top : pieceIdeal (biPiece K v) ⊤ (toLex ((l : ℤ), (s : ℤ))) = ⊤ := by
        exact top_unique fun _ _ => trivial
      unfold pieceRank
      rw [top]
      exact Module.finrank_zero_of_subsingleton
    simp [Represents,e]
  · intro P hb hp le
    exact h P le hb hp
  · intro I j x hi hx hJ hC le
    by_cases hz : x = 0
    · simpa [hz] using hJ (le.trans le_sup_left)
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (support_nonempty.mpr hz).ne_empty
    obtain ⟨pj,sj⟩ := mem_biPiece.mp hx m hm
    have eq : j = toLex (((ofLex j).1.toNat : ℤ), ((ofLex j).2.toNat : ℤ)) := by
      apply Prod.ext
      · change (ofLex j).1 = ((ofLex j).1.toNat : ℤ); omega
      · change (ofLex j).2 = ((ofLex j).2.toNat : ℤ); omega
    rw [eq] at hx
    have hc := hC (le.trans (fun z hz => Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hz)))
    rw [← cut I le hi _ x hx]
    exact stable_cut hv hi hx (hJ (le.trans le_sup_left)) hc

section Stabilization

variable {k α β : Type} [Field k] [Fintype α] [Fintype β]
    {w : α → ℕ} {μ : β → ℤ} {C : ℕ}

theorem prime_dimension_pos {P : Ideal (Ambient k α β)} (hp : P.IsPrime)
    (hb : IsBihomogeneous (shiftedWeight C w μ) P) (hw : ∀ i, 0 < w i)
    (hC : ∀ t, 0 < (C : ℤ) + μ t) (hn : ¬ irrelevant k ≤ P) : 0 < primeDimension k P := by
  let Q : Ideal (Ambient k α β) := RingHom.ker (constantCoeff (σ := α ⊕ β) (R := k))
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have sub : P ≤ Q := by
    intro f hf
    change constantCoeff f = 0
    rw [constantCoeff_eq]
    by_contra h
    have H := hb.scalar_mem hf 0
    rw [weightedHomogeneousComponent_zero f (fun i => (shiftedWeight_pos hw hC i).ne')] at H
    exact hp.ne_top (P.eq_top_of_isUnit_mem H ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C))
  have ir : irrelevant k ≤ Q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change constantCoeff (X (R := k) (Sum.inr i : α ⊕ β)) = 0
    simp
  have lt := prime_dimension_lt (K := k) hp hQ (lt_of_le_of_ne sub (fun e => hn (e ▸ ir)))
  omega

theorem lower_prime_vanishes (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) {d : ℕ} (dim : primeDimension k P < d+1) (l : ℕ) :
    HasSliceLead (shiftedWeight C w μ) P l d 0 := by
  have pos := prime_dimension_pos hp hb hw hC hn
  have pole := (prime_slice_pole hw hC hp hb hn l).raise (show primeDimension k P - 1 ≤ d-1 by omega)
  obtain ⟨F,a,rf,h⟩ := pole
  exact ⟨F,rf,(show d-1+1 = d by omega) ▸ h.weaken⟩

theorem irrelevant_stable (w : α → ℕ) (μ : β → ℤ) (C : ℕ) {I : Ideal (Ambient k α β)}
    (hi : irrelevant k ≤ I) (d : ℕ) : Stable (shiftedWeight C w μ) I d 0 := by
  filter_upwards [Filter.eventually_ge_atTop 1] with l hl
  refine ⟨0, ?_, Leading.zero _⟩
  change Represents (sliceSeries w μ C I l) 0
  rw [irrelevant_slice_zero hi _ _ _ hl]
  simp [Represents]

theorem colon_eq_self {A : Type*} [CommRing A] {I : Ideal A} (hp : I.IsPrime)
    {x : A} (hx : x ∉ I) : I.colon {x} = I := by
  ext y
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact ⟨fun h => (hp.mem_or_mem h).resolve_right hx, I.mul_mem_right x⟩

theorem exists_stable_prime (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) : ∃ a : ℚ, Stable (shiftedWeight C w μ) P (primeDimension k P - 1) a := by
  classical
  let v := shiftedWeight C w μ
  let d := primeDimension k P - 1
  obtain ⟨t,ht⟩ : ∃ t : β, X (Sum.inr t : α ⊕ β) ∉ P := by
    by_contra! h
    exact hn (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
  let x : Ambient k α β := X (Sum.inr t)
  let a := v (Sum.inr t)
  have hx : x ∈ biPiece k v (toLex (((1 : ℕ) : ℤ), (a : ℤ))) :=
    isWeightedHomogeneous_X k (biWeight v) _
  let J := P ⊔ Ideal.span {x}
  have jh : IsBihomogeneous v J := hb.sup (Ideal.homogeneous_span _ _ (by
    simpa using (show SetLike.IsHomogeneousElem (biPiece k v) x from ⟨_,hx⟩)))
  have van : Stable v J d 0 := by
    apply stable_of_additive (shiftedWeight_pos hw hC) J d (fun _ => 0) rfl (by simp) _ jh
    intro Q le qh qp
    by_cases ir : irrelevant k ≤ Q
    · exact irrelevant_stable w μ C ir d
    · have lt := prime_dimension_lt (K := k) hp qp
          ((Submodule.lt_sup_iff_notMem.mpr ht).trans_le le)
      exact Filter.Eventually.of_forall (lower_prime_vanishes hw hC qp qh ir (by dsimp [d]; omega))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp van
  obtain ⟨F,b,rf,lf⟩ := prime_slice_pole hw hC hp hb hn L
  refine ⟨b,Filter.eventually_atTop.mpr ⟨L,?_⟩⟩
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact ⟨F,rf,lf⟩
  | succ l hl ih =>
    obtain ⟨G,rg,lg⟩ := ih
    obtain ⟨T,rt,lt⟩ := hL (l+1) (by omega)
    refine ⟨T+q^a*G,?_,by simpa using lt.add (show Leading d (q^a*G) b by simpa using lg.shift (a : ℤ))⟩
    change expansion _ = seriesMap (sliceAt v P ((l+1 : ℕ) : ℤ))
    rw [slice_colon (shiftedWeight_pos hw hC) hb hx, colon_eq_self hp ht]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [map_add, map_add, show expansion T = _ from rt, show expansion (q ^ a * G) = _ from rg.shift a]
    simp [J, v]

def projLeading (w : α → ℕ) (μ : β → ℤ) (C : ℕ) (P : Ideal (Ambient k α β)) : ℚ := by
  classical
  exact if h : ∃ a, Stable (shiftedWeight C w μ) P (primeDimension k P - 1) a then h.choose else 0

theorem stable_projLeading (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) : Stable (shiftedWeight C w μ) P (primeDimension k P - 1)
      (projLeading w μ C P) := by
  classical
  have h := exists_stable_prime hw hC hp hb hn
  simpa [projLeading,h] using h.choose_spec

end Stabilization

theorem local_length_finite [Fintype ι] [Fintype κ] {v : ι ⊕ κ → ℕ} (hv : ∀ i, 0 < v i)
    {I J Q : Ideal (Ambient K ι κ)} (le : J ≤ I) (hi : IsBihomogeneous v I)
    [Q.IsPrime] (min : J.IsMinimalPrime Q) : localizedLength Q.primeCompl I ≠ ⊤ := by
  classical
  by_cases sub : I ≤ Q
  · have hm : I.IsMinimalPrime Q :=
      ⟨⟨inferInstance,sub⟩, fun R ⟨rp,ir⟩ rQ => min.2 ⟨rp,le.trans ir⟩ rQ⟩
    obtain ⟨L,hL⟩ := bihomogeneous_prime_factors hv I hi
    rw [hL.multiplicity hm]
    simp
  · rw [localizedLength_outside sub]
    simp

section Divisors

variable {k α β : Type} [Field k] [Fintype α] [Fintype β]
    {w : α → ℕ} {μ : β → ℤ} {C : ℕ}

def IsTopSet (J : Ideal (Ambient k α β)) (d : ℕ) (T : Finset (Ideal (Ambient k α β))) : Prop :=
  (∀ Q ∈ T, J.IsMinimalPrime Q ∧ ¬ irrelevant k ≤ Q ∧ primeDimension k Q = d+1) ∧
  ∀ Q : Ideal (Ambient k α β), J ≤ Q → Q.IsPrime → ¬ irrelevant k ≤ Q →
    d+1 ≤ primeDimension k Q → Q ∈ T

theorem stable_component_sum (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {J : Ideal (Ambient k α β)} (hj : IsBihomogeneous (shiftedWeight C w μ) J)
    {d : ℕ} {T : Finset (Ideal (Ambient k α β))} (ht : IsTopSet J d T) :
    Stable (shiftedWeight C w μ) J d (∑ Q ∈ T, (localMult J Q : ℚ) * projLeading w μ C Q) := by
  classical
  let v := shiftedWeight C w μ
  let m (I : Ideal (Ambient k α β)) := ∑ Q ∈ T, (localMult I Q : ℚ) * projLeading w μ C Q
  have hv := shiftedWeight_pos hw hC
  apply stable_of_additive hv J d m _ _ _ hj
  · apply Finset.sum_eq_zero
    intro Q hQ
    have qp := (ht.1 Q hQ).1.1.1
    rw [localMult_prime, localizedLength_outside (show ¬ ⊤ ≤ Q by simpa using qp.ne_top)]
    simp
  · intro I le hi j x hx
    dsimp [m]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Q hQ
    have qp := (ht.1 Q hQ).1.1.1
    have H := local_length_finite hv (Q := Q) (le.trans (show I ≤ I ⊔ Ideal.span {x} from le_sup_left))
      (show IsBihomogeneous v (I ⊔ Ideal.span {x}) from hi.sup (Ideal.homogeneous_span _ _
        (by simpa using (show SetLike.IsHomogeneousElem (biPiece k v) x from ⟨j,hx⟩)))) (ht.1 Q hQ).1
    have U := local_length_finite hv (Q := Q)
      (le.trans (show I ≤ I.colon {x} from fun y hy => Submodule.mem_colon_singleton.mpr (I.mul_mem_right x hy)))
      (homogeneous_colon _ hi hx) (ht.1 Q hQ).1
    rw [← add_mul, localMult_prime, localMult_prime, localMult_prime, localizedLength_cut _ I x,
      ENat.toNat_add U H, Nat.cast_add, add_comm]
  · intro P le hb hp
    have outside (Q : Ideal (Ambient k α β)) (hQ : Q ∈ T) (ne : Q ≠ P) : localMult P Q = 0 := by
      have min := (ht.1 Q hQ).1
      have qp := min.1.1
      rw [localMult_prime, localizedLength_outside (show ¬ P ≤ Q from
        fun sub => ne ((min.2 ⟨hp,le⟩ sub).antisymm sub))]
      rfl
    by_cases mem : P ∈ T
    · have h := ht.1 P mem
      have e : m P = projLeading w μ C P := by
        dsimp [m]
        rw [Finset.sum_eq_single_of_mem P mem (fun Q hQ ne => by simp [outside Q hQ ne]),
          localMult_prime, localizedLength_self]
        simp
      rw [e]
      simpa [h.2.2] using stable_projLeading hw hC hp hb h.2.1
    · have e : m P = 0 := Finset.sum_eq_zero fun Q hQ => by
            simp [outside Q hQ (fun e => mem (e ▸ hQ))]
      rw [e]
      by_cases ir : irrelevant k ≤ P
      · exact irrelevant_stable w μ C ir d
      · have dim := lt_of_not_ge (fun h => mem (ht.2 P le hp ir h))
        exact Filter.Eventually.of_forall (lower_prime_vanishes hw hC hp hb ir dim)

theorem divisor_difference_formula (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) {d : ℕ} (dim : primeDimension k P = d + 2)
    (f g : Ambient k α β) (nf : f ∉ P) (ng : g ∉ P) (μf μg : ℤ) {a b : ℕ}
    (ea : (a : ℤ) = C + μf) (eb : (b : ℤ) = C + μg)
    (hf : f ∈ biPiece k (shiftedWeight C w μ) (toLex (1, (a : ℤ))))
    (hg : g ∈ biPiece k (shiftedWeight C w μ) (toLex (1, (b : ℤ))))
    {Tf Tg : Finset (Ideal (Ambient k α β))}
    (tf : IsTopSet (P ⊔ Ideal.span {f}) d Tf) (tg : IsTopSet (P ⊔ Ideal.span {g}) d Tg) :
    ((μf - μg : ℤ) : ℚ) * projLeading w μ C P =
      (∑ Q ∈ Tf, (localMult (P ⊔ Ideal.span {f}) Q : ℚ) * projLeading w μ C Q) -
      (∑ Q ∈ Tg, (localMult (P ⊔ Ideal.span {g}) Q : ℚ) * projLeading w μ C Q) := by
  let v := shiftedWeight C w μ
  have cut {x : Ambient k α β} {j} (hx : x ∈ biPiece k v j) : IsBihomogeneous v (P ⊔ Ideal.span {x}) :=
    hb.sup (Ideal.homogeneous_span _ _ (by simpa using (show SetLike.IsHomogeneousElem (biPiece k v) x from ⟨j,hx⟩)))
  obtain ⟨l₁,h₁⟩ := Filter.eventually_atTop.mp (stable_component_sum hw hC (cut hf) tf)
  obtain ⟨l₂,h₂⟩ := Filter.eventually_atTop.mp (stable_component_sum hw hC (cut hg) tg)
  obtain ⟨l₃,h₃⟩ := Filter.eventually_atTop.mp (stable_projLeading hw hC hp hb hn)
  let l := max l₁ (max l₂ l₃)
  obtain ⟨A,rA,hA⟩ := h₁ (l+1) (by dsimp [l]; omega)
  obtain ⟨B,rB,hB⟩ := h₂ (l+1) (by dsimp [l]; omega)
  obtain ⟨F,rF,hF⟩ := h₃ l (by dsimp [l]; omega)
  obtain ⟨T,rT⟩ := slice_represents hw hC hb (l+1)
  have sec {x : Ambient k α β} {c : ℕ} {G : QF}
      (hx : x ∈ biPiece k v (toLex (1,(c : ℤ)))) (nx : x ∉ P)
      (rG : Represents (sliceAt v (P ⊔ Ideal.span {x}) ((l+1 : ℕ) : ℤ)) G) :
      G = T - q ^ (c : ℤ) * F := by
    rw [zpow_natCast]
    apply represents_section rF rT rG
    apply eq_sub_of_add_eq
    have e := slice_colon (p := 1) (a := c) (shiftedWeight_pos hw hC) hb hx ((l+1 : ℕ) : ℤ)
    rw [colon_eq_self hp nx] at e
    change _ = sliceAt v P ((l+1 : ℕ) : ℤ)
    simpa [v] using e.symm
  rw [dim] at hF
  have val := (hA.sub hB).unique (divisor_difference (a : ℤ) (b : ℤ) hF (sec hf nf rA) (sec hg ng rB))
  rw [val]
  congr 1
  exact_mod_cast (show μf - μg = (a : ℤ) - b by omega)

end Divisors

def restrictBase : Ambient K ι κ →ₐ[K] Base K ι := aeval (Sum.elim X (fun _ => 0))

theorem surjective_base_of_irrelevant {Q : Ideal (Ambient K ι κ)} (hir : irrelevant K ≤ Q) :
    Function.Surjective ((Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl : Base K ι →ₐ[K] _)) := by
  let g := (Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl : Base K ι →ₐ[K] _)
  have he : g.comp restrictBase = Ideal.Quotient.mkₐ K Q := by
    apply algHom_ext
    intro i
    cases i with
    | inl t => simp [restrictBase,g]
    | inr t =>
      simp only [AlgHom.comp_apply,restrictBase,aeval_X,Sum.elim_inr,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hir (Ideal.subset_span ⟨t,rfl⟩))).symm
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨restrictBase x, DFunLike.congr_fun he x⟩

theorem dimension_le_base_of_irrelevant {k α β : Type} [Field k] [Fintype α] [Fintype β]
    {I Q : Ideal (Ambient k α β)} (le : I ≤ Q) (hir : irrelevant k ≤ Q) :
    primeDimension k Q ≤ primeDimension k (baseKernel I) := by
  let g := (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl : Base k α →ₐ[k] _)
  have sub : ∀ a ∈ baseKernel I, g a = 0 := fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (le h)
  let f := Ideal.Quotient.liftₐ (baseKernel I) g sub
  have sur : Function.Surjective f := fun y => by
    obtain ⟨x,rfl⟩ := surjective_base_of_irrelevant hir y
    exact ⟨Ideal.Quotient.mk _ x,rfl⟩
  exact Cardinal.toNat_le_toNat (trdeg_le_of_surjective f sur) trdeg_lt_aleph0_of_finiteType

theorem projLeading_eq_zero_of_base_lt {k α β : Type} [Field k] [Fintype α] [Fintype β]
    {w : α → ℕ} {μ : β → ℤ} {C : ℕ} (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) (hd : primeDimension k (baseKernel P) < primeDimension k P - 1) :
    projLeading w μ C P = 0 := by
  apply stable_unique (stable_projLeading hw hC hp hb hn)
  apply Filter.Eventually.of_forall
  intro l
  let d := primeDimension k P - 1
  have h := slice_pole_bound hw hC hb (primeDimension k (baseKernel P))
    (fun _ _ le ir => dimension_le_base_of_irrelevant le ir) l
  obtain ⟨F,a,rf,hf⟩ := h.raise (show primeDimension k (baseKernel P) ≤ d - 1 by dsimp [d]; omega)
  refine ⟨F,rf,?_⟩
  change Leading d F 0
  exact (show d-1+1 = d by dsimp [d]; omega) ▸ hf.weaken

abbrev ConeField (L : Type) [Field L] := FractionRing (Polynomial L)

def coneX (L : Type) [Field L] : ConeField L := algebraMap (Polynomial L) _ Polynomial.X

def coneMap {k α β L : Type} [Field k] [Field L] [Algebra k L] (φ : Base k α →ₐ[k] L)
    (z : β → L) : Ambient k α β →ₐ[k] ConeField L :=
  aeval (Sum.elim (fun i => algebraMap L _ (φ (X i)))
    (fun j => coneX L * algebraMap L _ (z j)))

def coneKernel {k α β L : Type} [Field k] [Field L] [Algebra k L] (φ : Base k α →ₐ[k] L)
    (z : β → L) : Ideal (Ambient k α β) := RingHom.ker (coneMap φ z).toRingHom

theorem cone_dimension {k α β L : Type} [Field k] [Field L] [Algebra k L]
    (φ : Base k α →ₐ[k] L) (z : β → L) (t : β) (ht : z t ≠ 0)
    (gen : IntermediateField.adjoin k ((φ.range : Set L) ∪ Set.range (fun j => z j / z t)) = ⊤)
    (d : ℕ) (hd : Algebra.trdeg k L = d) :
    primeDimension k (RingHom.ker (coneMap φ z).toRingHom) = d+1 := by
  let ψ := coneMap φ z
  let E := IntermediateField.adjoin k (ψ.range : Set (ConeField L))
  let c : L →ₐ[k] (ConeField L) := IsScalarTower.toAlgHom k L (ConeField L)
  have hm (p : Ambient k α β) : ψ p ∈ E := IntermediateField.subset_adjoin k _ ⟨p,rfl⟩
  have hbase : ψ.comp (rename Sum.inl) = c.comp φ := by
    apply algHom_ext
    intro i
    simp [ψ,c,coneMap]
  have hz (j : β) : coneX L * c (z j) ∈ E := by
    simpa [ψ,coneMap,c] using hm (X (Sum.inr j))
  have nx : coneX L ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (ConeField L))).mpr Polynomial.X_ne_zero
  have c_all (a : L) : c a ∈ E := by
    have le : IntermediateField.adjoin k ((φ.range : Set L) ∪ Set.range (fun j => z j / z t)) ≤
        E.comap c := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro y (⟨b,rfl⟩ | ⟨j,rfl⟩)
      · change (c.comp φ) b ∈ E
        rw [← hbase]
        exact hm _
      · change c (z j / z t) ∈ E
        rw [map_div₀, ← mul_div_mul_left _ _ nx]
        exact E.div_mem (hz j) (hz t)
    rw [gen] at le
    exact le (show a ∈ (⊤ : IntermediateField k L) from trivial)
  have x_mem : coneX L ∈ E := by
    have h := E.div_mem (hz t) (c_all (z t))
    rwa [mul_div_cancel_right₀ _ ((map_ne_zero_iff c c.injective).mpr ht)] at h
  have all_poly (p : Polynomial L) : algebraMap (Polynomial L) (ConeField L) p ∈ E := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      apply E.mul_mem
      · exact c_all a
      · change coneX L ^ n ∈ E
        exact E.pow_mem x_mem n
  have top : E = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Polynomial L) y
    exact E.div_mem (all_poly p) (all_poly q)
  have dim := Sweep.adjoin_field_dimension (K := k) (ψ.range : Set (ConeField L))
  change Algebra.trdeg k E = _ at dim
  rw [top, Algebra.adjoin_eq] at dim
  have e := (IntermediateField.topEquiv : (⊤ : IntermediateField k (ConeField L)) ≃ₐ[k] (ConeField L)).trdeg_eq
  rw [e, Sweep.fraction_trdeg, Sweep.parameter_step, hd] at dim
  change (Algebra.trdeg k (Ambient k α β ⧸ RingHom.ker ψ.toRingHom)).toNat = _
  calc
    _ = (Algebra.trdeg k ψ.range).toNat := congrArg Cardinal.toNat (Ideal.quotientKerEquivRange ψ).trdeg_eq
    _ = _ := by rw [← dim, ← Nat.cast_one, ← Nat.cast_add, Cardinal.toNat_natCast]

theorem chart_cone_dimension {α β : Type} {d : ℕ} (φ : Base ℚ α →ₐ[ℚ] Sweep.ChartField d)
    (z : β → Sweep.ChartField d) (t : β) (ht : z t ≠ 0)
    (gen : IntermediateField.adjoin ℚ ((φ.range : Set _) ∪ Set.range (fun j => z j / z t)) = ⊤) :
    primeDimension ℚ (coneKernel φ z) = d+1 :=
  by
    exact cone_dimension φ z t ht gen d (Sweep.chart_trdeg d)

theorem shift_monomial_degree (w : ι → ℕ) (μ : κ → ℤ) {C : ℕ}
    (hC : ∀ t, 0 < (C : ℤ) + μ t) (h : ℕ) (m : (ι ⊕ κ) →₀ ℕ) :
    Finsupp.weight (shiftedWeight (C+h) w μ) m =
      Finsupp.weight (shiftedWeight C w μ) m + h * Finsupp.weight pDeg m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | single i n =>
    simp only [Finsupp.weight_single, nsmul_eq_mul]
    cases i with
    | inl i => simp [shiftedWeight,pDeg]
    | inr t =>
      have e : ((↑(C+h : ℕ) : ℤ) + μ t).toNat = ((C : ℤ) + μ t).toNat + h := by
        have := hC t
        omega
      simp only [shiftedWeight, pDeg, Sum.elim_inr, mul_one, e]
      ring

theorem shift_biPiece (w : ι → ℕ) (μ : κ → ℤ) {C : ℕ}
    (hC : ∀ t, 0 < (C : ℤ) + μ t) (h l : ℕ) (s : ℤ) :
    biPiece K (shiftedWeight (C+h) w μ) (toLex ((l : ℤ),s)) =
      biPiece K (shiftedWeight C w μ) (toLex ((l : ℤ), s - (h*l : ℕ))) := by
  ext f
  simp only [mem_biPiece, ofLex_toLex, shift_monomial_degree w μ hC, Nat.cast_add, Nat.cast_mul]
  constructor <;> intro H m hm <;> obtain ⟨hl,hs⟩ := H m hm <;> refine ⟨hl,?_⟩
  · rw [hl] at hs; linarith
  · rw [hl]; linarith

theorem slice_shift (w : ι → ℕ) (μ : κ → ℤ) {C : ℕ}
    (hC : ∀ t, 0 < (C : ℤ) + μ t) (h l : ℕ) (I : Ideal (Ambient K ι κ)) :
    sliceSeries w μ (C+h) I l = PowerSeries.X ^ (h*l) * sliceSeries w μ C I l := by
  ext s
  rw [PowerSeries.coeff_X_pow_mul']
  let r (B : Submodule K (Ambient K ι κ)) := Module.finrank K (B ⧸ (I.restrictScalars K).comap B.subtype)
  have e := congrArg r (shift_biPiece (K := K) w μ hC h l s)
  change pieceRank _ I _ = pieceRank _ I _ at e
  simp only [sliceSeries, PowerSeries.coeff_mk, e]
  split <;> rename_i hle
  · rw [Int.ofNat_sub hle]
  · rw [rank_zero_of_negative (shiftedWeight C w μ) I (toLex ((l : ℤ), (s : ℤ) - ((h*l : ℕ) : ℤ))) (Or.inr (show (s : ℤ) - ↑(h*l) < 0 by omega)),Nat.cast_zero]

theorem stable_shift {w : ι → ℕ} {μ : κ → ℤ} {C : ℕ} (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {I : Ideal (Ambient K ι κ)} {d : ℕ} {a : ℚ} (h : Stable (shiftedWeight C w μ) I d a) (b : ℕ) :
    Stable (shiftedWeight (C+b) w μ) I d a := by
  filter_upwards [h] with l hl
  obtain ⟨F,rf,hf⟩ := hl
  refine ⟨q^(b*l)*F,?_,by simpa only [zpow_natCast] using hf.shift ((b*l : ℕ) : ℤ)⟩
  change Represents (sliceSeries w μ (C+b) I l) _
  rw [slice_shift w μ hC]
  exact rf.shift _

theorem rename_homogeneous {σ τ : Type*} (e : σ → τ) (he : Function.Injective e)
    (v : τ → ℕ) {p : MvPolynomial σ K} {s : ℕ} :
    (rename e p).IsWeightedHomogeneous v s ↔ p.IsWeightedHomogeneous (v ∘ e) s := by
  classical
  have eq (m : σ →₀ ℕ) : Finsupp.weight v (m.mapDomain e) = Finsupp.weight (v ∘ e) m := by
    unfold Finsupp.weight
    simp
  constructor
  · intro h m hm
    rw [← eq]
    apply h
    rw [← mem_support_iff, support_rename_of_injective he]
    exact Finset.mem_image_of_mem _ (mem_support_iff.mpr hm)
  · intro h m hm
    rw [← mem_support_iff, support_rename_of_injective he] at hm
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    exact (eq a).trans (h (mem_support_iff.mp ha))

theorem rename_base_pDeg (p : Base K ι) :
    (rename (Sum.inl : ι → ι ⊕ κ) p).IsWeightedHomogeneous pDeg 0 := by
  apply (rename_homogeneous _ Sum.inl_injective _).mpr
  intro m _
  simp [Finsupp.weight_apply, pDeg, Function.comp_def]

theorem base_proj_zero [Fintype ι] [Fintype κ] {p : Ambient K ι κ}
    (hp : p.IsWeightedHomogeneous pDeg 0) : rename Sum.inl (restrictBase p) = p := by
  let Q : Ideal (Ambient K ι κ) := irrelevant K
  let g := (Ideal.Quotient.mkₐ K Q).comp (rename Sum.inl : Base K ι →ₐ[K] _)
  have he : g.comp restrictBase = Ideal.Quotient.mkₐ K Q := by
    apply algHom_ext
    intro i
    cases i with
    | inl t => simp [restrictBase,g]
    | inr t =>
      simp only [AlgHom.comp_apply,restrictBase,aeval_X,Sum.elim_inr,map_zero]
      change 0 = Ideal.Quotient.mk Q (X (Sum.inr t))
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show X (Sum.inr t) ∈ irrelevant K from Ideal.subset_span ⟨t,rfl⟩)).symm
  have fir : rename Sum.inl (restrictBase p) - p ∈ Q := Ideal.Quotient.eq.mp (DFunLike.congr_fun he p)
  have z := projGe_component_zero (l := 0) (mem_irrelevant.mp fir)
  rw [(IsWeightedHomogeneous.sub (rename_base_pDeg _) hp).weightedHomogeneousComponent_same] at z
  exact sub_eq_zero.mp z

theorem base_rename_piece (v : ι ⊕ κ → ℕ) (s : ℕ) {p : Base K ι} :
    rename Sum.inl p ∈ biPiece K v (toLex ((0 : ℤ),(s : ℤ))) ↔
      p ∈ weightedHomogeneousSubmodule K (v ∘ Sum.inl) s := by
  rw [mem_biPiece, mem_weightedHomogeneousSubmodule, ← rename_homogeneous _ Sum.inl_injective v]
  constructor
  · intro h m hm
    have e := (h m (mem_support_iff.mpr hm)).2
    change (_ : ℤ) = (s : ℤ) at e
    exact_mod_cast e
  · intro h m hm
    exact ⟨Int.ofNat_inj.mpr (rename_base_pDeg p (mem_support_iff.mp hm)),
      Int.ofNat_inj.mpr (h (mem_support_iff.mp hm))⟩

theorem slice_zero_eq_base [Fintype ι] [Fintype κ] (v : ι ⊕ κ → ℕ) (I : Ideal (Ambient K ι κ)) :
    sliceAt v I 0 = quotientSeries (weightedHomogeneousSubmodule K (v ∘ Sum.inl)) (baseKernel I) := by
  ext s
  let V := weightedHomogeneousSubmodule K (v ∘ Sum.inl) s
  let B := biPiece K v (toLex ((0 : ℤ), (s : ℤ)))
  let f : V →ₗ[K] B := (((rename Sum.inl).toLinearMap).comp V.subtype).codRestrict B
    (fun p => (base_rename_piece v s).mpr p.2)
  have sur : Function.Surjective f := by
    intro p
    have hp : p.val.IsWeightedHomogeneous pDeg 0 := by
      intro m hm
      have e := (mem_biPiece.mp p.2 m (mem_support_iff.mpr hm)).1
      change (_ : ℤ) = 0 at e
      omega
    have eq := base_proj_zero hp
    refine ⟨⟨restrictBase p.val,(base_rename_piece v s).mp (by rw [eq]; exact p.2)⟩,Subtype.ext eq⟩
  let S := pieceIdeal (biPiece K v) I (toLex ((0 : ℤ),(s : ℤ)))
  let g := S.mkQ.comp f
  have ker : g.ker = pieceIdeal (weightedHomogeneousSubmodule K (v ∘ Sum.inl)) (baseKernel I) s := by
    ext x
    change S.mkQ (f x) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rfl
  have e := (g.quotKerEquivOfSurjective (S.mkQ_surjective.comp sur)).finrank_eq
  rw [ker] at e
  simp only [sliceAt, quotientSeries, PowerSeries.coeff_mk]
  exact congrArg (Nat.cast : ℕ → ℚ) e.symm

theorem baseKernel_closed {v : ι ⊕ κ → ℕ} {I : Ideal (Ambient K ι κ)} (hi : IsBihomogeneous v I)
    (p : Base K ι) (hp : p ∈ baseKernel I) (s : ℕ) :
    weightedHomogeneousComponent (v ∘ Sum.inl) s p ∈ baseKernel I := by
  classical
  have eq : rename Sum.inl (weightedHomogeneousComponent (v ∘ Sum.inl) s p) =
      weightedHomogeneousComponent v s (rename Sum.inl p) := by
    ext m
    by_cases h : m ∈ Set.range (Finsupp.mapDomain (Sum.inl : ι → ι ⊕ κ))
    · obtain ⟨a,rfl⟩ := h
      rw [coeff_rename_mapDomain _ Sum.inl_injective, coeff_weightedHomogeneousComponent,
        coeff_weightedHomogeneousComponent, coeff_rename_mapDomain _ Sum.inl_injective]
      simp [Finsupp.weight]; rfl
    · rw [coeff_rename_eq_zero _ _ _ (fun u hu => (h ⟨u,hu⟩).elim), coeff_weightedHomogeneousComponent,
        coeff_rename_eq_zero _ _ _ (fun u hu => (h ⟨u,hu⟩).elim),ite_self]
  change rename Sum.inl _ ∈ I
  rw [eq]
  exact hi.scalar_mem hp s

def baseLeading {k α : Type} [Field k] (w : α → ℕ) (B : Ideal (Base k α)) : ℚ := by
  classical
  exact if h : ∃ a : ℚ, ∃ F, Represents (quotientSeries (weightedHomogeneousSubmodule k w) B) F ∧
    Leading (primeDimension k B) F a then h.choose else 0

theorem baseLeading_spec {k α : Type} [Field k] [Fintype α] {w : α → ℕ} (hw : ∀ i, 0 < w i)
    {B : Ideal (Base k α)} [B.IsPrime]
    (closed : ∀ p ∈ B, ∀ s, weightedHomogeneousComponent w s p ∈ B) :
    0 < baseLeading w B ∧ ∃ F, Represents (quotientSeries (weightedHomogeneousSubmodule k w) B) F ∧
      Leading (primeDimension k B) F (baseLeading w B) := by
  classical
  obtain ⟨F,a,rf,hf,ha⟩ := weighted_prime_degree w hw B closed
  have e := (show ∃ a : ℚ, ∃ F, Represents (quotientSeries (weightedHomogeneousSubmodule k w) B) F ∧
    Leading (primeDimension k B) F a from ⟨a,F,rf,hf⟩)
  obtain ⟨G,rg,hg⟩ := e.choose_spec
  obtain rfl := expansion.injective (rf.trans rg.symm)
  simp only [baseLeading,dif_pos e, ← hf.unique hg]
  exact ⟨ha,F,rf,hf⟩

section Generic

variable {k α β L : Type} [Field k] [Field L] [Algebra k L]
variable (e : Ambient k α β →ₐ[k] L)

abbrev onBase := e.comp (rename Sum.inl : Base k α →ₐ[k] _)
abbrev baseField := IntermediateField.adjoin k ((onBase e).range : Set L)
abbrev Pspace (k α β : Type) [Field k] := weightedHomogeneousSubmodule k (pDeg (ι := α) (κ := β))

def genericSpace (J : Ideal (Ambient k α β)) (l : ℕ) : Submodule (baseField e) L :=
  Submodule.span _ {y | ∃ p ∈ J, p ∈ Pspace k α β l ∧ e p = y}

theorem generic_mem {J : Ideal (Ambient k α β)} {l : ℕ} {p : Ambient k α β}
    (hp : p ∈ J) (hl : p ∈ Pspace k α β l) : e p ∈ genericSpace e J l :=
  Submodule.subset_span ⟨p,hp,hl,rfl⟩

theorem base_fraction (u : baseField e) : ∃ a b : Base k α,
    onBase e b ≠ 0 ∧ (u : L) = onBase e a / onBase e b := by
  obtain ⟨r,hr,s,hs,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp u.2
  rw [Algebra.adjoin_eq] at hr hs
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨b,rfl⟩ := hs
  by_cases hn : onBase e b = 0
  · exact ⟨0,1,by simp,by simpa [hn] using eq⟩
  · exact ⟨a,b,hn,eq⟩

theorem generic_clear {J : Ideal (Ambient k α β)} {l : ℕ} {x : L} (h : x ∈ genericSpace e J l) :
    ∃ b : Base k α, onBase e b ≠ 0 ∧ ∃ p ∈ J, p ∈ Pspace k α β l ∧ e p = onBase e b * x := by
  have mul {p : Ambient k α β} (hp : p ∈ J) (hl : p ∈ Pspace k α β l) (a : Base k α) :
      rename Sum.inl a * p ∈ J ∧ rename Sum.inl a * p ∈ Pspace k α β l :=
    ⟨J.mul_mem_left _ hp,by simpa using (rename_base_pDeg a).mul hl⟩
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,hp,hl,rfl⟩ := hy
    exact ⟨1,by simp,p,hp,hl,by simp⟩
  | zero => exact ⟨1,by simp,0,J.zero_mem,Submodule.zero_mem _,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha,p,hp,pl,ep⟩ := hy
    obtain ⟨b,hb,r,hr,rl,er⟩ := hz
    obtain ⟨mem₁,hl₁⟩ := mul hp pl b
    obtain ⟨mem₂,hl₂⟩ := mul hr rl a
    refine ⟨a*b,by rw [map_mul]; exact mul_ne_zero ha hb, _,J.add_mem mem₁ mem₂,
      Submodule.add_mem _ hl₁ hl₂,?_⟩
    simp only [map_add,map_mul,ep,er]
    change onBase e b * _ + onBase e a * _ = _
    ring
  | smul u y _ hy =>
    obtain ⟨a,ha,p,hp,pl,ep⟩ := hy
    obtain ⟨r,b,hb,eu⟩ := base_fraction e u
    obtain ⟨mem,hl⟩ := mul hp pl r
    refine ⟨a*b,by rw [map_mul]; exact mul_ne_zero ha hb, _,mem,hl,?_⟩
    simp only [map_mul,ep]
    change onBase e r * _ = _ * ((u : L) * y)
    rw [eu]
    field_simp

theorem genericSpace_mono {I J : Ideal (Ambient k α β)} (le : I ≤ J) (l : ℕ) :
    genericSpace e I l ≤ genericSpace e J l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,hl,rfl⟩
  exact generic_mem e (le hp) hl

theorem genericSpace_cut [Fintype α] [Fintype β] {J : Ideal (Ambient k α β)} {v : α ⊕ β → ℕ}
    (hj : IsBihomogeneous v J) {l : ℕ} {x : Ambient k α β} (hx : x ∈ Pspace k α β l) :
    genericSpace e (J ⊔ Ideal.span {x}) l =
      genericSpace e J l ⊔ Submodule.span (baseField e) {e x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,hl,rfl⟩
    obtain ⟨z,hz,r,hr,eq⟩ := Submodule.mem_sup.mp hp
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hr
    let V := Pspace k α β
    let _ : GradedAlgebra V := weightedGradedAlgebra k pDeg
    have H := congrArg (fun y => (DirectSum.decompose V y l : Ambient k α β)) eq
    have prod : (DirectSum.decompose V (b*x) l : Ambient k α β) =
        (DirectSum.decompose V b 0 : Ambient k α β) * x := by
      have h := DirectSum.coe_decompose_mul_add_of_right_mem (a := b) (i := 0) V hx
      exact (congrArg (fun n => (DirectSum.decompose V (b*x) n : Ambient k α β)) (Nat.zero_add l)).symm.trans h
    rw [DirectSum.decompose_add,DirectSum.add_apply,Submodule.coe_add,prod,
      DirectSum.decompose_of_mem_same V hl] at H
    rw [← H,map_add,map_mul]
    apply Submodule.add_mem_sup
    · apply generic_mem e _ (DirectSum.decompose V z l).2
      exact (weightedDecomposition.decompose'_apply k pDeg z l).symm ▸ hj.projective_mem hz l
    · let b₀ := (DirectSum.decompose V b 0 : Ambient k α β)
      have eqb := base_proj_zero (DirectSum.decompose V b 0).2
      let c : baseField e := ⟨onBase e (restrictBase b₀),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
      exact Submodule.mem_span_singleton.mpr ⟨c,by change e (rename Sum.inl (restrictBase b₀)) * _ = _; rw [eqb]⟩
  · apply sup_le (genericSpace_mono e le_sup_left l)
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (generic_mem e
      (Ideal.mem_sup_right (Ideal.subset_span (by simp))) hx))

theorem sliceAt_zero_of {v : α ⊕ β → ℕ} (J : Ideal (Ambient k α β)) (l : ℕ)
    (h : ∀ s : ℕ, ∀ x ∈ biPiece k v (toLex ((l : ℤ),(s : ℤ))), x ∈ J) : sliceAt v J l = 0 := by
  ext s
  simp only [sliceAt, PowerSeries.coeff_mk, map_zero,Nat.cast_eq_zero]
  have top : pieceIdeal (biPiece k v) J (toLex ((l : ℤ),(s : ℤ))) = ⊤ :=
    top_unique fun y _ => h s y y.2
  unfold pieceRank
  rw [top]
  exact Module.finrank_zero_of_subsingleton

theorem scalar_piece_of_pDegree {v : α ⊕ β → ℕ} {l s : ℕ} {p : Ambient k α β}
    (h : p ∈ Pspace k α β l) : weightedHomogeneousComponent v s p ∈
      biPiece k v (toLex ((l : ℤ),(s : ℤ))) := by
  classical
  apply mem_biPiece.mpr
  intro m hm
  rw [support_weightedHomogeneousComponent,Finset.mem_filter] at hm
  exact ⟨Int.ofNat_inj.mpr (h (mem_support_iff.mp hm.1)),Int.ofNat_inj.mpr hm.2⟩

theorem base_slice_strict [Fintype α] [Fintype β] {v : α ⊕ β → ℕ} (hv : ∀ i, 0 < v i)
    {P J : Ideal (Ambient k α β)} (hp : P.IsPrime) (hb : IsBihomogeneous v J)
    (lt : baseKernel P < baseKernel J) :
    HasSliceLead v J 0 (primeDimension k (baseKernel P)) 0 := by
  let B := baseKernel P
  let D := primeDimension k B
  by_cases top : baseKernel J = ⊤
  · have jt : J = ⊤ := J.eq_top_iff_one.mpr (by
      have h : (1 : Base k α) ∈ baseKernel J := top ▸ Submodule.mem_top
      change rename Sum.inl 1 ∈ J at h
      simpa using h)
    refine ⟨0, ?_, Leading.zero _⟩
    rw [jt,show sliceAt v (⊤ : Ideal (Ambient k α β)) 0 = 0 from sliceAt_zero_of _ 0 (by simp)]
    simp [Represents]
  have dim (Q : Ideal (Base k α)) (hq : Q.IsPrime) (le : baseKernel J ≤ Q) :=
    prime_dimension_lt (K := k) (hp.comap _) hq (lt.trans_le le)
  obtain ⟨Q,hQ,le⟩ := Ideal.exists_le_maximal _ top
  have pos : primeDimension k Q < D := dim Q hQ.isPrime le
  let V := weightedHomogeneousSubmodule k (v ∘ Sum.inl)
  let _ : GradedAlgebra V := weightedGradedAlgebra _ _
  let _ (s : ℕ) : FiniteDimensional k (V s) := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg k _ (fun i => (hv (Sum.inl i)).ne') s)
  have h := quotient_pole_bound V (D-1) (baseKernel J) (fun s p h =>
    (weightedDecomposition.decompose'_apply k _ p s).symm ▸ baseKernel_closed hb p h s)
    (fun Q hQ le => by have h : primeDimension k Q < D := dim Q hQ le; omega)
  obtain ⟨F,a,rf,hf⟩ := h
  refine ⟨F,?_,?_⟩
  · rw [slice_zero_eq_base]; exact rf
  · change Leading D F 0
    exact (show D-1+1 = D by omega) ▸ hf.weaken

theorem genericSpace_finite [Fintype β] (J : Ideal (Ambient k α β)) (l : ℕ) :
    FiniteDimensional (baseField e) (genericSpace e J l) := by
  let S := Submodule.span (baseField e) (Set.range fun i : β => e (X (Sum.inr i)))
  have fg : S.FG := Submodule.fg_span (Set.finite_range _)
  let _ := Module.Finite.iff_fg.mpr (fg.pow l)
  have incl : genericSpace e J l ≤ S^l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hj,hp,rfl⟩
    clear hj
    change p.IsWeightedHomogeneous pDeg l at hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | monomial m a hd =>
      rw [← hd]
      clear hd
      induction m using Finsupp.induction with
      | zero =>
        rw [map_zero,pow_zero]
        change e (MvPolynomial.C a) ∈ (1 : Submodule (baseField e) L)
        rw [algHom_C]
        exact Submodule.mem_one.mpr ⟨algebraMap k (baseField e) a,by simp⟩
      | single_add i n m _ _ ih =>
        rw [map_add,Finsupp.weight_single,monomial_single_add,map_mul,map_pow,pow_add]
        apply Submodule.mul_mem_mul _ ih
        cases i with
        | inl i =>
          change e (X (Sum.inl i)) ^ n ∈ S^(n • (0 : ℕ))
          rw [nsmul_zero,pow_zero]
          let c : baseField e := ⟨onBase e (X i),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
          apply Submodule.mem_one.mpr
          exact ⟨c^n,by simp [c,onBase]⟩
        | inr i =>
          change e (X (Sum.inr i)) ^ n ∈ S^(n • (1 : ℕ))
          simpa using Submodule.pow_mem_pow S (Submodule.subset_span (Set.mem_range_self i)) n
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective incl)

theorem slice_generic_degree [Fintype α] [Fintype β]
    {v : α ⊕ β → ℕ} (hv : ∀ i, 0 < v i) {P : Ideal (Ambient k α β)} (hp : P.IsPrime)
    (ph : IsBihomogeneous v P)
    (ker : ∀ l p, p ∈ Pspace k α β l → (e p = 0 ↔ p ∈ P)) (l : ℕ) :
    HasSliceLead v P l (primeDimension k (baseKernel P))
      ((Module.finrank (baseField e) (genericSpace e ⊤ l) : ℚ) * baseLeading (v ∘ Sum.inl) (baseKernel P)) := by
  classical
  let B := baseKernel P
  let D := primeDimension k B
  let b := baseLeading (v ∘ Sum.inl) B
  let _ (J : Ideal (Ambient k α β)) := genericSpace_finite e J l
  let r (J : Ideal (Ambient k α β)) := (Module.finrank (baseField e) (genericSpace e J l) : ℚ)
  have _ : B.IsPrime := hp.comap _
  have kerB (u : Base k α) := ker 0 (rename Sum.inl u) (rename_base_pDeg u)
  have aux (J : Ideal (Ambient k α β)) (le : P ≤ J) (hj : IsBihomogeneous v J) :
      HasSliceLead v J l D ((r ⊤-r J)*b) := by
    induction J using WellFoundedGT.induction with
    | ind J ih =>
      by_cases existsX : ∃ (s : ℕ) (x : Ambient k α β), x ∈ biPiece k v (toLex ((l : ℤ),(s : ℤ))) ∧ x ∉ J
      · obtain ⟨s,x,hx,nx⟩ := existsX
        have xl : x ∈ Pspace k α β l := by
          intro m hm
          exact Int.ofNat_inj.mp (mem_biPiece.mp hx m (mem_support_iff.mpr hm)).1
        let U := J ⊔ Ideal.span {x}
        let H := J.colon {x}
        have ch : IsBihomogeneous v H := homogeneous_colon _ hj hx
        have inc : B ≤ baseKernel H := fun y hy =>
          Submodule.mem_colon_singleton.mpr (J.mul_mem_right _ (le hy))
        obtain ⟨F,rf,hf⟩ := ih U (Submodule.lt_sup_iff_notMem.mpr nx) (le.trans le_sup_left)
          (hj.sup (Ideal.homogeneous_span _ _ (by simpa using (show SetLike.IsHomogeneousElem (biPiece k v) x from ⟨_,hx⟩))))
        have eq := slice_colon hv hj hx (l : ℤ)
        rw [sub_self] at eq
        have add {a : ℚ} (h : HasSliceLead v H 0 D a) : HasSliceLead v J l D (((r ⊤ - r U)*b)+a) := by
          obtain ⟨G,rg,hg⟩ := h
          refine ⟨F + q^s*G,?_, hf.add (by simpa using hg.shift (s : ℤ))⟩
          rw [eq]
          change expansion _ = _
          rw [map_add,rf,show expansion (q ^ s * G) = _ from rg.shift s,map_add]
        have space := genericSpace_cut e hj xl
        by_cases dep : e x ∈ genericSpace e J l
        · have eqr : r U = r J := by
            dsimp [r,U]
            rw [space,sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr dep))]
          obtain ⟨u,nu,p,pj,pl,ep⟩ := generic_clear e dep
          have m : rename Sum.inl u * x - p ∈ P := (ker l _
            ((show (rename Sum.inl u*x).IsWeightedHomogeneous pDeg l by
              simpa using (rename_base_pDeg u).mul xl).sub pl)).mp (by simp [onBase] at ep; simp [ep])
          have uh : u ∈ baseKernel H := Submodule.mem_colon_singleton.mpr
            (show rename Sum.inl u * x ∈ J by simpa using J.add_mem (le m) pj)
          have lt := lt_of_le_of_ne inc (fun eq => nu ((kerB u).mpr (show u ∈ B by rw [eq]; exact uh)))
          simpa [eqr] using add (base_slice_strict hv hp ch lt)
        · have same : baseKernel H = B := le_antisymm (by
            intro u hu
            apply (kerB u).mp
            by_contra nz
            let c : baseField e := ⟨onBase e u,IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
            apply dep
            apply (Submodule.smul_mem_iff _ (show c ≠ 0 from fun eq => nz (congrArg Subtype.val eq))).mp
            have hh : rename Sum.inl u*x ∈ J := Submodule.mem_colon_singleton.mp hu
            have m := generic_mem e hh (show rename Sum.inl u*x ∈ Pspace k α β l by simpa using (rename_base_pDeg u).mul xl)
            rwa [map_mul] at m) inc
          have base : HasSliceLead v H 0 D b := by
            obtain ⟨_,G,rg,hg⟩ := baseLeading_spec (fun i => hv (Sum.inl i)) (baseKernel_closed ph)
            exact ⟨G,by rw [slice_zero_eq_base,same]; exact rg,hg⟩
          have nr : r U = r J + 1 := by
            have h := (genericSpace e J l).finrank_sup_add_finrank_inf_eq (Submodule.span (baseField e) {e x})
            rw [← space, (Submodule.disjoint_span_singleton_of_notMem dep).eq_bot,finrank_bot,add_zero,
              finrank_span_singleton (show e x ≠ 0 from fun eq => dep (by rw [eq]; exact Submodule.zero_mem _))] at h
            dsimp [r,U]
            exact_mod_cast h
          convert add base using 1
          rw [nr]; ring
      · push Not at existsX
        have eq : genericSpace e ⊤ l = genericSpace e J l := le_antisymm (by
          apply Submodule.span_le.mpr
          rintro _ ⟨p,_,pl,rfl⟩
          apply generic_mem e _ pl
          have hh := bihomogeneous_iff.mp hj
          let _ := weightedGradedAlgebra k v
          have hs : J.IsHomogeneous (weightedHomogeneousSubmodule k v) := fun s x h =>
            (weightedDecomposition.decompose'_apply k v x s).symm ▸ hh.2 x h s
          exact (mem_iff_weightedHomogeneousComponent_mem k v hs p).mpr fun s =>
            existsX s _ (scalar_piece_of_pDegree pl)) (genericSpace_mono e le_top l)
        have eqr : r ⊤ = r J := congrArg (fun S : Submodule (baseField e) L => (Module.finrank (baseField e) S : ℚ)) eq
        rw [eqr,sub_self,zero_mul]
        exact ⟨0,by rw [sliceAt_zero_of J l existsX]; simp [Represents],Leading.zero _⟩
  have zero : genericSpace e P l = ⊥ := by
    apply bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨p,hp,hl,rfl⟩
    exact (ker l p hl).mpr hp
  have rz : r P = 0 := by
    dsimp [r]; rw [zero,finrank_bot,Nat.cast_zero]
  simpa only [rz,sub_zero] using aux P le_rfl ph

theorem genericSpace_mul (i j : ℕ) : genericSpace e ⊤ i * genericSpace e ⊤ j ≤ genericSpace e ⊤ (i+j) := by
  apply Submodule.mul_le.mpr
  intro a ha b hb
  obtain ⟨u,nu,p,_,pl,ep⟩ := generic_clear e ha
  obtain ⟨v,nv,r,_,rl,er⟩ := generic_clear e hb
  let c : baseField e := ⟨onBase e (u*v),IntermediateField.subset_adjoin k _ ⟨u*v,rfl⟩⟩
  have nc : c ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    exact (mul_ne_zero nu nv) (by simpa [c] using h')
  apply (Submodule.smul_mem_iff _ nc).mp
  have m := generic_mem e (Submodule.mem_top : p*r ∈ (⊤ : Ideal _)) (pl.mul rl)
  rw [map_mul,ep,er] at m
  change onBase e (u*v) * (a*b) ∈ _
  rw [map_mul]
  convert m using 1
  ring

set_option maxHeartbeats 1000000 in
theorem projLeading_eq_fieldRank [Fintype α] [Fintype β]
    {w : α → ℕ} {μ : β → ℤ} {C : ℕ} (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t)
    {P : Ideal (Ambient k α β)} (hp : P.IsPrime) (ph : IsBihomogeneous (shiftedWeight C w μ) P)
    (hn : ¬ irrelevant k ≤ P) (dim : primeDimension k (baseKernel P) = primeDimension k P - 1)
    (ker : ∀ l p, p ∈ Pspace k α β l → (e p = 0 ↔ p ∈ P)) (t : β) (et : e (X (Sum.inr t)) = 1) :
    projLeading w μ C P = (Module.finrank (baseField e) (IntermediateField.adjoin (baseField e) (e.range : Set L)) : ℚ) *
      baseLeading w (baseKernel P) ∧ 0 < projLeading w μ C P := by
  classical
  let E := baseField e
  let Y := IntermediateField.adjoin E (e.range : Set L)
  let V := genericSpace e ⊤
  let b := baseLeading w (baseKernel P)
  have _ : (baseKernel P).IsPrime := hp.comap _
  have cl := baseKernel_closed (v := shiftedWeight C w μ) ph
  have pos : 0 < b := (baseLeading_spec hw cl).1
  let _ (i : ℕ) := genericSpace_finite e ⊤ i
  have v1 : 1 ∈ V 1 := by
    rw [← et]; exact generic_mem e Submodule.mem_top (isWeightedHomogeneous_X k pDeg (Sum.inr t))
  have mono : Monotone V := monotone_nat_of_le_succ (fun i y hy => by
    simpa using genericSpace_mul e i 1 (Submodule.mul_mem_mul hy v1))
  have ranks : ∀ᶠ i : ℕ in Filter.atTop, projLeading w μ C P = (Module.finrank E (V i) : ℚ) * b := by
    filter_upwards [stable_projLeading hw hC hp ph hn] with i hi
    obtain ⟨F,rf,hf⟩ := hi
    obtain ⟨G,rg,hg⟩ := slice_generic_degree e (shiftedWeight_pos hw hC) hp ph ker i
    obtain rfl := expansion.injective (rf.trans rg.symm)
    rw [dim] at hg
    exact hf.unique hg
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ranks
  let n := N+1
  have hn' : N ≤ n := Nat.le_succ _
  have stable (i : ℕ) (hi : n ≤ i) : V n = V i := by
    apply Submodule.eq_of_le_of_finrank_eq (mono hi)
    exact_mod_cast mul_right_cancel₀ pos.ne' ((hN n hn').symm.trans (hN i (hn'.trans hi)))
  let A : Subalgebra E (L) :=
    { (V n) with
      one_mem' := mono (Nat.succ_le_succ (Nat.zero_le N)) v1
      mul_mem' := fun {x y} hx hy => (stable (n+n) (Nat.le_add_right _ _)) ▸
        genericSpace_mul e n n (Submodule.mul_mem_mul hx hy)
      algebraMap_mem' := fun r => by
        simpa [Algebra.algebraMap_eq_smul_one] using (V n).smul_mem r (mono (Nat.succ_le_succ (Nat.zero_le N)) v1) }
  let _ : FiniteDimensional E A := genericSpace_finite e ⊤ n
  let U := Algebra.IsAlgebraic.toIntermediateField A
  have range_mem (p : Ambient k α β) : e p ∈ U := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [algHom_C]
      exact U.algebraMap_mem (algebraMap k E a)
    | add p r hp hr => rw [map_add]; exact U.add_mem hp hr
    | mul_X p i hp =>
      rw [map_mul]
      apply U.mul_mem hp
      cases i with
      | inl i =>
        let a : E := ⟨onBase e (X i),IntermediateField.subset_adjoin k _ ⟨_,rfl⟩⟩
        simpa [a,onBase] using U.algebraMap_mem a
      | inr i =>
        exact mono (Nat.succ_le_succ (Nat.zero_le N))
          (generic_mem e Submodule.mem_top (isWeightedHomogeneous_X k pDeg (Sum.inr i)))
  have eq : V n = Y.toSubalgebra.toSubmodule := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,_,_,rfl⟩
      exact IntermediateField.subset_adjoin E _ ⟨p,rfl⟩
    · have le : Y ≤ U := IntermediateField.adjoin_le_iff.mpr (fun _ ⟨p,hp⟩ => hp ▸ range_mem p)
      exact le
  have d := (LinearEquiv.ofEq _ _ eq).finrank_eq
  change Module.finrank E (V n) = Module.finrank E Y at d
  have eqn := (hN n hn').trans (congrArg (fun r : ℕ => (r : ℚ)*b) d)
  have _ : FiniteDimensional E Y := by
    change FiniteDimensional E Y.toSubalgebra.toSubmodule
    rw [← eq]; exact genericSpace_finite e ⊤ n
  exact ⟨eqn,eqn ▸ mul_pos (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank E Y)) pos⟩

end Generic

theorem homogeneous_rescale {k σ R : Type} [Field k] [CommRing R] [Algebra k R]
    (e f : MvPolynomial σ k →ₐ[k] R) (u : R) (v : σ → ℕ)
    (hx : ∀ i, f (X i) = u^(v i) * e (X i)) {p : MvPolynomial σ k} {l : ℕ}
    (hl : p.IsWeightedHomogeneous v l) : f p = u^l * e p := by
  induction hl using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p r _ _ hp hr => rw [map_add,map_add,hp,hr,mul_add]
  | monomial m a hd =>
    rw [← hd,monomial_eq]
    simp only [map_mul,algHom_C,Finsupp.prod,map_prod,map_pow,hx,mul_pow,Finset.prod_mul_distrib]
    have eq : (∏ x ∈ m.support, (u^(v x))^(m x)) = u^(Finsupp.weight v m) := by
      rw [Finsupp.weight_apply]
      simp only [Finsupp.sum,nsmul_eq_mul,← pow_mul]
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.mul_comm]; rfl
    rw [eq]
    ring

section ChartComparison

variable {k α β L : Type} [Field k] [Field L] [Algebra k L] (φ : Base k α →ₐ[k] L) (z : β → L)

def chartAt (t : β) : Ambient k α β →ₐ[k] L :=
  aeval (Sum.elim (fun i => φ (X i)) (fun j => z j / z t))

theorem chartAt_onBase (t : β) : onBase (chartAt φ z t) = φ := by
  apply algHom_ext
  intro i
  simp [onBase,chartAt]

theorem chartAt_ker (t : β) (ht : z t ≠ 0) (l : ℕ) (p : Ambient k α β) (hl : p ∈ Pspace k α β l) :
    chartAt φ z t p = 0 ↔ p ∈ coneKernel φ z := by
  let c : L →ₐ[k] ConeField L := IsScalarTower.toAlgHom k L _
  let u := coneX L * c (z t)
  have nx : coneX L ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) _)).mpr Polynomial.X_ne_zero
  have nc := (map_ne_zero_iff c c.injective).mpr ht
  have eq := homogeneous_rescale (c.comp (chartAt φ z t)) (coneMap φ z) u pDeg (by
    intro i
    cases i with
    | inl i => simp [coneMap,chartAt,pDeg,c]
    | inr j =>
      simp only [coneMap,chartAt,pDeg,aeval_X,Sum.elim_inr,AlgHom.comp_apply,pow_one,map_div₀]
      change coneX L * c (z j) = coneX L * c (z t) * (c (z j) / c (z t))
      field_simp) hl
  change _ ↔ coneMap φ z p = 0
  rw [eq,mul_eq_zero,or_iff_right (pow_ne_zero _ (mul_ne_zero nx nc))]
  exact (map_eq_zero_iff c c.injective).symm

theorem cone_baseKernel (t : β) (ht : z t ≠ 0) : baseKernel (coneKernel φ z) = RingHom.ker φ.toRingHom := by
  ext p
  change rename Sum.inl p ∈ coneKernel φ z ↔ φ p = 0
  rw [← chartAt_ker φ z t ht 0 _ (rename_base_pDeg p)]
  change onBase (chartAt φ z t) p = 0 ↔ _
  rw [chartAt_onBase]

theorem chartAt_relevant (t : β) (ht : z t ≠ 0) : ¬ irrelevant k ≤ coneKernel φ z := by
  intro h
  have eq := (chartAt_ker φ z t ht 1 _ (isWeightedHomogeneous_X k pDeg (Sum.inr t))).mpr
    (h (Ideal.subset_span ⟨t,rfl⟩))
  simp [chartAt,ht] at eq

theorem chartAt_generates (t : β)
    (gen : IntermediateField.adjoin k ((φ.range : Set L) ∪ Set.range (fun j => z j / z t)) = ⊤) :
    IntermediateField.adjoin k (((onBase (chartAt φ z t)).range : Set L) ∪
      Set.range (fun j : β => chartAt φ z t (X (Sum.inr j)))) = ⊤ := by
  rw [chartAt_onBase]
  simpa only [chartAt,aeval_X,Sum.elim_inr] using gen

end ChartComparison

set_option maxHeartbeats 1000000 in
theorem projLeading_eq_chart_weight {n d : ℕ} {β : Type} [Fintype β]
    (φ : Base ℚ (Sweep.Entry n) →ₐ[ℚ] Sweep.ChartField d) (z : β → Sweep.ChartField d)
    (t : β) (ht : z t ≠ 0)
    (gen : IntermediateField.adjoin ℚ ((φ.range : Set _) ∪ Set.range (fun j => z j / z t)) = ⊤)
    (f : Fin n → ℤ) (hf : StrictMono f) (μ : β → ℤ) (C : ℕ) (hC : ∀ i, 0 < (C : ℤ) + μ i)
    (hb : IsBihomogeneous (shiftedWeight C (Sweep.entryWeight f) μ) (coneKernel φ z)) :
    (∏ i : Sweep.Entry n, (Sweep.entryWeight f i : ℚ)) * projLeading (Sweep.entryWeight f) μ C (coneKernel φ z) =
    (∏ i : Sweep.Entry n, (Sweep.entryWeight f i : ℚ)) *
      Sweep.imageWeight φ (Sweep.entryWeight f) (Sweep.entryWeight_pos hf) * Sweep.genericDegree φ := by
  let P := coneKernel φ z
  let w := Sweep.entryWeight f
  have hw := Sweep.entryWeight_pos hf
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have ir := chartAt_relevant φ z t ht
  have dp := chart_cone_dimension φ z t ht gen
  have dim : primeDimension ℚ P - 1 = d := by rw [show primeDimension ℚ P = d+1 from dp]; omega
  have base := cone_baseKernel φ z t ht
  have img : primeDimension ℚ (baseKernel P) = Sweep.imageDim φ := by
    rw [show baseKernel P = _ from base]
    exact congrArg Cardinal.toNat (Ideal.quotientKerEquivRange φ).trdeg_eq
  have eq : projLeading w μ C P = Sweep.imageWeight φ w hw * Sweep.genericDegree φ := by
    by_cases finite : 0 < Sweep.genericDegree φ
    · let e := chartAt φ z t
      have degree : Module.finrank (baseField e) (Sweep.ChartField d) = Sweep.genericDegree φ := by
        unfold baseField
        rw [show onBase e = φ from chartAt_onBase φ z t]
        rfl
      have hd := (Sweep.genericDegree_pos_iff φ).mp finite
      have num := (projLeading_eq_fieldRank e hw hC hp hb ir (img.trans (hd.trans dim.symm))
        (chartAt_ker φ z t ht) t (by simp [e,chartAt,ht])).1
      let Y := IntermediateField.adjoin (baseField e) (e.range : Set (Sweep.ChartField d))
      have all : Y = ⊤ := by
        have le : IntermediateField.adjoin ℚ (((onBase e).range : Set _) ∪
            Set.range (fun j : β => e (X (Sum.inr j)))) ≤ Y.restrictScalars ℚ := by
          apply IntermediateField.adjoin_le_iff.mpr
          rintro y (⟨b,rfl⟩ | ⟨j,rfl⟩)
          · change e (rename Sum.inl b) ∈ Y
            exact IntermediateField.subset_adjoin (baseField e) (e.range : Set (Sweep.ChartField d)) ⟨_,rfl⟩
          · change e (X (Sum.inr j)) ∈ Y
            exact IntermediateField.subset_adjoin (baseField e) (e.range : Set (Sweep.ChartField d)) ⟨_,rfl⟩
        rw [show IntermediateField.adjoin ℚ _ = ⊤ from chartAt_generates φ z t gen] at le
        exact top_unique fun _ _ => le trivial
      have degY : Module.finrank (baseField e) Y = Sweep.genericDegree φ := by
        rw [all]
        exact (IntermediateField.topEquiv : (⊤ : IntermediateField (baseField e) _) ≃ₐ[baseField e] (Sweep.ChartField d)).toLinearEquiv.finrank_eq.trans degree
      have cl := baseKernel_closed hb
      rw [base] at cl
      obtain ⟨G,rg,hg⟩ := Sweep.imageWeight_of_homogeneous φ w hw cl
      have _ := Sweep.image_kernel_prime φ
      obtain ⟨_,F,rf,h⟩ := baseLeading_spec hw cl
      obtain rfl := expansion.injective (rf.trans rg.symm)
      rw [num,degY,show baseKernel P = _ from base,h.unique hg,mul_comm]
    · have hlt : Sweep.imageDim φ < d := lt_of_le_of_ne (Sweep.image_le_parameters φ)
          (fun eq => finite ((Sweep.genericDegree_pos_iff φ).mpr eq))
      rw [projLeading_eq_zero_of_base_lt hw hC hp hb ir (by rw [img,dim]; exact hlt),
        Nat.eq_zero_of_not_pos finite,Nat.cast_zero,mul_zero]
  rw [eq,mul_assoc]

theorem chart_M_geom {n : ℕ} {β : Type} [Fintype β] (below : Perm n → Perm n → Prop)
    (u v w : Perm n) (hu : below u w) (hv : below v w) (f : Fin n → ℤ) (hf : StrictMono f)
    (z : β → Sweep.ChartField (Sweep.chartDim u v w)) (t : β) (ht : z t ≠ 0)
    (gen : IntermediateField.adjoin ℚ (((Sweep.chartMap u v w).range : Set _) ∪ Set.range (fun j => z j / z t)) = ⊤)
    (μ : β → ℤ) (C : ℕ) (hC : ∀ i, 0 < (C : ℤ) + μ i)
    (hb : IsBihomogeneous (shiftedWeight C (Sweep.entryWeight f) μ) (coneKernel (Sweep.chartMap u v w) z)) :
    (∏ i : Sweep.Entry n, (Sweep.entryWeight f i : ℚ)) *
      projLeading (Sweep.entryWeight f) μ C (coneKernel (Sweep.chartMap u v w) z) = Sweep.M_geom below f hf u v w := by
  simpa [Sweep.M_geom,hu,hv] using projLeading_eq_chart_weight (Sweep.chartMap u v w) z t ht gen f hf μ C hC hb

section Intrinsic

variable {k α β : Type} [Field k]

abbrev coneResidue (P : Ideal (Ambient k α β)) [P.IsPrime] :
    Ambient k α β →ₐ[k] FractionRing (Ambient k α β ⧸ P) :=
  (IsScalarTower.toAlgHom k _ _).comp (Ideal.Quotient.mkₐ k P)

theorem exists_pivot {P : Ideal (Ambient k α β)} (hn : ¬ irrelevant k ≤ P) :
    ∃ t : β, X (Sum.inr t : α ⊕ β) ∉ P := by
  by_contra! h
  exact hn (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))

def residueChart (P : Ideal (Ambient k α β)) [P.IsPrime] (t : β) :=
  chartAt (onBase (coneResidue P)) (fun j : β => coneResidue P (X (Sum.inr j))) t

set_option maxHeartbeats 800000 in
theorem residueChart_ker (P : Ideal (Ambient k α β)) [P.IsPrime] (t : β)
    (ht : X (Sum.inr t : α ⊕ β) ∉ P) (l : ℕ) (p : Ambient k α β) (hl : p ∈ Pspace k α β l) :
    residueChart P t p = 0 ↔ p ∈ P := by
  let ρ := coneResidue P
  let z := ρ (X (Sum.inr t))
  have ker (y : Ambient k α β) : ρ y = 0 ↔ y ∈ P := by
    let R := Ambient k α β ⧸ P
    change algebraMap R (FractionRing R) (Ideal.Quotient.mk P y) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R)), Ideal.Quotient.eq_zero_iff_mem]
  have nz : z ≠ 0 := fun h => ht ((ker _).mp h)
  have h := homogeneous_rescale (residueChart P t) ρ z pDeg (by
    intro i
    cases i with
    | inl i => simp [residueChart, chartAt, onBase,ρ,pDeg]
    | inr i =>
      simp only [residueChart,chartAt,aeval_X,Sum.elim_inr]
      change ρ (X (Sum.inr i)) = z^1 * (ρ (X (Sum.inr i)) / z)
      field_simp) hl
  rw [← ker,h,mul_eq_zero,or_iff_right (pow_ne_zero _ nz)]

def genericProjRank (k : Type) [Field k] {α β : Type} (P : Ideal (Ambient k α β)) [P.IsPrime] : ℕ := by
  classical
  exact if hn : ∃ t : β, X (Sum.inr t : α ⊕ β) ∉ P then
    let e := residueChart P hn.choose
    Module.finrank (baseField e) (IntermediateField.adjoin (baseField e) (e.range : Set (FractionRing (Ambient k α β ⧸ P)))) else 0

theorem projLeading_eq_genericProjRank [Fintype α] [Fintype β] {w : α → ℕ} {μ : β → ℤ} {C : ℕ} (hw : ∀ i, 0 < w i)
    (hC : ∀ t, 0 < (C : ℤ) + μ t) {P : Ideal (Ambient k α β)} [hp : P.IsPrime]
    (ph : IsBihomogeneous (shiftedWeight C w μ) P) (hn : ¬ irrelevant k ≤ P)
    (dim : primeDimension k (baseKernel P) = primeDimension k P - 1) :
    projLeading w μ C P = (genericProjRank k P : ℚ) * baseLeading w (baseKernel P) ∧
      0 < projLeading w μ C P := by
  classical
  have pivot := exists_pivot hn
  let t := pivot.choose
  let e := residueChart P t
  let R := Ambient k α β ⧸ P
  have nz : coneResidue P (X (Sum.inr t)) ≠ 0 := by
    change algebraMap R (FractionRing R) (Ideal.Quotient.mk P (X (Sum.inr t))) ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr
      (fun h => pivot.choose_spec (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have et : e (X (Sum.inr t)) = 1 := by
    simp only [e,residueChart,chartAt,aeval_X,Sum.elim_inr,div_self nz]
  rw [genericProjRank,dif_pos pivot]
  exact projLeading_eq_fieldRank e hw hC hp ph hn dim (residueChart_ker P t pivot.choose_spec) t et

theorem proj_slice_stabilizes [Fintype α] [Fintype β] {w : α → ℕ} {μ : β → ℤ} {C : ℕ}
    (hw : ∀ i, 0 < w i) (hC : ∀ t, 0 < (C : ℤ) + μ t) {P : Ideal (Ambient k α β)} [hp : P.IsPrime]
    (ph : IsBihomogeneous (shiftedWeight C w μ) P) (hn : ¬ irrelevant k ≤ P) :
    let d := primeDimension k P - 1
    ∃ (l₀ : ℕ) (a : ℚ), (∀ l ≥ l₀, ∃ F, Represents (sliceSeries w μ C P l) F ∧ Leading d F a) ∧
      (primeDimension k (baseKernel P) < d → a = 0) ∧
      (primeDimension k (baseKernel P) = d → a = (genericProjRank k P : ℚ) * baseLeading w (baseKernel P) ∧ 0 < a) := by
  obtain ⟨l₀,h⟩ := Filter.eventually_atTop.mp (stable_projLeading hw hC hp ph hn)
  exact ⟨l₀,_,h,projLeading_eq_zero_of_base_lt hw hC hp ph hn,projLeading_eq_genericProjRank hw hC ph hn⟩

end Intrinsic

end

end OMA.S_arxiv_2608_17378.SegreSlice
