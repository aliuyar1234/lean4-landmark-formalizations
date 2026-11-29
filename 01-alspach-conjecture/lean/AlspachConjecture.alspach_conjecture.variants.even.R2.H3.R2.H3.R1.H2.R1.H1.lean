import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

theorem join_complement [Fintype V] [DecidableEq V] {m r : Multiset ℕ}
    (a : Realizes G m) (b : Realizes Gᶜ r) : Realizes (completeGraph V) (m + r) := by
  apply join (K := completeGraph V) le_top le_top _ a b
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    change u ≠ v at he
    exact and_iff_right he

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

def pairMatching {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts := Set.univ
  Adj x y := (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2
  adj_sub := by intro x y h he; subst y; exact h.2 rfl
  edge_vert := by simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem pairMatching_perfect {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1, !(q x).2), ?_, ?_⟩
  · change (q x).1 = _ ∧ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- EvenMatching -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem realizes_of_perfect_matching {n : ℕ} {a : Multiset ℕ}
    (J I : (completeGraph (Fin n)).Subgraph)
    (hJ : J.IsPerfectMatching) (hI : I.IsPerfectMatching)
    (cycles : Realizes (completeGraph (Fin n) \ J.spanningCoe) a) :
    Realizes (completeGraph (Fin n) \ I.spanningCoe) a := by
  obtain ⟨p, hp⟩ := BHP.matching_coordinates J hJ
  obtain ⟨q, hq⟩ := BHP.matching_coordinates I hI
  apply relabel _ cycles
  refine { toEquiv := p.symm.trans q, map_rel_iff' := ?_ }
  intro u v
  obtain ⟨u,rfl⟩ := p.surjective u
  obtain ⟨v,rfl⟩ := p.surjective v
  change (q (p.symm (p u)) ≠ q (p.symm (p v)) ∧ ¬ I.Adj (q (p.symm (p u))) (q (p.symm (p v)))) ↔
    (p u ≠ p v ∧ ¬ J.Adj _ _)
  simp only [p.symm_apply_apply, q.injective.ne_iff, p.injective.ne_iff, hp, hq]

end TwoHams
end

namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem change_decomposition_instances{f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
end BHP

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1.H1]
  intro n a J I hj hi ⟨C,h,len⟩
  obtain ⟨D,hd,sz⟩ := realizes_of_perfect_matching J I hj hi ⟨C,BHP.change_decomposition_instances h,len⟩
  exact ⟨D,BHP.change_decomposition_instances hd,sz⟩
