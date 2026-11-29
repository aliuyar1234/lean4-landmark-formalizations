import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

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

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

end TwoHams
end

/- MixedPrefix6 -/
section
namespace TwoHams.MixedTable

private def prefix6 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨6,8⟩]⟩
  | 9 => ⟨[⟨6,22,28⟩, ⟨8,23,31⟩, ⟨9,24,33⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,20,32⟩,
      ⟨13,17,30⟩, ⟨14,21,35⟩, ⟨16,18,34⟩],[],[⟨25,27⟩]⟩
  | 10 => ⟨[⟨6,24,30⟩, ⟨8,29,37⟩, ⟨9,22,31⟩, ⟨10,25,35⟩, ⟨11,21,32⟩, ⟨12,14,26⟩,
      ⟨13,23,36⟩, ⟨15,19,34⟩, ⟨16,17,33⟩, ⟨18,20,38⟩],[],[⟨27,28⟩]⟩
  | 11 => ⟨[⟨6,28,34⟩, ⟨8,29,37⟩, ⟨9,30,39⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,26,38⟩,
      ⟨13,27,40⟩, ⟨14,19,33⟩, ⟨15,21,36⟩, ⟨16,25,41⟩, ⟨17,18,35⟩],[],[⟨23,24⟩]⟩
  | 12 => ⟨[⟨6,29,35⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,32,42⟩, ⟨11,27,38⟩, ⟨12,22,34⟩,
      ⟨13,17,30⟩, ⟨14,25,39⟩, ⟨15,28,43⟩, ⟨16,20,36⟩, ⟨18,19,37⟩, ⟨21,23,44⟩],[],[⟨24,26⟩]⟩
  | 13 => ⟨[⟨6,34,40⟩, ⟨8,36,44⟩, ⟨9,20,29⟩, ⟨10,37,47⟩, ⟨11,24,35⟩, ⟨12,31,43⟩,
      ⟨13,26,39⟩, ⟨14,19,33⟩, ⟨15,27,42⟩, ⟨16,22,38⟩, ⟨17,28,45⟩, ⟨18,23,41⟩,
      ⟨21,25,46⟩],[],[⟨30,32⟩]⟩
  | 14 => ⟨[⟨6,28,34⟩, ⟨8,41,49⟩, ⟨9,39,48⟩, ⟨10,21,31⟩, ⟨11,35,46⟩, ⟨12,26,38⟩,
      ⟨13,29,42⟩, ⟨14,36,50⟩, ⟨15,30,45⟩, ⟨16,27,43⟩, ⟨17,23,40⟩, ⟨18,19,37⟩,
      ⟨20,24,44⟩, ⟨22,25,47⟩],[],[⟨32,33⟩]⟩
  | 15 => ⟨[⟨6,47,53⟩, ⟨8,26,34⟩, ⟨9,42,51⟩, ⟨10,33,43⟩, ⟨11,27,38⟩, ⟨12,32,44⟩,
      ⟨13,24,37⟩, ⟨14,21,35⟩, ⟨15,30,45⟩, ⟨16,36,52⟩, ⟨17,22,39⟩, ⟨18,28,46⟩,
      ⟨19,31,50⟩, ⟨20,29,49⟩, ⟨23,25,48⟩],[],[⟨40,41⟩]⟩
  | 16 => ⟨[⟨6,44,50⟩, ⟨8,35,43⟩, ⟨9,24,33⟩, ⟨10,38,48⟩, ⟨11,41,52⟩, ⟨12,30,42⟩,
      ⟨13,27,40⟩, ⟨14,39,53⟩, ⟨15,32,47⟩, ⟨16,20,36⟩, ⟨17,28,45⟩, ⟨18,19,37⟩,
      ⟨21,25,46⟩, ⟨22,34,56⟩, ⟨23,31,54⟩, ⟨26,29,55⟩],[],[⟨49,51⟩]⟩
  | 18 => ⟨[⟨6,56,62⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,49,59⟩, ⟨11,46,57⟩, ⟨12,30,42⟩,
      ⟨13,39,52⟩, ⟨14,47,61⟩, ⟨15,45,60⟩, ⟨16,37,53⟩, ⟨17,27,44⟩, ⟨18,25,43⟩,
      ⟨19,29,48⟩, ⟨20,38,58⟩, ⟨21,34,55⟩, ⟨22,32,54⟩, ⟨23,28,51⟩, ⟨24,26,50⟩],[],[⟨35,36⟩]⟩
  | 19 => ⟨[⟨6,27,33⟩, ⟨8,56,64⟩, ⟨9,39,48⟩, ⟨10,47,57⟩, ⟨11,40,51⟩, ⟨12,31,43⟩,
      ⟨13,50,63⟩, ⟨14,32,46⟩, ⟨15,37,52⟩, ⟨16,38,54⟩, ⟨17,45,62⟩, ⟨18,42,60⟩,
      ⟨19,34,53⟩, ⟨20,41,61⟩, ⟨21,44,65⟩, ⟨22,36,58⟩, ⟨23,26,49⟩, ⟨24,35,59⟩,
      ⟨25,30,55⟩],[],[⟨28,29⟩]⟩
  | 20 => ⟨[⟨6,37,43⟩, ⟨8,59,67⟩, ⟨9,36,45⟩, ⟨10,32,42⟩, ⟨11,30,41⟩, ⟨12,40,52⟩,
      ⟨13,51,64⟩, ⟨14,33,47⟩, ⟨15,53,68⟩, ⟨16,50,66⟩, ⟨17,46,63⟩, ⟨18,39,57⟩,
      ⟨19,29,48⟩, ⟨20,35,55⟩, ⟨21,44,65⟩, ⟨22,27,49⟩, ⟨23,38,61⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,28,54⟩],[],[⟨60,62⟩]⟩
  | 22 => ⟨[⟨6,44,50⟩, ⟨8,58,66⟩, ⟨9,30,39⟩, ⟨10,63,73⟩, ⟨11,57,68⟩, ⟨12,29,41⟩,
      ⟨13,33,46⟩, ⟨14,51,65⟩, ⟨15,49,64⟩, ⟨16,38,54⟩, ⟨17,43,60⟩, ⟨18,52,70⟩,
      ⟨19,37,56⟩, ⟨20,42,62⟩, ⟨21,53,74⟩, ⟨22,47,69⟩, ⟨23,32,55⟩, ⟨24,48,72⟩,
      ⟨25,36,61⟩, ⟨26,45,71⟩, ⟨27,40,67⟩, ⟨28,31,59⟩],[],[⟨34,35⟩]⟩
  | 23 => ⟨[⟨6,41,47⟩, ⟨8,68,76⟩, ⟨9,66,75⟩, ⟨10,67,77⟩, ⟨11,38,49⟩, ⟨12,60,72⟩,
      ⟨13,57,70⟩, ⟨14,36,50⟩, ⟨15,37,52⟩, ⟨16,35,51⟩, ⟨17,45,62⟩, ⟨18,46,64⟩,
      ⟨19,55,74⟩, ⟨20,53,73⟩, ⟨21,48,69⟩, ⟨22,32,54⟩, ⟨23,40,63⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,39,65⟩, ⟨27,44,71⟩, ⟨28,33,61⟩, ⟨29,30,59⟩],[],[⟨42,43⟩]⟩
  | 24 => ⟨[⟨6,45,51⟩, ⟨8,63,71⟩, ⟨9,33,42⟩, ⟨10,65,75⟩, ⟨11,69,80⟩, ⟨12,56,68⟩,
      ⟨13,34,47⟩, ⟨14,46,60⟩, ⟨15,37,52⟩, ⟨16,39,55⟩, ⟨17,31,48⟩, ⟨18,41,59⟩,
      ⟨19,43,62⟩, ⟨20,53,73⟩, ⟨21,58,79⟩, ⟨22,50,72⟩, ⟨23,38,61⟩, ⟨24,54,78⟩,
      ⟨25,32,57⟩, ⟨26,44,70⟩, ⟨27,40,67⟩, ⟨28,49,77⟩, ⟨29,35,64⟩, ⟨30,36,66⟩],[],[⟨74,76⟩]⟩
  | 26 => ⟨[⟨6,80,86⟩, ⟨8,71,79⟩, ⟨9,73,82⟩, ⟨10,37,47⟩, ⟨11,43,54⟩, ⟨12,51,63⟩,
      ⟨13,33,46⟩, ⟨14,38,52⟩, ⟨15,69,84⟩, ⟨16,48,64⟩, ⟨17,49,66⟩, ⟨18,57,75⟩,
      ⟨19,58,77⟩, ⟨20,56,76⟩, ⟨21,62,83⟩, ⟨22,59,81⟩, ⟨23,55,78⟩, ⟨24,50,74⟩,
      ⟨25,36,61⟩, ⟨26,34,60⟩, ⟨27,40,67⟩, ⟨28,42,70⟩, ⟨29,39,68⟩, ⟨30,35,65⟩,
      ⟨31,41,72⟩, ⟨32,53,85⟩],[],[⟨44,45⟩]⟩
  | 27 => ⟨[⟨6,36,42⟩, ⟨8,44,52⟩, ⟨9,34,43⟩, ⟨10,76,86⟩, ⟨11,46,57⟩, ⟨12,37,49⟩,
      ⟨13,56,69⟩, ⟨14,53,67⟩, ⟨15,66,81⟩, ⟨16,58,74⟩, ⟨17,70,87⟩, ⟨18,54,72⟩,
      ⟨19,65,84⟩, ⟨20,59,79⟩, ⟨21,41,62⟩, ⟨22,63,85⟩, ⟨23,60,83⟩, ⟨24,64,88⟩,
      ⟨25,50,75⟩, ⟨26,47,73⟩, ⟨27,55,82⟩, ⟨28,61,89⟩, ⟨29,51,80⟩, ⟨30,48,78⟩,
      ⟨31,40,71⟩, ⟨32,45,77⟩, ⟨33,35,68⟩],[],[⟨38,39⟩]⟩
  | 28 => ⟨[⟨6,38,44⟩, ⟨8,45,53⟩, ⟨9,81,90⟩, ⟨10,79,89⟩, ⟨11,39,50⟩, ⟨12,63,75⟩,
      ⟨13,69,82⟩, ⟨14,70,84⟩, ⟨15,65,80⟩, ⟨16,41,57⟩, ⟨17,35,52⟩, ⟨18,36,54⟩,
      ⟨19,67,86⟩, ⟨20,40,60⟩, ⟨21,37,58⟩, ⟨22,56,78⟩, ⟨23,48,71⟩, ⟨24,59,83⟩,
      ⟨25,47,72⟩, ⟨26,61,87⟩, ⟨27,49,76⟩, ⟨28,64,92⟩, ⟨29,62,91⟩, ⟨30,43,73⟩,
      ⟨31,46,77⟩, ⟨32,42,74⟩, ⟨33,55,88⟩, ⟨34,51,85⟩],[],[⟨66,68⟩]⟩
  | 30 => ⟨[⟨6,90,96⟩, ⟨8,41,49⟩, ⟨9,55,64⟩, ⟨10,43,53⟩, ⟨11,78,89⟩, ⟨12,80,92⟩,
      ⟨13,48,61⟩, ⟨14,42,56⟩, ⟨15,58,73⟩, ⟨16,63,79⟩, ⟨17,77,94⟩, ⟨18,69,87⟩,
      ⟨19,57,76⟩, ⟨20,54,74⟩, ⟨21,70,91⟩, ⟨22,37,59⟩, ⟨23,72,95⟩, ⟨24,44,68⟩,
      ⟨25,60,85⟩, ⟨26,62,88⟩, ⟨27,39,66⟩, ⟨28,65,93⟩, ⟨29,38,67⟩, ⟨30,45,75⟩,
      ⟨31,40,71⟩, ⟨32,50,82⟩, ⟨33,51,84⟩, ⟨34,52,86⟩, ⟨35,46,81⟩, ⟨36,47,83⟩],[],[⟨97,98⟩]⟩
  | 31 => ⟨[⟨6,91,97⟩, ⟨8,48,56⟩, ⟨9,92,101⟩, ⟨10,44,54⟩, ⟨11,40,51⟩, ⟨12,47,59⟩,
      ⟨13,87,100⟩, ⟨14,50,64⟩, ⟨15,38,53⟩, ⟨16,65,81⟩, ⟨17,79,96⟩, ⟨18,71,89⟩,
      ⟨19,55,74⟩, ⟨20,68,88⟩, ⟨21,73,94⟩, ⟨22,76,98⟩, ⟨23,61,84⟩, ⟨24,42,66⟩,
      ⟨25,60,85⟩, ⟨26,49,75⟩, ⟨27,72,99⟩, ⟨28,39,67⟩, ⟨29,57,86⟩, ⟨30,63,93⟩,
      ⟨31,52,83⟩, ⟨32,58,90⟩, ⟨33,62,95⟩, ⟨34,46,80⟩, ⟨35,43,78⟩, ⟨36,41,77⟩,
      ⟨37,45,82⟩],[],[⟨69,70⟩]⟩
  | 32 => ⟨[⟨6,48,54⟩, ⟨8,42,50⟩, ⟨9,87,96⟩, ⟨10,43,53⟩, ⟨11,75,86⟩, ⟨12,39,51⟩,
      ⟨13,82,95⟩, ⟨14,66,80⟩, ⟨15,64,79⟩, ⟨16,41,57⟩, ⟨17,45,62⟩, ⟨18,63,81⟩,
      ⟨19,49,68⟩, ⟨20,83,103⟩, ⟨21,44,65⟩, ⟨22,69,91⟩, ⟨23,70,93⟩, ⟨24,60,84⟩,
      ⟨25,72,97⟩, ⟨26,73,99⟩, ⟨27,61,88⟩, ⟨28,74,102⟩, ⟨29,56,85⟩, ⟨30,47,77⟩,
      ⟨31,58,89⟩, ⟨32,46,78⟩, ⟨33,71,104⟩, ⟨34,67,101⟩, ⟨35,59,94⟩, ⟨36,40,76⟩,
      ⟨37,55,92⟩, ⟨38,52,90⟩],[],[⟨98,100⟩]⟩
  | 34 => ⟨[⟨6,104,110⟩, ⟨8,101,109⟩, ⟨9,91,100⟩, ⟨10,97,107⟩, ⟨11,51,62⟩, ⟨12,53,65⟩,
      ⟨13,90,103⟩, ⟨14,88,102⟩, ⟨15,43,58⟩, ⟨16,66,82⟩, ⟨17,79,96⟩, ⟨18,77,95⟩,
      ⟨19,55,74⟩, ⟨20,85,105⟩, ⟨21,50,71⟩, ⟨22,59,81⟩, ⟨23,41,64⟩, ⟨24,63,87⟩,
      ⟨25,67,92⟩, ⟨26,68,94⟩, ⟨27,49,76⟩, ⟨28,70,98⟩, ⟨29,44,73⟩, ⟨30,45,75⟩,
      ⟨31,52,83⟩, ⟨32,48,80⟩, ⟨33,60,93⟩, ⟨34,72,106⟩, ⟨35,54,89⟩, ⟨36,42,78⟩,
      ⟨37,47,84⟩, ⟨38,61,99⟩, ⟨39,69,108⟩, ⟨40,46,86⟩],[],[⟨56,57⟩]⟩
  | 35 => ⟨[⟨6,56,62⟩, ⟨8,44,52⟩, ⟨9,102,111⟩, ⟨10,84,94⟩, ⟨11,97,108⟩, ⟨12,101,113⟩,
      ⟨13,93,106⟩, ⟨14,91,105⟩, ⟨15,88,103⟩, ⟨16,64,80⟩, ⟨17,50,67⟩, ⟨18,55,73⟩,
      ⟨19,47,66⟩, ⟨20,49,69⟩, ⟨21,57,78⟩, ⟨22,77,99⟩, ⟨23,53,76⟩, ⟨24,83,107⟩,
      ⟨25,87,112⟩, ⟨26,42,68⟩, ⟨27,45,72⟩, ⟨28,82,110⟩, ⟨29,61,90⟩, ⟨30,59,89⟩,
      ⟨31,65,96⟩, ⟨32,60,92⟩, ⟨33,71,104⟩, ⟨34,51,85⟩, ⟨35,46,81⟩, ⟨36,43,79⟩,
      ⟨37,63,100⟩, ⟨38,48,86⟩, ⟨39,70,109⟩, ⟨40,58,98⟩, ⟨41,54,95⟩],[],[⟨74,75⟩]⟩
  | 36 => ⟨[⟨6,110,116⟩, ⟨8,107,115⟩, ⟨9,44,53⟩, ⟨10,101,111⟩, ⟨11,50,61⟩, ⟨12,94,106⟩,
      ⟨13,60,73⟩, ⟨14,78,92⟩, ⟨15,83,98⟩, ⟨16,75,91⟩, ⟨17,86,103⟩, ⟨18,84,102⟩,
      ⟨19,51,70⟩, ⟨20,46,66⟩, ⟨21,43,64⟩, ⟨22,59,81⟩, ⟨23,45,68⟩, ⟨24,76,100⟩,
      ⟨25,87,112⟩, ⟨26,79,105⟩, ⟨27,47,74⟩, ⟨28,71,99⟩, ⟨29,85,114⟩, ⟨30,58,88⟩,
      ⟨31,49,80⟩, ⟨32,72,104⟩, ⟨33,57,90⟩, ⟨34,48,82⟩, ⟨35,62,97⟩, ⟨36,77,113⟩,
      ⟨37,52,89⟩, ⟨38,55,93⟩, ⟨39,69,108⟩, ⟨40,56,96⟩, ⟨41,54,95⟩, ⟨42,67,109⟩],[],[⟨63,65⟩]⟩
  | 38 => ⟨[⟨6,63,69⟩, ⟨8,100,108⟩, ⟨9,111,120⟩, ⟨10,109,119⟩, ⟨11,107,118⟩, ⟨12,105,117⟩,
      ⟨13,102,115⟩, ⟨14,54,68⟩, ⟨15,97,112⟩, ⟨16,94,110⟩, ⟨17,62,79⟩, ⟨18,88,106⟩,
      ⟨19,55,74⟩, ⟨20,56,76⟩, ⟨21,92,113⟩, ⟨22,60,82⟩, ⟨23,93,116⟩, ⟨24,66,90⟩,
      ⟨25,52,77⟩, ⟨26,45,71⟩, ⟨27,58,85⟩, ⟨28,86,114⟩, ⟨29,46,75⟩, ⟨30,53,83⟩,
      ⟨31,67,98⟩, ⟨32,49,81⟩, ⟨33,51,84⟩, ⟨34,70,104⟩, ⟨35,64,99⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,57,95⟩, ⟨39,50,89⟩, ⟨40,47,87⟩, ⟨41,80,121⟩, ⟨42,61,103⟩,
      ⟨43,48,91⟩, ⟨44,78,122⟩],[],[⟨72,73⟩]⟩
  | 39 => ⟨[⟨6,60,66⟩, ⟨8,116,124⟩, ⟨9,114,123⟩, ⟨10,112,122⟩, ⟨11,61,72⟩, ⟨12,108,120⟩,
      ⟨13,63,76⟩, ⟨14,97,111⟩, ⟨15,100,115⟩, ⟨16,94,110⟩, ⟨17,53,70⟩, ⟨18,80,98⟩,
      ⟨19,49,68⟩, ⟨20,57,77⟩, ⟨21,83,104⟩, ⟨22,99,121⟩, ⟨23,69,92⟩, ⟨24,64,88⟩,
      ⟨25,46,71⟩, ⟨26,48,74⟩, ⟨27,55,82⟩, ⟨28,85,113⟩, ⟨29,73,102⟩, ⟨30,87,117⟩,
      ⟨31,62,93⟩, ⟨32,54,86⟩, ⟨33,51,84⟩, ⟨34,75,109⟩, ⟨35,56,91⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,67,105⟩, ⟨39,79,118⟩, ⟨40,50,90⟩, ⟨41,78,119⟩, ⟨42,47,89⟩,
      ⟨43,52,95⟩, ⟨44,81,125⟩, ⟨45,58,103⟩],[],[⟨106,107⟩]⟩
  | 40 => ⟨[⟨6,70,76⟩, ⟨8,103,111⟩, ⟨9,112,121⟩, ⟨10,67,77⟩, ⟨11,58,69⟩, ⟨12,107,119⟩,
      ⟨13,105,118⟩, ⟨14,106,120⟩, ⟨15,108,123⟩, ⟨16,100,116⟩, ⟨17,56,73⟩, ⟨18,96,114⟩,
      ⟨19,75,94⟩, ⟨20,89,109⟩, ⟨21,47,68⟩, ⟨22,63,85⟩, ⟨23,51,74⟩, ⟨24,48,72⟩,
      ⟨25,54,79⟩, ⟨26,65,91⟩, ⟨27,95,122⟩, ⟨28,50,78⟩, ⟨29,86,115⟩, ⟨30,62,92⟩,
      ⟨31,71,102⟩, ⟨32,49,81⟩, ⟨33,80,113⟩, ⟨34,90,124⟩, ⟨35,82,117⟩, ⟨36,61,97⟩,
      ⟨37,88,125⟩, ⟨38,66,104⟩, ⟨39,60,99⟩, ⟨40,87,127⟩, ⟨41,52,93⟩, ⟨42,59,101⟩,
      ⟨43,83,126⟩, ⟨44,84,128⟩, ⟨45,53,98⟩, ⟨46,64,110⟩],[],[⟨55,57⟩]⟩
  | 42 => ⟨[⟨6,74,80⟩, ⟨8,119,127⟩, ⟨9,55,64⟩, ⟨10,123,133⟩, ⟨11,120,131⟩, ⟨12,88,100⟩,
      ⟨13,117,130⟩, ⟨14,112,126⟩, ⟨15,109,124⟩, ⟨16,106,122⟩, ⟨17,84,101⟩, ⟨18,53,71⟩,
      ⟨19,58,77⟩, ⟨20,95,115⟩, ⟨21,52,73⟩, ⟨22,69,91⟩, ⟨23,63,86⟩, ⟨24,65,89⟩,
      ⟨25,107,132⟩, ⟨26,103,129⟩, ⟨27,70,97⟩, ⟨28,85,113⟩, ⟨29,105,134⟩, ⟨30,51,81⟩,
      ⟨31,61,92⟩, ⟨32,82,114⟩, ⟨33,57,90⟩, ⟨34,76,110⟩, ⟨35,83,118⟩, ⟨36,60,96⟩,
      ⟨37,79,116⟩, ⟨38,56,94⟩, ⟨39,72,111⟩, ⟨40,68,108⟩, ⟨41,87,128⟩, ⟨42,62,104⟩,
      ⟨43,59,102⟩, ⟨44,49,93⟩, ⟨45,54,99⟩, ⟨46,75,121⟩, ⟨47,78,125⟩, ⟨48,50,98⟩],[],[⟨66,67⟩]⟩
  | 43 => ⟨[⟨6,116,122⟩, ⟨8,69,77⟩, ⟨9,120,129⟩, ⟨10,70,80⟩, ⟨11,124,135⟩, ⟨12,109,121⟩,
      ⟨13,119,132⟩, ⟨14,114,128⟩, ⟨15,118,133⟩, ⟨16,110,126⟩, ⟨17,117,134⟩, ⟨18,90,108⟩,
      ⟨19,112,131⟩, ⟨20,91,111⟩, ⟨21,54,75⟩, ⟨22,63,85⟩, ⟨23,66,89⟩, ⟨24,71,95⟩,
      ⟨25,58,83⟩, ⟨26,76,102⟩, ⟨27,55,82⟩, ⟨28,50,78⟩, ⟨29,64,93⟩, ⟨30,100,130⟩,
      ⟨31,84,115⟩, ⟨32,81,113⟩, ⟨33,65,98⟩, ⟨34,60,94⟩, ⟨35,51,86⟩, ⟨36,52,88⟩,
      ⟨37,68,105⟩, ⟨38,59,97⟩, ⟨39,67,106⟩, ⟨40,87,127⟩, ⟨41,96,137⟩, ⟨42,57,99⟩,
      ⟨43,61,104⟩, ⟨44,92,136⟩, ⟨45,62,107⟩, ⟨46,79,125⟩, ⟨47,56,103⟩, ⟨48,53,101⟩,
      ⟨49,74,123⟩],[],[⟨72,73⟩]⟩
  | 44 => ⟨[⟨6,66,72⟩, ⟨8,56,64⟩, ⟨9,129,138⟩, ⟨10,53,63⟩, ⟨11,68,79⟩, ⟨12,123,135⟩,
      ⟨13,84,97⟩, ⟨14,98,112⟩, ⟨15,118,133⟩, ⟨16,57,73⟩, ⟨17,59,76⟩, ⟨18,106,124⟩,
      ⟨19,103,122⟩, ⟨20,101,121⟩, ⟨21,110,131⟩, ⟨22,95,117⟩, ⟨23,113,136⟩, ⟨24,116,140⟩,
      ⟨25,109,134⟩, ⟨26,74,100⟩, ⟨27,51,78⟩, ⟨28,52,80⟩, ⟨29,82,111⟩, ⟨30,60,90⟩,
      ⟨31,58,89⟩, ⟨32,83,115⟩, ⟨33,87,120⟩, ⟨34,91,125⟩, ⟨35,69,104⟩, ⟨36,92,128⟩,
      ⟨37,65,102⟩, ⟨38,61,99⟩, ⟨39,88,127⟩, ⟨40,86,126⟩, ⟨41,67,108⟩, ⟨42,54,96⟩,
      ⟨43,94,137⟩, ⟨44,70,114⟩, ⟨45,62,107⟩, ⟨46,93,139⟩, ⟨47,85,132⟩, ⟨48,71,119⟩,
      ⟨49,81,130⟩, ⟨50,55,105⟩],[],[⟨75,77⟩]⟩
  | 46 => ⟨[⟨6,64,70⟩, ⟨8,127,135⟩, ⟨9,122,131⟩, ⟨10,134,144⟩, ⟨11,79,90⟩, ⟨12,54,66⟩,
      ⟨13,63,76⟩, ⟨14,83,97⟩, ⟨15,58,73⟩, ⟨16,126,142⟩, ⟨17,124,141⟩, ⟨18,53,71⟩,
      ⟨19,59,78⟩, ⟨20,100,120⟩, ⟨21,112,133⟩, ⟨22,69,91⟩, ⟨23,84,107⟩, ⟨24,57,81⟩,
      ⟨25,77,102⟩, ⟨26,104,130⟩, ⟨27,65,92⟩, ⟨28,110,138⟩, ⟨29,86,115⟩, ⟨30,55,85⟩,
      ⟨31,98,129⟩, ⟨32,93,125⟩, ⟨33,99,132⟩, ⟨34,106,140⟩, ⟨35,108,143⟩, ⟨36,80,116⟩,
      ⟨37,74,111⟩, ⟨38,67,105⟩, ⟨39,82,121⟩, ⟨40,56,96⟩, ⟨41,87,128⟩, ⟨42,94,136⟩,
      ⟨43,60,103⟩, ⟨44,101,145⟩, ⟨45,72,117⟩, ⟨46,68,114⟩, ⟨47,62,109⟩, ⟨48,75,123⟩,
      ⟨49,88,137⟩, ⟨50,89,139⟩, ⟨51,95,146⟩, ⟨52,61,113⟩],[],[⟨118,119⟩]⟩
  | 47 => ⟨[⟨6,68,74⟩, ⟨8,99,107⟩, ⟨9,113,122⟩, ⟨10,88,98⟩, ⟨11,134,145⟩, ⟨12,132,144⟩,
      ⟨13,129,142⟩, ⟨14,127,141⟩, ⟨15,124,139⟩, ⟨16,121,137⟩, ⟨17,61,78⟩, ⟨18,130,148⟩,
      ⟨19,112,131⟩, ⟨20,82,102⟩, ⟨21,73,94⟩, ⟨22,67,89⟩, ⟨23,105,128⟩, ⟨24,62,86⟩,
      ⟨25,111,136⟩, ⟨26,65,91⟩, ⟨27,77,104⟩, ⟨28,55,83⟩, ⟨29,118,147⟩, ⟨30,103,133⟩,
      ⟨31,54,85⟩, ⟨32,84,116⟩, ⟨33,59,92⟩, ⟨34,56,90⟩, ⟨35,100,135⟩, ⟨36,57,93⟩,
      ⟨37,106,143⟩, ⟨38,70,108⟩, ⟨39,71,110⟩, ⟨40,79,119⟩, ⟨41,60,101⟩, ⟨42,72,114⟩,
      ⟨43,95,138⟩, ⟨44,81,125⟩, ⟨45,75,120⟩, ⟨46,80,126⟩, ⟨47,76,123⟩, ⟨48,69,117⟩,
      ⟨49,66,115⟩, ⟨50,96,146⟩, ⟨51,58,109⟩, ⟨52,97,149⟩, ⟨53,87,140⟩],[],[⟨63,64⟩]⟩
  | 48 => ⟨[⟨6,74,80⟩, ⟨8,73,81⟩, ⟨9,125,134⟩, ⟨10,139,149⟩, ⟨11,137,148⟩, ⟨12,135,147⟩,
      ⟨13,132,145⟩, ⟨14,130,144⟩, ⟨15,127,142⟩, ⟨16,124,140⟩, ⟨17,121,138⟩, ⟨18,118,136⟩,
      ⟨19,85,104⟩, ⟨20,103,123⟩, ⟨21,79,100⟩, ⟨22,90,112⟩, ⟨23,86,109⟩, ⟨24,102,126⟩,
      ⟨25,64,89⟩, ⟨26,56,82⟩, ⟨27,57,84⟩, ⟨28,55,83⟩, ⟨29,58,87⟩, ⟨30,113,143⟩,
      ⟨31,97,128⟩, ⟨32,60,92⟩, ⟨33,75,108⟩, ⟨34,62,96⟩, ⟨35,94,129⟩, ⟨36,63,99⟩,
      ⟨37,78,115⟩, ⟨38,72,110⟩, ⟨39,67,106⟩, ⟨40,91,131⟩, ⟨41,76,117⟩, ⟨42,59,101⟩,
      ⟨43,77,120⟩, ⟨44,107,151⟩, ⟨45,88,133⟩, ⟨46,65,111⟩, ⟨47,105,152⟩, ⟨48,93,141⟩,
      ⟨49,70,119⟩, ⟨50,66,116⟩, ⟨51,95,146⟩, ⟨52,98,150⟩, ⟨53,61,114⟩, ⟨54,68,122⟩],[],[⟨69,71⟩]⟩
  | 50 => ⟨[⟨6,76,82⟩, ⟨8,67,75⟩, ⟨9,65,74⟩, ⟨10,147,157⟩, ⟨11,68,79⟩, ⟨12,71,83⟩,
      ⟨13,145,158⟩, ⟨14,118,132⟩, ⟨15,108,123⟩, ⟨16,109,125⟩, ⟨17,110,127⟩, ⟨18,136,154⟩,
      ⟨19,124,143⟩, ⟨20,133,153⟩, ⟨21,73,94⟩, ⟨22,128,150⟩, ⟨23,126,149⟩, ⟨24,66,90⟩,
      ⟨25,87,112⟩, ⟨26,120,146⟩, ⟨27,64,91⟩, ⟨28,60,88⟩, ⟨29,86,115⟩, ⟨30,70,100⟩,
      ⟨31,61,92⟩, ⟨32,97,129⟩, ⟨33,122,155⟩, ⟨34,117,151⟩, ⟨35,121,156⟩, ⟨36,101,137⟩,
      ⟨37,102,139⟩, ⟨38,104,142⟩, ⟨39,77,116⟩, ⟨40,95,135⟩, ⟨41,103,144⟩, ⟨42,96,138⟩,
      ⟨43,98,141⟩, ⟨44,63,107⟩, ⟨45,69,114⟩, ⟨46,59,105⟩, ⟨47,72,119⟩, ⟨48,58,106⟩,
      ⟨49,62,111⟩, ⟨50,81,131⟩, ⟨51,89,140⟩, ⟨52,78,130⟩, ⟨53,99,152⟩, ⟨54,80,134⟩,
      ⟨55,93,148⟩, ⟨56,57,113⟩],[],[⟨84,85⟩]⟩
  | 51 => ⟨[⟨6,142,148⟩, ⟨8,85,93⟩, ⟨9,82,91⟩, ⟨10,124,134⟩, ⟨11,59,70⟩, ⟨12,77,89⟩,
      ⟨13,63,76⟩, ⟨14,67,81⟩, ⟨15,95,110⟩, ⟨16,133,149⟩, ⟨17,136,153⟩, ⟨18,79,97⟩,
      ⟨19,135,154⟩, ⟨20,119,139⟩, ⟨21,137,158⟩, ⟨22,129,151⟩, ⟨23,127,150⟩, ⟨24,78,102⟩,
      ⟨25,69,94⟩, ⟨26,60,86⟩, ⟨27,90,117⟩, ⟨28,113,141⟩, ⟨29,118,147⟩, ⟨30,101,131⟩,
      ⟨31,74,105⟩, ⟨32,123,155⟩, ⟨33,107,140⟩, ⟨34,122,156⟩, ⟨35,64,99⟩, ⟨36,68,104⟩,
      ⟨37,109,146⟩, ⟨38,58,96⟩, ⟨39,61,100⟩, ⟨40,66,106⟩, ⟨41,84,125⟩, ⟨42,73,115⟩,
      ⟨43,83,126⟩, ⟨44,72,116⟩, ⟨45,87,132⟩, ⟨46,111,157⟩, ⟨47,112,159⟩, ⟨48,80,128⟩,
      ⟨49,71,120⟩, ⟨50,88,138⟩, ⟨51,92,143⟩, ⟨52,62,114⟩, ⟨53,108,161⟩, ⟨54,98,152⟩,
      ⟨55,75,130⟩, ⟨56,65,121⟩, ⟨57,103,160⟩],[],[⟨144,145⟩]⟩
  | 52 => ⟨[⟨6,96,102⟩, ⟨8,70,78⟩, ⟨9,65,74⟩, ⟨10,139,149⟩, ⟨11,143,154⟩, ⟨12,61,73⟩,
      ⟨13,137,150⟩, ⟨14,130,144⟩, ⟨15,141,156⟩, ⟨16,101,117⟩, ⟨17,146,163⟩, ⟨18,68,86⟩,
      ⟨19,66,85⟩, ⟨20,95,115⟩, ⟨21,72,93⟩, ⟨22,131,153⟩, ⟨23,100,123⟩, ⟨24,83,107⟩,
      ⟨25,64,89⟩, ⟨26,125,151⟩, ⟨27,97,124⟩, ⟨28,59,87⟩, ⟨29,113,142⟩, ⟨30,60,90⟩,
      ⟨31,79,110⟩, ⟨32,94,126⟩, ⟨33,103,136⟩, ⟨34,127,161⟩, ⟨35,98,133⟩, ⟨36,104,140⟩,
      ⟨37,71,108⟩, ⟨38,119,157⟩, ⟨39,121,160⟩, ⟨40,118,158⟩, ⟨41,111,152⟩, ⟨42,120,162⟩,
      ⟨43,116,159⟩, ⟨44,62,106⟩, ⟨45,69,114⟩, ⟨46,63,109⟩, ⟨47,88,135⟩, ⟨48,84,132⟩,
      ⟨49,99,148⟩, ⟨50,105,155⟩, ⟨51,77,128⟩, ⟨52,112,164⟩, ⟨53,92,145⟩, ⟨54,75,129⟩,
      ⟨55,67,122⟩, ⟨56,91,147⟩, ⟨57,81,138⟩, ⟨58,76,134⟩],[],[⟨80,82⟩]⟩
  | 54 => ⟨[⟨6,86,92⟩, ⟨8,68,76⟩, ⟨9,88,97⟩, ⟨10,63,73⟩, ⟨11,142,153⟩, ⟨12,77,89⟩,
      ⟨13,87,100⟩, ⟨14,91,105⟩, ⟨15,78,93⟩, ⟨16,94,110⟩, ⟨17,85,102⟩, ⟨18,150,168⟩,
      ⟨19,145,164⟩, ⟨20,138,158⟩, ⟨21,148,169⟩, ⟨22,140,162⟩, ⟨23,123,146⟩, ⟨24,83,107⟩,
      ⟨25,109,134⟩, ⟨26,70,96⟩, ⟨27,143,170⟩, ⟨28,129,157⟩, ⟨29,137,166⟩, ⟨30,135,165⟩,
      ⟨31,136,167⟩, ⟨32,122,154⟩, ⟨33,108,141⟩, ⟨34,117,151⟩, ⟨35,95,130⟩, ⟨36,84,120⟩,
      ⟨37,75,112⟩, ⟨38,125,163⟩, ⟨39,72,111⟩, ⟨40,119,159⟩, ⟨41,106,147⟩, ⟨42,62,104⟩,
      ⟨43,90,133⟩, ⟨44,71,115⟩, ⟨45,99,144⟩, ⟨46,82,128⟩, ⟨47,67,114⟩, ⟨48,113,161⟩,
      ⟨49,103,152⟩, ⟨50,81,131⟩, ⟨51,98,149⟩, ⟨52,80,132⟩, ⟨53,74,127⟩, ⟨54,64,118⟩,
      ⟨55,61,116⟩, ⟨56,65,121⟩, ⟨57,69,126⟩, ⟨58,66,124⟩, ⟨59,101,160⟩, ⟨60,79,139⟩],[],[⟨155,156⟩]⟩
  | 55 => ⟨[⟨6,79,85⟩, ⟨8,65,73⟩, ⟨9,63,72⟩, ⟨10,135,145⟩, ⟨11,142,153⟩, ⟨12,160,172⟩,
      ⟨13,157,170⟩, ⟨14,70,84⟩, ⟨15,158,173⟩, ⟨16,155,171⟩, ⟨17,124,141⟩, ⟨18,97,115⟩,
      ⟨19,69,88⟩, ⟨20,80,100⟩, ⟨21,77,98⟩, ⟨22,71,93⟩, ⟨23,106,129⟩, ⟨24,130,154⟩,
      ⟨25,91,116⟩, ⟨26,139,165⟩, ⟨27,90,117⟩, ⟨28,118,146⟩, ⟨29,114,143⟩, ⟨30,121,151⟩,
      ⟨31,89,120⟩, ⟨32,127,159⟩, ⟨33,78,111⟩, ⟨34,133,167⟩, ⟨35,126,161⟩, ⟨36,68,104⟩,
      ⟨37,76,113⟩, ⟨38,64,102⟩, ⟨39,99,138⟩, ⟨40,96,136⟩, ⟨41,128,169⟩, ⟨42,66,108⟩,
      ⟨43,101,144⟩, ⟨44,105,149⟩, ⟨45,62,107⟩, ⟨46,86,132⟩, ⟨47,119,166⟩, ⟨48,75,123⟩,
      ⟨49,82,131⟩, ⟨50,87,137⟩, ⟨51,74,125⟩, ⟨52,112,164⟩, ⟨53,81,134⟩, ⟨54,109,163⟩,
      ⟨55,67,122⟩, ⟨56,94,150⟩, ⟨57,83,140⟩, ⟨58,110,168⟩, ⟨59,103,162⟩, ⟨60,92,152⟩,
      ⟨61,95,156⟩],[],[⟨147,148⟩]⟩
  | 56 => ⟨[⟨6,159,165⟩, ⟨8,161,169⟩, ⟨9,88,97⟩, ⟨10,68,78⟩, ⟨11,156,167⟩, ⟨12,92,104⟩,
      ⟨13,140,153⟩, ⟨14,129,143⟩, ⟨15,139,154⟩, ⟨16,148,164⟩, ⟨17,158,175⟩, ⟨18,87,105⟩,
      ⟨19,70,89⟩, ⟨20,63,83⟩, ⟨21,134,155⟩, ⟨22,73,95⟩, ⟨23,145,168⟩, ⟨24,128,152⟩,
      ⟨25,77,102⟩, ⟨26,64,90⟩, ⟨27,149,176⟩, ⟨28,144,172⟩, ⟨29,69,98⟩, ⟨30,96,126⟩,
      ⟨31,86,117⟩, ⟨32,67,99⟩, ⟨33,80,113⟩, ⟨34,107,141⟩, ⟨35,81,116⟩, ⟨36,115,151⟩,
      ⟨37,85,122⟩, ⟨38,100,138⟩, ⟨39,103,142⟩, ⟨40,106,146⟩, ⟨41,79,120⟩, ⟨42,118,160⟩,
      ⟨43,130,173⟩, ⟨44,91,135⟩, ⟨45,65,110⟩, ⟨46,124,170⟩, ⟨47,76,123⟩, ⟨48,114,162⟩,
      ⟨49,82,131⟩, ⟨50,121,171⟩, ⟨51,112,163⟩, ⟨52,84,136⟩, ⟨53,94,147⟩, ⟨54,71,125⟩,
      ⟨55,119,174⟩, ⟨56,101,157⟩, ⟨57,93,150⟩, ⟨58,108,166⟩, ⟨59,74,133⟩, ⟨60,72,132⟩,
      ⟨61,66,127⟩, ⟨62,75,137⟩],[],[⟨109,111⟩]⟩
  | 58 => ⟨[⟨6,78,84⟩, ⟨8,174,182⟩, ⟨9,83,92⟩, ⟨10,69,79⟩, ⟨11,86,97⟩, ⟨12,106,118⟩,
      ⟨13,113,126⟩, ⟨14,68,82⟩, ⟨15,72,87⟩, ⟨16,156,172⟩, ⟨17,151,168⟩, ⟨18,112,130⟩,
      ⟨19,145,164⟩, ⟨20,155,175⟩, ⟨21,140,161⟩, ⟨22,149,171⟩, ⟨23,135,158⟩, ⟨24,80,104⟩,
      ⟨25,141,166⟩, ⟨26,143,169⟩, ⟨27,90,117⟩, ⟨28,110,138⟩, ⟨29,91,120⟩, ⟨30,150,180⟩,
      ⟨31,71,102⟩, ⟨32,77,109⟩, ⟨33,144,177⟩, ⟨34,65,99⟩, ⟨35,124,159⟩, ⟨36,85,121⟩,
      ⟨37,142,179⟩, ⟨38,70,108⟩, ⟨39,137,176⟩, ⟨40,96,136⟩, ⟨41,129,170⟩, ⟨42,81,123⟩,
      ⟨43,88,131⟩, ⟨44,95,139⟩, ⟨45,89,134⟩, ⟨46,76,122⟩, ⟨47,101,148⟩, ⟨48,133,181⟩,
      ⟨49,103,152⟩, ⟨50,115,165⟩, ⟨51,74,125⟩, ⟨52,75,127⟩, ⟨53,66,119⟩, ⟨54,100,154⟩,
      ⟨55,107,162⟩, ⟨56,111,167⟩, ⟨57,116,173⟩, ⟨58,105,163⟩, ⟨59,73,132⟩, ⟨60,93,153⟩,
      ⟨61,67,128⟩, ⟨62,98,160⟩, ⟨63,94,157⟩, ⟨64,114,178⟩],[],[⟨146,147⟩]⟩
  | 59 => ⟨[⟨6,172,178⟩, ⟨8,73,81⟩, ⟨9,176,185⟩, ⟨10,112,122⟩, ⟨11,159,170⟩, ⟨12,77,89⟩,
      ⟨13,167,180⟩, ⟨14,102,116⟩, ⟨15,86,101⟩, ⟨16,157,173⟩, ⟨17,154,171⟩, ⟨18,151,169⟩,
      ⟨19,145,164⟩, ⟨20,90,110⟩, ⟨21,107,128⟩, ⟨22,125,147⟩, ⟨23,83,106⟩, ⟨24,155,179⟩,
      ⟨25,133,158⟩, ⟨26,88,114⟩, ⟨27,150,177⟩, ⟨28,75,103⟩, ⟨29,76,105⟩, ⟨30,68,98⟩,
      ⟨31,153,184⟩, ⟨32,99,131⟩, ⟨33,113,146⟩, ⟨34,66,100⟩, ⟨35,130,165⟩, ⟨36,72,108⟩,
      ⟨37,126,163⟩, ⟨38,143,181⟩, ⟨39,144,183⟩, ⟨40,121,161⟩, ⟨41,111,152⟩, ⟨42,118,160⟩,
      ⟨43,132,175⟩, ⟨44,104,148⟩, ⟨45,123,168⟩, ⟨46,96,142⟩, ⟨47,70,117⟩, ⟨48,87,135⟩,
      ⟨49,80,129⟩, ⟨50,91,141⟩, ⟨51,69,120⟩, ⟨52,82,134⟩, ⟨53,71,124⟩, ⟨54,84,138⟩,
      ⟨55,85,140⟩, ⟨56,93,149⟩, ⟨57,109,166⟩, ⟨58,79,137⟩, ⟨59,115,174⟩, ⟨60,67,127⟩,
      ⟨61,78,139⟩, ⟨62,74,136⟩, ⟨63,119,182⟩, ⟨64,92,156⟩, ⟨65,97,162⟩],[],[⟨94,95⟩]⟩
  | 60 => ⟨[⟨6,81,87⟩, ⟨8,103,111⟩, ⟨9,75,84⟩, ⟨10,162,172⟩, ⟨11,91,102⟩, ⟨12,171,183⟩,
      ⟨13,157,170⟩, ⟨14,90,104⟩, ⟨15,163,178⟩, ⟨16,164,180⟩, ⟨17,92,109⟩, ⟨18,94,112⟩,
      ⟨19,96,115⟩, ⟨20,149,169⟩, ⟨21,146,167⟩, ⟨22,143,165⟩, ⟨23,159,182⟩, ⟨24,77,101⟩,
      ⟨25,151,176⟩, ⟨26,153,179⟩, ⟨27,158,185⟩, ⟨28,128,156⟩, ⟨29,137,166⟩, ⟨30,88,118⟩,
      ⟨31,76,107⟩, ⟨32,123,155⟩, ⟨33,93,126⟩, ⟨34,108,142⟩, ⟨35,86,121⟩, ⟨36,124,160⟩,
      ⟨37,68,105⟩, ⟨38,82,120⟩, ⟨39,113,152⟩, ⟨40,79,119⟩, ⟨41,132,173⟩, ⟨42,133,175⟩,
      ⟨43,71,114⟩, ⟨44,144,188⟩, ⟨45,95,140⟩, ⟨46,70,116⟩, ⟨47,89,136⟩, ⟨48,99,147⟩,
      ⟨49,78,127⟩, ⟨50,98,148⟩, ⟨51,110,161⟩, ⟨52,125,177⟩, ⟨53,97,150⟩, ⟨54,100,154⟩,
      ⟨55,83,138⟩, ⟨56,74,130⟩, ⟨57,117,174⟩, ⟨58,129,187⟩, ⟨59,122,181⟩, ⟨60,85,145⟩,
      ⟨61,80,141⟩, ⟨62,106,168⟩, ⟨63,72,135⟩, ⟨64,67,131⟩, ⟨65,69,134⟩, ⟨66,73,139⟩],[],[⟨184,186⟩]⟩
  | 62 => ⟨[⟨6,89,95⟩, ⟨8,179,187⟩, ⟨9,156,165⟩, ⟨10,183,193⟩, ⟨11,74,85⟩, ⟨12,69,81⟩,
      ⟨13,176,189⟩, ⟨14,163,177⟩, ⟨15,158,173⟩, ⟨16,166,182⟩, ⟨17,93,110⟩, ⟨18,160,178⟩,
      ⟨19,119,138⟩, ⟨20,77,97⟩, ⟨21,79,100⟩, ⟨22,76,98⟩, ⟨23,147,170⟩, ⟨24,144,168⟩,
      ⟨25,142,167⟩, ⟨26,99,125⟩, ⟨27,86,113⟩, ⟨28,122,150⟩, ⟨29,75,104⟩, ⟨30,129,159⟩,
      ⟨31,153,184⟩, ⟨32,140,172⟩, ⟨33,82,115⟩, ⟨34,112,146⟩, ⟨35,116,151⟩, ⟨36,107,143⟩,
      ⟨37,148,185⟩, ⟨38,154,192⟩, ⟨39,91,130⟩, ⟨40,87,127⟩, ⟨41,121,162⟩, ⟨42,78,120⟩,
      ⟨43,92,135⟩, ⟨44,84,128⟩, ⟨45,73,118⟩, ⟨46,88,134⟩, ⟨47,124,171⟩, ⟨48,83,131⟩,
      ⟨49,145,194⟩, ⟨50,141,191⟩, ⟨51,72,123⟩, ⟨52,103,155⟩, ⟨53,111,164⟩, ⟨54,136,190⟩,
      ⟨55,133,188⟩, ⟨56,105,161⟩, ⟨57,80,137⟩, ⟨58,94,152⟩, ⟨59,90,149⟩, ⟨60,126,186⟩,
      ⟨61,96,157⟩, ⟨62,70,132⟩, ⟨63,106,169⟩, ⟨64,117,181⟩, ⟨65,109,174⟩, ⟨66,114,180⟩,
      ⟨67,108,175⟩, ⟨68,71,139⟩],[],[⟨101,102⟩]⟩
  | 63 => ⟨[⟨6,115,121⟩, ⟨8,170,178⟩, ⟨9,73,82⟩, ⟨10,91,101⟩, ⟨11,87,98⟩, ⟨12,173,185⟩,
      ⟨13,77,90⟩, ⟨14,182,196⟩, ⟨15,175,190⟩, ⟨16,92,108⟩, ⟨17,83,100⟩, ⟨18,117,135⟩,
      ⟨19,160,179⟩, ⟨20,156,176⟩, ⟨21,78,99⟩, ⟨22,75,97⟩, ⟨23,96,119⟩, ⟨24,71,95⟩,
      ⟨25,134,159⟩, ⟨26,79,105⟩, ⟨27,89,116⟩, ⟨28,114,142⟩, ⟨29,81,110⟩, ⟨30,74,104⟩,
      ⟨31,141,172⟩, ⟨32,136,168⟩, ⟨33,162,195⟩, ⟨34,130,164⟩, ⟨35,76,111⟩, ⟨36,127,163⟩,
      ⟨37,137,174⟩, ⟨38,133,171⟩, ⟨39,70,109⟩, ⟨40,148,188⟩, ⟨41,113,154⟩, ⟨42,124,166⟩,
      ⟨43,150,193⟩, ⟨44,88,132⟩, ⟨45,122,167⟩, ⟨46,140,186⟩, ⟨47,147,194⟩, ⟨48,107,155⟩,
      ⟨49,138,187⟩, ⟨50,103,153⟩, ⟨51,106,157⟩, ⟨52,131,183⟩, ⟨53,139,192⟩, ⟨54,143,197⟩,
      ⟨55,125,180⟩, ⟨56,72,128⟩, ⟨57,112,169⟩, ⟨58,126,184⟩, ⟨59,118,177⟩, ⟨60,84,144⟩,
      ⟨61,120,181⟩, ⟨62,129,191⟩, ⟨63,102,165⟩, ⟨64,94,158⟩, ⟨65,86,151⟩, ⟨66,123,189⟩,
      ⟨67,85,152⟩, ⟨68,93,161⟩, ⟨69,80,149⟩],[],[⟨145,146⟩]⟩
  | 64 => ⟨[⟨6,90,96⟩, ⟨8,77,85⟩, ⟨9,88,97⟩, ⟨10,71,81⟩, ⟨11,83,94⟩, ⟨12,187,199⟩,
      ⟨13,102,115⟩, ⟨14,174,188⟩, ⟨15,84,99⟩, ⟨16,159,175⟩, ⟨17,176,193⟩, ⟨18,172,190⟩,
      ⟨19,89,108⟩, ⟨20,72,92⟩, ⟨21,136,157⟩, ⟨22,122,144⟩, ⟨23,87,110⟩, ⟨24,153,177⟩,
      ⟨25,117,142⟩, ⟨26,152,178⟩, ⟨27,158,185⟩, ⟨28,169,197⟩, ⟨29,162,191⟩, ⟨30,75,105⟩,
      ⟨31,119,150⟩, ⟨32,74,106⟩, ⟨33,79,112⟩, ⟨34,148,182⟩, ⟨35,120,155⟩, ⟨36,131,167⟩,
      ⟨37,133,170⟩, ⟨38,145,183⟩, ⟨39,104,143⟩, ⟨40,95,135⟩, ⟨41,139,180⟩, ⟨42,86,128⟩,
      ⟨43,73,116⟩, ⟨44,107,151⟩, ⟨45,82,127⟩, ⟨46,146,192⟩, ⟨47,93,140⟩, ⟨48,123,171⟩,
      ⟨49,111,160⟩, ⟨50,113,163⟩, ⟨51,98,149⟩, ⟨52,114,166⟩, ⟨53,147,200⟩, ⟨54,130,184⟩,
      ⟨55,124,179⟩, ⟨56,76,132⟩, ⟨57,141,198⟩, ⟨58,80,138⟩, ⟨59,78,137⟩, ⟨60,121,181⟩,
      ⟨61,103,164⟩, ⟨62,134,196⟩, ⟨63,126,189⟩, ⟨64,109,173⟩, ⟨65,100,165⟩, ⟨66,129,195⟩,
      ⟨67,101,168⟩, ⟨68,118,186⟩, ⟨69,125,194⟩, ⟨70,91,161⟩],[],[⟨154,156⟩]⟩
  | 66 => ⟨[⟨6,169,175⟩, ⟨8,198,206⟩, ⟨9,80,89⟩, ⟨10,193,203⟩, ⟨11,191,202⟩, ⟨12,180,192⟩,
      ⟨13,186,199⟩, ⟨14,111,125⟩, ⟨15,181,196⟩, ⟨16,178,194⟩, ⟨17,167,184⟩, ⟨18,110,128⟩,
      ⟨19,93,112⟩, ⟨20,82,102⟩, ⟨21,109,130⟩, ⟨22,161,183⟩, ⟨23,159,182⟩, ⟨24,150,174⟩,
      ⟨25,143,168⟩, ⟨26,146,172⟩, ⟨27,74,101⟩, ⟨28,96,124⟩, ⟨29,97,126⟩, ⟨30,141,171⟩,
      ⟨31,76,107⟩, ⟨32,156,188⟩, ⟨33,88,121⟩, ⟨34,79,113⟩, ⟨35,87,122⟩, ⟨36,81,117⟩,
      ⟨37,83,120⟩, ⟨38,85,123⟩, ⟨39,75,114⟩, ⟨40,136,176⟩, ⟨41,78,119⟩, ⟨42,135,177⟩,
      ⟨43,104,147⟩, ⟨44,151,195⟩, ⟨45,142,187⟩, ⟨46,127,173⟩, ⟨47,108,155⟩, ⟨48,92,140⟩,
      ⟨49,116,165⟩, ⟨50,154,204⟩, ⟨51,134,185⟩, ⟨52,105,157⟩, ⟨53,152,205⟩, ⟨54,106,160⟩,
      ⟨55,103,158⟩, ⟨56,133,189⟩, ⟨57,144,201⟩, ⟨58,91,149⟩, ⟨59,73,132⟩, ⟨60,77,137⟩,
      ⟨61,84,145⟩, ⟨62,86,148⟩, ⟨63,90,153⟩, ⟨64,115,179⟩, ⟨65,98,163⟩, ⟨66,100,166⟩,
      ⟨67,95,162⟩, ⟨68,129,197⟩, ⟨69,131,200⟩, ⟨70,94,164⟩, ⟨71,99,170⟩, ⟨72,118,190⟩],[],[⟨138,139⟩]⟩
  | 67 => ⟨[⟨6,96,102⟩, ⟨8,136,144⟩, ⟨9,173,182⟩, ⟨10,76,86⟩, ⟨11,180,191⟩, ⟨12,196,208⟩,
      ⟨13,159,172⟩, ⟨14,164,178⟩, ⟨15,192,207⟩, ⟨16,90,106⟩, ⟨17,187,204⟩, ⟨18,177,195⟩,
      ⟨19,157,176⟩, ⟨20,165,185⟩, ⟨21,77,98⟩, ⟨22,92,114⟩, ⟨23,85,108⟩, ⟨24,80,104⟩,
      ⟨25,78,103⟩, ⟨26,153,179⟩, ⟨27,167,194⟩, ⟨28,93,121⟩, ⟨29,91,120⟩, ⟨30,88,118⟩,
      ⟨31,81,112⟩, ⟨32,109,141⟩, ⟨33,95,128⟩, ⟨34,132,166⟩, ⟨35,119,154⟩, ⟨36,74,110⟩,
      ⟨37,137,174⟩, ⟨38,111,149⟩, ⟨39,116,155⟩, ⟨40,158,198⟩, ⟨41,127,168⟩, ⟨42,160,202⟩,
      ⟨43,83,126⟩, ⟨44,99,143⟩, ⟨45,161,206⟩, ⟨46,105,151⟩, ⟨47,101,148⟩, ⟨48,145,193⟩,
      ⟨49,150,199⟩, ⟨50,84,134⟩, ⟨51,89,140⟩, ⟨52,94,146⟩, ⟨53,156,209⟩, ⟨54,129,183⟩,
      ⟨55,107,162⟩, ⟨56,75,131⟩, ⟨57,124,181⟩, ⟨58,139,197⟩, ⟨59,79,138⟩, ⟨60,87,147⟩,
      ⟨61,123,184⟩, ⟨62,113,175⟩, ⟨63,142,205⟩, ⟨64,122,186⟩, ⟨65,125,190⟩, ⟨66,97,163⟩,
      ⟨67,133,200⟩, ⟨68,135,203⟩, ⟨69,100,169⟩, ⟨70,82,152⟩, ⟨71,130,201⟩, ⟨72,117,189⟩,
      ⟨73,115,188⟩],[],[⟨170,171⟩]⟩
  | 68 => ⟨[⟨6,124,130⟩, ⟨8,95,103⟩, ⟨9,83,92⟩, ⟨10,99,109⟩, ⟨11,193,204⟩, ⟨12,81,93⟩,
      ⟨13,189,202⟩, ⟨14,98,112⟩, ⟨15,107,122⟩, ⟨16,153,169⟩, ⟨17,173,190⟩, ⟨18,96,114⟩,
      ⟨19,167,186⟩, ⟨20,175,195⟩, ⟨21,84,105⟩, ⟨22,174,196⟩, ⟨23,88,111⟩, ⟨24,89,113⟩,
      ⟨25,157,182⟩, ⟨26,181,207⟩, ⟨27,184,211⟩, ⟨28,100,128⟩, ⟨29,183,212⟩, ⟨30,158,188⟩,
      ⟨31,178,209⟩, ⟨32,168,200⟩, ⟨33,143,176⟩, ⟨34,172,206⟩, ⟨35,97,132⟩, ⟨36,116,152⟩,
      ⟨37,171,208⟩, ⟨38,149,187⟩, ⟨39,121,160⟩, ⟨40,94,134⟩, ⟨41,86,127⟩, ⟨42,123,165⟩,
      ⟨43,118,161⟩, ⟨44,150,194⟩, ⟨45,154,199⟩, ⟨46,117,163⟩, ⟨47,151,198⟩, ⟨48,91,139⟩,
      ⟨49,115,164⟩, ⟨50,76,126⟩, ⟨51,78,129⟩, ⟨52,110,162⟩, ⟨53,144,197⟩, ⟨54,131,185⟩,
      ⟨55,104,159⟩, ⟨56,145,201⟩, ⟨57,120,177⟩, ⟨58,90,148⟩, ⟨59,77,136⟩, ⟨60,82,142⟩,
      ⟨61,79,140⟩, ⟨62,141,203⟩, ⟨63,75,138⟩, ⟨64,146,210⟩, ⟨65,101,166⟩, ⟨66,125,191⟩,
      ⟨67,80,147⟩, ⟨68,102,170⟩, ⟨69,87,156⟩, ⟨70,85,155⟩, ⟨71,108,179⟩, ⟨72,133,205⟩,
      ⟨73,119,192⟩, ⟨74,106,180⟩],[],[⟨135,137⟩]⟩
  | 70 => ⟨[⟨6,150,156⟩, ⟨8,162,170⟩, ⟨9,169,178⟩, ⟨10,182,192⟩, ⟨11,183,194⟩, ⟨12,81,93⟩,
      ⟨13,87,100⟩, ⟨14,190,204⟩, ⟨15,94,109⟩, ⟨16,117,133⟩, ⟨17,90,107⟩, ⟨18,195,213⟩,
      ⟨19,198,217⟩, ⟨20,83,103⟩, ⟨21,111,132⟩, ⟨22,145,167⟩, ⟨23,152,175⟩, ⟨24,82,106⟩,
      ⟨25,174,199⟩, ⟨26,185,211⟩, ⟨27,77,104⟩, ⟨28,188,216⟩, ⟨29,186,215⟩, ⟨30,78,108⟩,
      ⟨31,79,110⟩, ⟨32,80,112⟩, ⟨33,131,164⟩, ⟨34,125,159⟩, ⟨35,88,123⟩, ⟨36,166,202⟩,
      ⟨37,92,129⟩, ⟨38,153,191⟩, ⟨39,91,130⟩, ⟨40,149,189⟩, ⟨41,124,165⟩, ⟨42,176,218⟩,
      ⟨43,98,141⟩, ⟨44,102,146⟩, ⟨45,163,208⟩, ⟨46,168,214⟩, ⟨47,96,143⟩, ⟨48,99,147⟩,
      ⟨49,161,210⟩, ⟨50,122,172⟩, ⟨51,97,148⟩, ⟨52,154,206⟩, ⟨53,118,171⟩, ⟨54,127,181⟩,
      ⟨55,89,144⟩, ⟨56,95,151⟩, ⟨57,101,158⟩, ⟨58,135,193⟩, ⟨59,128,187⟩, ⟨60,119,179⟩,
      ⟨61,142,203⟩, ⟨62,134,196⟩, ⟨63,114,177⟩, ⟨64,120,184⟩, ⟨65,136,201⟩, ⟨66,139,205⟩,
      ⟨67,113,180⟩, ⟨68,105,173⟩, ⟨69,86,155⟩, ⟨70,137,207⟩, ⟨71,138,209⟩, ⟨72,140,212⟩,
      ⟨73,84,157⟩, ⟨74,126,200⟩, ⟨75,85,160⟩, ⟨76,121,197⟩],[],[⟨115,116⟩]⟩
  | 71 => ⟨[⟨6,104,110⟩, ⟨8,198,206⟩, ⟨9,112,121⟩, ⟨10,209,219⟩, ⟨11,106,117⟩, ⟨12,175,187⟩,
      ⟨13,201,214⟩, ⟨14,199,213⟩, ⟨15,185,200⟩, ⟨16,180,196⟩, ⟨17,190,207⟩, ⟨18,96,114⟩,
      ⟨19,197,216⟩, ⟨20,182,202⟩, ⟨21,194,215⟩, ⟨22,87,109⟩, ⟨23,85,108⟩, ⟨24,91,115⟩,
      ⟨25,195,220⟩, ⟨26,178,204⟩, ⟨27,139,166⟩, ⟨28,136,164⟩, ⟨29,163,192⟩, ⟨30,103,133⟩,
      ⟨31,94,125⟩, ⟨32,161,193⟩, ⟨33,99,132⟩, ⟨34,176,210⟩, ⟨35,127,162⟩, ⟨36,101,137⟩,
      ⟨37,111,148⟩, ⟨38,92,130⟩, ⟨39,138,177⟩, ⟨40,83,123⟩, ⟨41,88,129⟩, ⟨42,149,191⟩,
      ⟨43,124,167⟩, ⟨44,98,142⟩, ⟨45,100,145⟩, ⟨46,172,218⟩, ⟨47,156,203⟩, ⟨48,135,183⟩,
      ⟨49,159,208⟩, ⟨50,131,181⟩, ⟨51,122,173⟩, ⟨52,165,217⟩, ⟨53,102,155⟩, ⟨54,86,140⟩,
      ⟨55,116,171⟩, ⟨56,78,134⟩, ⟨57,93,150⟩, ⟨58,89,147⟩, ⟨59,153,212⟩, ⟨60,119,179⟩,
      ⟨61,107,168⟩, ⟨62,79,141⟩, ⟨63,126,189⟩, ⟨64,157,221⟩, ⟨65,146,211⟩, ⟨66,118,184⟩,
      ⟨67,84,151⟩, ⟨68,120,188⟩, ⟨69,105,174⟩, ⟨70,90,160⟩, ⟨71,81,152⟩, ⟨72,97,169⟩,
      ⟨73,113,186⟩, ⟨74,80,154⟩, ⟨75,95,170⟩, ⟨76,82,158⟩, ⟨77,128,205⟩],[],[⟨143,144⟩]⟩
  | 72 => ⟨[⟨6,108,114⟩, ⟨8,176,184⟩, ⟨9,213,222⟩, ⟨10,211,221⟩, ⟨11,90,101⟩, ⟨12,95,107⟩,
      ⟨13,104,117⟩, ⟨14,206,220⟩, ⟨15,195,210⟩, ⟨16,181,197⟩, ⟨17,201,218⟩, ⟨18,80,98⟩,
      ⟨19,185,204⟩, ⟨20,110,130⟩, ⟨21,154,175⟩, ⟨22,99,121⟩, ⟨23,116,139⟩, ⟨24,164,188⟩,
      ⟨25,169,194⟩, ⟨26,183,209⟩, ⟨27,187,214⟩, ⟨28,112,140⟩, ⟨29,86,115⟩, ⟨30,126,156⟩,
      ⟨31,151,182⟩, ⟨32,135,167⟩, ⟨33,158,191⟩, ⟨34,88,122⟩, ⟨35,189,224⟩, ⟨36,87,123⟩,
      ⟨37,166,203⟩, ⟨38,94,132⟩, ⟨39,81,120⟩, ⟨40,102,142⟩, ⟨41,157,198⟩, ⟨42,96,138⟩,
      ⟨43,93,136⟩, ⟨44,133,177⟩, ⟨45,127,172⟩, ⟨46,146,192⟩, ⟨47,118,165⟩, ⟨48,171,219⟩,
      ⟨49,163,212⟩, ⟨50,103,153⟩, ⟨51,145,196⟩, ⟨52,85,137⟩, ⟨53,170,223⟩, ⟨54,125,179⟩,
      ⟨55,161,216⟩, ⟨56,159,215⟩, ⟨57,148,205⟩, ⟨58,144,202⟩, ⟨59,82,141⟩, ⟨60,89,149⟩,
      ⟨61,129,190⟩, ⟨62,124,186⟩, ⟨63,92,155⟩, ⟨64,109,173⟩, ⟨65,143,208⟩, ⟨66,134,200⟩,
      ⟨67,83,150⟩, ⟨68,100,168⟩, ⟨69,91,160⟩, ⟨70,147,217⟩, ⟨71,128,199⟩, ⟨72,106,178⟩,
      ⟨73,79,152⟩, ⟨74,119,193⟩, ⟨75,105,180⟩, ⟨76,131,207⟩, ⟨77,97,174⟩, ⟨78,84,162⟩],[],[⟨111,113⟩]⟩
  | 74 => ⟨[⟨6,104,110⟩, ⟨8,82,90⟩, ⟨9,206,215⟩, ⟨10,197,207⟩, ⟨11,149,160⟩, ⟨12,192,204⟩,
      ⟨13,217,230⟩, ⟨14,93,107⟩, ⟨15,208,223⟩, ⟨16,152,168⟩, ⟨17,182,199⟩, ⟨18,209,227⟩,
      ⟨19,205,224⟩, ⟨20,106,126⟩, ⟨21,113,134⟩, ⟨22,102,124⟩, ⟨23,150,173⟩, ⟨24,98,122⟩,
      ⟨25,194,219⟩, ⟨26,114,140⟩, ⟨27,92,119⟩, ⟨28,174,202⟩, ⟨29,133,162⟩, ⟨30,170,200⟩,
      ⟨31,94,125⟩, ⟨32,112,144⟩, ⟨33,177,210⟩, ⟨34,191,225⟩, ⟨35,176,211⟩, ⟨36,111,147⟩,
      ⟨37,143,180⟩, ⟨38,188,226⟩, ⟨39,89,128⟩, ⟨40,155,195⟩, ⟨41,171,212⟩, ⟨42,115,157⟩,
      ⟨43,108,151⟩, ⟨44,83,127⟩, ⟨45,145,190⟩, ⟨46,86,132⟩, ⟨47,154,201⟩, ⟨48,88,136⟩,
      ⟨49,81,130⟩, ⟨50,166,216⟩, ⟨51,97,148⟩, ⟨52,87,139⟩, ⟨53,167,220⟩, ⟨54,84,138⟩,
      ⟨55,158,213⟩, ⟨56,103,159⟩, ⟨57,85,142⟩, ⟨58,95,153⟩, ⟨59,120,179⟩, ⟨60,121,181⟩,
      ⟨61,123,184⟩, ⟨62,156,218⟩, ⟨63,100,163⟩, ⟨64,165,229⟩, ⟨65,131,196⟩, ⟨66,137,203⟩,
      ⟨67,161,228⟩, ⟨68,96,164⟩, ⟨69,129,198⟩, ⟨70,105,175⟩, ⟨71,116,187⟩, ⟨72,117,189⟩,
      ⟨73,99,172⟩, ⟨74,109,183⟩, ⟨75,118,193⟩, ⟨76,146,222⟩, ⟨77,101,178⟩, ⟨78,91,169⟩,
      ⟨79,135,214⟩, ⟨80,141,221⟩],[],[⟨185,186⟩]⟩
  | 75 => ⟨[⟨6,89,95⟩, ⟨8,144,152⟩, ⟨9,222,231⟩, ⟨10,108,118⟩, ⟨11,147,158⟩, ⟨12,142,154⟩,
      ⟨13,213,226⟩, ⟨14,211,225⟩, ⟨15,166,181⟩, ⟨16,205,221⟩, ⟨17,202,219⟩, ⟨18,206,224⟩,
      ⟨19,100,119⟩, ⟨20,84,104⟩, ⟨21,191,212⟩, ⟨22,138,160⟩, ⟨23,207,230⟩, ⟨24,98,122⟩,
      ⟨25,190,215⟩, ⟨26,111,137⟩, ⟨27,196,223⟩, ⟨28,143,171⟩, ⟨29,83,112⟩, ⟨30,168,198⟩,
      ⟨31,197,228⟩, ⟨32,163,195⟩, ⟨33,124,157⟩, ⟨34,193,227⟩, ⟨35,88,123⟩, ⟨36,153,189⟩,
      ⟨37,99,136⟩, ⟨38,91,129⟩, ⟨39,94,133⟩, ⟨40,92,132⟩, ⟨41,85,126⟩, ⟨42,97,139⟩,
      ⟨43,173,216⟩, ⟨44,134,178⟩, ⟨45,188,233⟩, ⟨46,102,148⟩, ⟨47,128,175⟩, ⟨48,114,162⟩,
      ⟨49,116,165⟩, ⟨50,106,156⟩, ⟨51,169,220⟩, ⟨52,177,229⟩, ⟨53,164,217⟩, ⟨54,107,161⟩,
      ⟨55,159,214⟩, ⟨56,130,186⟩, ⟨57,93,150⟩, ⟨58,121,179⟩, ⟨59,141,200⟩, ⟨60,172,232⟩,
      ⟨61,90,151⟩, ⟨62,87,149⟩, ⟨63,145,208⟩, ⟨64,146,210⟩, ⟨65,105,170⟩, ⟨66,117,183⟩,
      ⟨67,127,194⟩, ⟨68,131,199⟩, ⟨69,113,182⟩, ⟨70,115,185⟩, ⟨71,103,174⟩, ⟨72,120,192⟩,
      ⟨73,82,155⟩, ⟨74,135,209⟩, ⟨75,109,184⟩, ⟨76,125,201⟩, ⟨77,110,187⟩, ⟨78,140,218⟩,
      ⟨79,101,180⟩, ⟨80,96,176⟩, ⟨81,86,167⟩],[],[⟨203,204⟩]⟩
  | 76 => ⟨[⟨6,84,90⟩, ⟨8,212,220⟩, ⟨9,86,95⟩, ⟨10,211,221⟩, ⟨11,128,139⟩, ⟨12,88,100⟩,
      ⟨13,151,164⟩, ⟨14,121,135⟩, ⟨15,204,219⟩, ⟨16,117,133⟩, ⟨17,200,217⟩, ⟨18,131,149⟩,
      ⟨19,91,110⟩, ⟨20,182,202⟩, ⟨21,93,114⟩, ⟨22,208,230⟩, ⟨23,209,232⟩, ⟨24,192,216⟩,
      ⟨25,210,235⟩, ⟨26,207,233⟩, ⟨27,197,224⟩, ⟨28,106,134⟩, ⟨29,112,141⟩, ⟨30,185,215⟩,
      ⟨31,92,123⟩, ⟨32,199,231⟩, ⟨33,87,120⟩, ⟨34,136,170⟩, ⟨35,102,137⟩, ⟨36,94,130⟩,
      ⟨37,168,205⟩, ⟨38,108,146⟩, ⟨39,144,183⟩, ⟨40,196,236⟩, ⟨41,126,167⟩, ⟨42,152,194⟩,
      ⟨43,132,175⟩, ⟨44,129,173⟩, ⟨45,115,160⟩, ⟨46,138,184⟩, ⟨47,187,234⟩, ⟨48,165,213⟩,
      ⟨49,107,156⟩, ⟨50,124,174⟩, ⟨51,155,206⟩, ⟨52,166,218⟩, ⟨53,97,150⟩, ⟨54,99,153⟩,
      ⟨55,143,198⟩, ⟨56,172,228⟩, ⟨57,83,140⟩, ⟨58,96,154⟩, ⟨59,142,201⟩, ⟨60,109,169⟩,
      ⟨61,125,186⟩, ⟨62,163,225⟩, ⟨63,127,190⟩, ⟨64,113,177⟩, ⟨65,157,222⟩, ⟨66,148,214⟩,
      ⟨67,159,226⟩, ⟨68,111,179⟩, ⟨69,119,188⟩, ⟨70,101,171⟩, ⟨71,158,229⟩, ⟨72,89,161⟩,
      ⟨73,103,176⟩, ⟨74,104,178⟩, ⟨75,118,193⟩, ⟨76,105,181⟩, ⟨77,85,162⟩, ⟨78,145,223⟩,
      ⟨79,116,195⟩, ⟨80,147,227⟩, ⟨81,122,203⟩, ⟨82,98,180⟩],[],[⟨189,191⟩]⟩
  | 78 => ⟨[⟨6,203,209⟩, ⟨8,105,113⟩, ⟨9,88,97⟩, ⟨10,206,216⟩, ⟨11,194,205⟩, ⟨12,125,137⟩,
      ⟨13,210,223⟩, ⟨14,207,221⟩, ⟨15,92,107⟩, ⟨16,168,184⟩, ⟨17,155,172⟩, ⟨18,120,138⟩,
      ⟨19,117,136⟩, ⟨20,212,232⟩, ⟨21,93,114⟩, ⟨22,215,237⟩, ⟨23,86,109⟩, ⟨24,195,219⟩,
      ⟨25,157,182⟩, ⟨26,196,222⟩, ⟨27,132,159⟩, ⟨28,162,190⟩, ⟨29,106,135⟩, ⟨30,101,131⟩,
      ⟨31,169,200⟩, ⟨32,199,231⟩, ⟨33,154,187⟩, ⟨34,208,242⟩, ⟨35,166,201⟩, ⟨36,115,151⟩,
      ⟨37,197,234⟩, ⟨38,110,148⟩, ⟨39,94,133⟩, ⟨40,193,233⟩, ⟨41,108,149⟩, ⟨42,87,129⟩,
      ⟨43,175,218⟩, ⟨44,90,134⟩, ⟨45,98,143⟩, ⟨46,96,142⟩, ⟨47,103,150⟩, ⟨48,99,147⟩,
      ⟨49,116,165⟩, ⟨50,167,217⟩, ⟨51,178,229⟩, ⟨52,186,238⟩, ⟨53,91,144⟩, ⟨54,102,156⟩,
      ⟨55,124,179⟩, ⟨56,183,239⟩, ⟨57,173,230⟩, ⟨58,95,153⟩, ⟨59,139,198⟩, ⟨60,176,236⟩,
      ⟨61,128,189⟩, ⟨62,126,188⟩, ⟨63,164,227⟩, ⟨64,177,241⟩, ⟨65,170,235⟩, ⟨66,160,226⟩,
      ⟨67,158,225⟩, ⟨68,146,214⟩, ⟨69,112,181⟩, ⟨70,104,174⟩, ⟨71,121,192⟩, ⟨72,119,191⟩,
      ⟨73,140,213⟩, ⟨74,111,185⟩, ⟨75,145,220⟩, ⟨76,152,228⟩, ⟨77,127,204⟩, ⟨78,85,163⟩,
      ⟨79,161,240⟩, ⟨80,100,180⟩, ⟨81,130,211⟩, ⟨82,89,171⟩, ⟨83,141,224⟩, ⟨84,118,202⟩],[],[⟨122,123⟩]⟩
  | 79 => ⟨[⟨6,118,124⟩, ⟨8,117,125⟩, ⟨9,146,155⟩, ⟨10,196,206⟩, ⟨11,222,233⟩, ⟨12,119,131⟩,
      ⟨13,228,241⟩, ⟨14,201,215⟩, ⟨15,127,142⟩, ⟨16,200,216⟩, ⟨17,219,236⟩, ⟨18,186,204⟩,
      ⟨19,188,207⟩, ⟨20,218,238⟩, ⟨21,113,134⟩, ⟨22,129,151⟩, ⟨23,144,167⟩, ⟨24,220,244⟩,
      ⟨25,128,153⟩, ⟨26,214,240⟩, ⟨27,202,229⟩, ⟨28,87,115⟩, ⟨29,195,224⟩, ⟨30,213,243⟩,
      ⟨31,163,194⟩, ⟨32,176,208⟩, ⟨33,97,130⟩, ⟨34,192,226⟩, ⟨35,154,189⟩, ⟨36,181,217⟩,
      ⟨37,161,198⟩, ⟨38,94,132⟩, ⟨39,184,223⟩, ⟨40,108,148⟩, ⟨41,111,152⟩, ⟨42,122,164⟩,
      ⟨43,95,138⟩, ⟨44,116,160⟩, ⟨45,91,136⟩, ⟨46,103,149⟩, ⟨47,96,143⟩, ⟨48,179,227⟩,
      ⟨49,109,158⟩, ⟨50,187,237⟩, ⟨51,191,242⟩, ⟨52,110,162⟩, ⟨53,177,230⟩, ⟨54,86,140⟩,
      ⟨55,92,147⟩, ⟨56,175,231⟩, ⟨57,178,235⟩, ⟨58,174,232⟩, ⟨59,126,185⟩, ⟨60,123,183⟩,
      ⟨61,150,211⟩, ⟨62,104,166⟩, ⟨63,107,170⟩, ⟨64,93,157⟩, ⟨65,100,165⟩, ⟨66,173,239⟩,
      ⟨67,101,168⟩, ⟨68,88,156⟩, ⟨69,141,210⟩, ⟨70,135,205⟩, ⟨71,98,169⟩, ⟨72,137,209⟩,
      ⟨73,99,172⟩, ⟨74,171,245⟩, ⟨75,159,234⟩, ⟨76,121,197⟩, ⟨77,105,182⟩, ⟨78,102,180⟩,
      ⟨79,133,212⟩, ⟨80,145,225⟩, ⟨81,112,193⟩, ⟨82,139,221⟩, ⟨83,120,203⟩, ⟨84,106,190⟩,
      ⟨85,114,199⟩],[],[⟨89,90⟩]⟩
  | 82 => ⟨[⟨6,245,251⟩, ⟨8,106,114⟩, ⟨9,237,246⟩, ⟨10,90,100⟩, ⟨11,105,116⟩, ⟨12,241,253⟩,
      ⟨13,235,248⟩, ⟨14,94,108⟩, ⟨15,150,165⟩, ⟨16,227,243⟩, ⟨17,225,242⟩, ⟨18,220,238⟩,
      ⟨19,202,221⟩, ⟨20,232,252⟩, ⟨21,119,140⟩, ⟨22,209,231⟩, ⟨23,102,125⟩, ⟨24,204,228⟩,
      ⟨25,95,120⟩, ⟨26,208,234⟩, ⟨27,121,148⟩, ⟨28,194,222⟩, ⟨29,118,147⟩, ⟨30,189,219⟩,
      ⟨31,153,184⟩, ⟨32,192,224⟩, ⟨33,124,157⟩, ⟨34,216,250⟩, ⟨35,143,178⟩, ⟨36,176,212⟩,
      ⟨37,169,206⟩, ⟨38,99,137⟩, ⟨39,113,152⟩, ⟨40,163,203⟩, ⟨41,103,144⟩, ⟨42,158,200⟩,
      ⟨43,155,198⟩, ⟨44,91,135⟩, ⟨45,93,138⟩, ⟨46,187,233⟩, ⟨47,132,179⟩, ⟨48,181,229⟩,
      ⟨49,166,215⟩, ⟨50,164,214⟩, ⟨51,196,247⟩, ⟨52,141,193⟩, ⟨53,146,199⟩, ⟨54,97,151⟩,
      ⟨55,142,197⟩, ⟨56,111,167⟩, ⟨57,123,180⟩, ⟨58,149,207⟩, ⟨59,171,230⟩, ⟨60,126,186⟩,
      ⟨61,183,244⟩, ⟨62,110,172⟩, ⟨63,107,170⟩, ⟨64,109,173⟩, ⟨65,130,195⟩, ⟨66,188,254⟩,
      ⟨67,101,168⟩, ⟨68,92,160⟩, ⟨69,122,191⟩, ⟨70,156,226⟩, ⟨71,104,175⟩, ⟨72,139,211⟩,
      ⟨73,112,185⟩, ⟨74,131,205⟩, ⟨75,115,190⟩, ⟨76,98,174⟩, ⟨77,159,236⟩, ⟨78,145,223⟩,
      ⟨79,161,240⟩, ⟨80,133,213⟩, ⟨81,129,210⟩, ⟨82,136,218⟩, ⟨83,134,217⟩, ⟨84,117,201⟩,
      ⟨85,154,239⟩, ⟨86,96,182⟩, ⟨87,162,249⟩, ⟨88,89,177⟩],[],[⟨127,128⟩]⟩
  | 83 => ⟨[⟨6,105,111⟩, ⟨8,227,235⟩, ⟨9,144,153⟩, ⟨10,222,232⟩, ⟨11,198,209⟩, ⟨12,117,129⟩,
      ⟨13,133,146⟩, ⟨14,123,137⟩, ⟨15,238,253⟩, ⟨16,110,126⟩, ⟨17,118,135⟩, ⟨18,239,257⟩,
      ⟨19,230,249⟩, ⟨20,99,119⟩, ⟨21,195,216⟩, ⟨22,116,138⟩, ⟨23,233,256⟩, ⟨24,107,131⟩,
      ⟨25,181,206⟩, ⟨26,122,148⟩, ⟨27,201,228⟩, ⟨28,93,121⟩, ⟨29,208,237⟩, ⟨30,128,158⟩,
      ⟨31,214,245⟩, ⟨32,127,159⟩, ⟨33,221,254⟩, ⟨34,191,225⟩, ⟨35,97,132⟩, ⟨36,179,215⟩,
      ⟨37,163,200⟩, ⟨38,210,248⟩, ⟨39,197,236⟩, ⟨40,212,252⟩, ⟨41,166,207⟩, ⟨42,142,184⟩,
      ⟨43,143,186⟩, ⟨44,199,243⟩, ⟨45,109,154⟩, ⟨46,130,176⟩, ⟨47,203,250⟩, ⟨48,114,162⟩,
      ⟨49,202,251⟩, ⟨50,155,205⟩, ⟨51,139,190⟩, ⟨52,115,167⟩, ⟨53,165,218⟩, ⟨54,175,229⟩,
      ⟨55,192,247⟩, ⟨56,101,157⟩, ⟨57,104,161⟩, ⟨58,183,241⟩, ⟨59,92,151⟩, ⟨60,182,242⟩,
      ⟨61,108,169⟩, ⟨62,98,160⟩, ⟨63,150,213⟩, ⟨64,140,204⟩, ⟨65,120,185⟩, ⟨66,112,178⟩,
      ⟨67,188,255⟩, ⟨68,100,168⟩, ⟨69,125,194⟩, ⟨70,141,211⟩, ⟨71,102,173⟩, ⟨72,124,196⟩,
      ⟨73,147,220⟩, ⟨74,113,187⟩, ⟨75,171,246⟩, ⟨76,164,240⟩, ⟨77,149,226⟩, ⟨78,94,172⟩,
      ⟨79,152,231⟩, ⟨80,90,170⟩, ⟨81,136,217⟩, ⟨82,95,177⟩, ⟨83,91,174⟩, ⟨84,96,180⟩,
      ⟨85,134,219⟩, ⟨86,103,189⟩, ⟨87,106,193⟩, ⟨88,156,244⟩, ⟨89,145,234⟩],[],[⟨223,224⟩]⟩
  | 86 => ⟨[⟨6,150,156⟩, ⟨8,240,248⟩, ⟨9,241,250⟩, ⟨10,141,151⟩, ⟨11,143,154⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,132,146⟩, ⟨15,129,144⟩, ⟨16,201,217⟩, ⟨17,114,131⟩, ⟨18,192,210⟩,
      ⟨19,239,258⟩, ⟨20,102,122⟩, ⟨21,99,120⟩, ⟨22,95,117⟩, ⟨23,221,244⟩, ⟨24,124,148⟩,
      ⟨25,237,262⟩, ⟨26,108,134⟩, ⟨27,209,236⟩, ⟨28,100,128⟩, ⟨29,232,261⟩, ⟨30,203,233⟩,
      ⟨31,199,230⟩, ⟨32,196,228⟩, ⟨33,198,231⟩, ⟨34,226,260⟩, ⟨35,188,223⟩, ⟨36,186,222⟩,
      ⟨37,227,264⟩, ⟨38,162,200⟩, ⟨39,224,263⟩, ⟨40,216,256⟩, ⟨41,211,252⟩, ⟨42,93,135⟩,
      ⟨43,204,247⟩, ⟨44,121,165⟩, ⟨45,170,215⟩, ⟨46,220,266⟩, ⟨47,112,159⟩, ⟨48,160,208⟩,
      ⟨49,193,242⟩, ⟨50,118,168⟩, ⟨51,214,265⟩, ⟨52,167,219⟩, ⟨53,190,243⟩, ⟨54,109,163⟩,
      ⟨55,127,182⟩, ⟨56,123,179⟩, ⟨57,101,158⟩, ⟨58,180,238⟩, ⟨59,96,155⟩, ⟨60,125,185⟩,
      ⟨61,133,194⟩, ⟨62,104,166⟩, ⟨63,94,157⟩, ⟨64,161,225⟩, ⟨65,126,191⟩, ⟨66,111,177⟩,
      ⟨67,140,207⟩, ⟨68,178,246⟩, ⟨69,136,205⟩, ⟨70,142,212⟩, ⟨71,116,187⟩, ⟨72,173,245⟩,
      ⟨73,103,176⟩, ⟨74,107,181⟩, ⟨75,138,213⟩, ⟨76,119,195⟩, ⟨77,106,183⟩, ⟨78,97,175⟩,
      ⟨79,110,189⟩, ⟨80,171,251⟩, ⟨81,172,253⟩, ⟨82,153,235⟩, ⟨83,174,257⟩, ⟨84,145,229⟩,
      ⟨85,164,249⟩, ⟨86,98,184⟩, ⟨87,147,234⟩, ⟨88,130,218⟩, ⟨89,113,202⟩, ⟨90,169,259⟩,
      ⟨91,115,206⟩, ⟨92,105,197⟩],[],[⟨254,255⟩]⟩
  | 90 => ⟨[⟨6,239,245⟩, ⟨8,135,143⟩, ⟨9,244,253⟩, ⟨10,268,278⟩, ⟨11,130,141⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,250,264⟩, ⟨15,148,163⟩, ⟨16,254,270⟩, ⟨17,259,276⟩, ⟨18,97,115⟩,
      ⟨19,182,201⟩, ⟨20,238,258⟩, ⟨21,235,256⟩, ⟨22,233,255⟩, ⟨23,144,167⟩, ⟨24,183,207⟩,
      ⟨25,117,142⟩, ⟨26,236,262⟩, ⟨27,240,267⟩, ⟨28,218,246⟩, ⟨29,213,242⟩, ⟨30,150,180⟩,
      ⟨31,131,162⟩, ⟨32,106,138⟩, ⟨33,123,156⟩, ⟨34,209,243⟩, ⟨35,133,168⟩, ⟨36,237,273⟩,
      ⟨37,234,271⟩, ⟨38,227,265⟩, ⟨39,160,199⟩, ⟨40,229,269⟩, ⟨41,225,266⟩, ⟨42,221,263⟩,
      ⟨43,147,190⟩, ⟨44,158,202⟩, ⟨45,109,154⟩, ⟨46,164,210⟩, ⟨47,228,275⟩, ⟨48,136,184⟩,
      ⟨49,200,249⟩, ⟨50,125,175⟩, ⟨51,196,247⟩, ⟨52,189,241⟩, ⟨53,195,248⟩, ⟨54,165,219⟩,
      ⟨55,222,277⟩, ⟨56,205,261⟩, ⟨57,146,203⟩, ⟨58,173,231⟩, ⟨59,161,220⟩, ⟨60,116,176⟩,
      ⟨61,110,171⟩, ⟨62,108,170⟩, ⟨63,211,274⟩, ⟨64,113,177⟩, ⟨65,120,185⟩, ⟨66,151,217⟩,
      ⟨67,107,174⟩, ⟨68,118,186⟩, ⟨69,112,181⟩, ⟨70,102,172⟩, ⟨71,153,224⟩, ⟨72,121,193⟩,
      ⟨73,159,232⟩, ⟨74,105,179⟩, ⟨75,197,272⟩, ⟨76,111,187⟩, ⟨77,101,178⟩, ⟨78,128,206⟩,
      ⟨79,119,198⟩, ⟨80,114,194⟩, ⟨81,134,215⟩, ⟨82,122,204⟩, ⟨83,129,212⟩, ⟨84,124,208⟩,
      ⟨85,145,230⟩, ⟨86,140,226⟩, ⟨87,127,214⟩, ⟨88,169,257⟩, ⟨89,99,188⟩, ⟨90,126,216⟩,
      ⟨91,132,223⟩, ⟨92,100,192⟩, ⟨93,98,191⟩, ⟨94,166,260⟩, ⟨95,157,252⟩, ⟨96,155,251⟩],[],[⟨103,104⟩]⟩
  | _ => ⟨[],[],[]⟩

end TwoHams.MixedTable
end

/- EvenMixedReuse -/
section
namespace TwoHams.MixedTable
abbrev originalPrefix (_w t : ℕ) := prefix6 t
end TwoHams.MixedTable
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

end TwoHams
end

/- EvenMixedPlans -/
section
open SimpleGraph
namespace TwoHams

def HamiltonRow.EvenValid (P : HamiltonRow) (N : ℕ) : Prop :=
  if P.b=0 then P.a.Coprime N else P.b=P.a+1 ∨ P.b=P.a+2 ∧ Odd P.a ∨
    P.a.Coprime N ∧ P.b.Coprime N

instance (P : HamiltonRow) (N : ℕ) : Decidable (P.EvenValid N) := by
  unfold HamiltonRow.EvenValid; split <;> infer_instance

theorem HamiltonRow.even_realizes {N n : ℕ} [NeZero n] (even : Even n) (order : N=0 ∨ N=n)
    (P : HamiltonRow) (ok : P.EvenValid N) (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep P.labels.length n) := by
  rcases P with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [EvenValid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [EvenValid,labels,z] at ok sh nd ⊢
    rcases ok with eq|⟨eq,od⟩|⟨ha,hb⟩
    · subst b
      exact Cayley.consecutive_hamilton_even even a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact even_distance_two_odd even od (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

theorem MixedPlan.prefix_even {n : ℕ} [NeZero n] 
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (hamRows : ∀ R ∈ P.hams, R.labels.Nodup → Short n R.labels.toFinset →
      Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n))
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,_,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    hamRows nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete_even {n N w t q h q₀ h₀ : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (evenRows : ∀ R ∈ P.hams, R.EvenValid N) (dq : q₀ ≤ q) (dh : h₀ ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  have base := P.prefix_even order ok
    (fun r hr => r.even_realizes even order (evenRows r hr)) (by omega)
  have all := complete_prefix_even (q:=q-q₀) (h:=h-h₀) even (by omega) (by omega) room base
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] at all ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [←Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert all using 1; ac_rfl

end TwoHams
end

/- EvenMixedSchedule -/
section
namespace TwoHams.EvenMixed

def Certificate (N w t q h : ℕ) := ∃ P : MixedPlan, P.Valid N w t q h ∧ ∀ R∈P.hams, R.EvenValid N

theorem Certificate.complete {n N w t q h a b : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (order : N=0 ∨ N=n) (cert : Certificate N w t a b) (qa : a ≤ q) (hb : b ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*a+b) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  obtain ⟨P,ok,good⟩ := cert
  exact P.complete_even even hn order ok good qa hb total room

def trade (P : MixedPlan) (remove : List ℕ) (insert : List TriangleRow) (hams : List HamiltonRow) : MixedPlan :=
  ⟨(P.triangles.zipIdx.filterMap fun (r,i) => if i∈remove then none else some r) ++ insert,P.squares,hams⟩

def seed (w t : ℕ) : ℕ :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then (if w=6 then 12 else 0) else a+1+(v+3-a%4)%4

def bounded (w t : ℕ) := t < seed w t ∨ t-seed w t < 2*(w+3*seed w t+3)-1

theorem with_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2) (good : ∀ R∈P.hams, R.EvenValid 0)
    (block : TriangleBlock (w+3*s+2) m) : Certificate 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,⟨?_,nq,nh,?_,qv,hv,?_,?_⟩,good⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams.EvenMixed
end

/- EvenMixedWidth6 -/
section
namespace TwoHams.EvenMixed.Width6

private def boundedPlan (t : ℕ) : MixedPlan := match t with
  | 12 => trade (MixedTable.originalPrefix 6 12) [0,3,10] [⟨6,26,32⟩,⟨10,19,29⟩,⟨18,24,42⟩] [⟨35,37⟩]
  | 13 => trade (MixedTable.originalPrefix 6 13) [0,3,6] [⟨10,30,40⟩,⟨6,26,32⟩,⟨13,34,47⟩] [⟨37,39⟩]
  | 17 => ⟨[⟨11,32,43⟩,⟨13,31,44⟩,⟨17,29,46⟩,⟨20,28,48⟩,⟨22,27,49⟩,⟨24,26,50⟩,⟨18,33,51⟩,⟨10,42,52⟩,⟨12,41,53⟩,⟨14,40,54⟩,⟨16,39,55⟩,⟨19,37,56⟩,⟨21,36,57⟩,⟨23,35,58⟩,⟨25,34,59⟩,⟨6,9,15⟩,⟨8,30,38⟩],[],[⟨45,47⟩]⟩
  | 20 => trade (MixedTable.originalPrefix 6 20) [0,2,19] [⟨6,54,60⟩,⟨26,36,62⟩,⟨9,28,37⟩] [⟨43,45⟩]
  | 21 => ⟨[⟨13,37,50⟩,⟨15,36,51⟩,⟨17,35,52⟩,⟨19,34,53⟩,⟨21,33,54⟩,⟨11,44,55⟩,⟨24,32,56⟩,⟨28,30,58⟩,⟨22,38,60⟩,⟨14,48,62⟩,⟨18,46,64⟩,⟨20,45,65⟩,⟨23,43,66⟩,⟨25,42,67⟩,⟨27,41,68⟩,⟨29,40,69⟩,⟨9,61,70⟩,⟨12,59,71⟩,⟨6,57,63⟩,⟨10,16,26⟩,⟨8,31,39⟩],[],[⟨47,49⟩]⟩
  | 24 => trade (MixedTable.originalPrefix 6 24) [2,3,10,18,20] [⟨9,67,76⟩,⟨25,40,65⟩,⟨17,57,74⟩,⟨10,32,42⟩,⟨27,48,75⟩] [⟨31,33⟩]
  | 25 => ⟨[⟨10,45,55⟩,⟨12,44,56⟩,⟨17,41,58⟩,⟨19,40,59⟩,⟨21,39,60⟩,⟨23,38,61⟩,⟨25,37,62⟩,⟨28,36,64⟩,⟨30,35,65⟩,⟨32,34,66⟩,⟨26,43,69⟩,⟨18,54,72⟩,⟨20,53,73⟩,⟨22,52,74⟩,⟨24,51,75⟩,⟨27,49,76⟩,⟨29,48,77⟩,⟨31,47,78⟩,⟨33,46,79⟩,⟨9,71,80⟩,⟨11,70,81⟩,⟨14,68,82⟩,⟨16,67,83⟩,⟨6,57,63⟩,⟨8,42,50⟩],[],[⟨13,15⟩]⟩
  | 28 => trade (MixedTable.originalPrefix 6 28) [2,17] [⟨24,66,90⟩,⟨9,59,68⟩] [⟨81,83⟩]
  | 29 => ⟨[⟨10,51,61⟩,⟨14,49,63⟩,⟨17,47,64⟩,⟨19,46,65⟩,⟨21,45,66⟩,⟨23,44,67⟩,⟨25,43,68⟩,⟨29,41,70⟩,⟨32,40,72⟩,⟨34,39,73⟩,⟨36,38,74⟩,⟨30,48,78⟩,⟨22,60,82⟩,⟨24,59,83⟩,⟨26,58,84⟩,⟨28,57,85⟩,⟨31,55,86⟩,⟨33,54,87⟩,⟨35,53,88⟩,⟨37,52,89⟩,⟨9,81,90⟩,⟨11,80,91⟩,⟨13,79,92⟩,⟨16,77,93⟩,⟨18,76,94⟩,⟨20,75,95⟩,⟨8,42,50⟩,⟨6,56,62⟩,⟨12,15,27⟩],[],[⟨69,71⟩]⟩
  | 32 => trade (MixedTable.originalPrefix 6 32) [15,24,25,31] [⟨46,52,98⟩,⟨31,38,69⟩,⟨22,78,100⟩,⟨32,58,90⟩] [⟨89,91⟩]
  | 33 => ⟨[⟨10,57,67⟩,⟨12,56,68⟩,⟨14,55,69⟩,⟨16,54,70⟩,⟨21,51,72⟩,⟨25,49,74⟩,⟨27,48,75⟩,⟨29,47,76⟩,⟨31,46,77⟩,⟨33,45,78⟩,⟨17,62,79⟩,⟨36,44,80⟩,⟨38,43,81⟩,⟨40,42,82⟩,⟨34,53,87⟩,⟨26,66,92⟩,⟨28,65,93⟩,⟨30,64,94⟩,⟨32,63,95⟩,⟨35,61,96⟩,⟨39,59,98⟩,⟨41,58,99⟩,⟨9,91,100⟩,⟨11,90,101⟩,⟨15,88,103⟩,⟨18,86,104⟩,⟨20,85,105⟩,⟨22,84,106⟩,⟨24,83,107⟩,⟨6,13,19⟩,⟨23,37,60⟩,⟨8,89,97⟩,⟨50,52,102⟩],[],[⟨71,73⟩]⟩
  | 37 => ⟨[⟨10,63,73⟩,⟨12,62,74⟩,⟨14,61,75⟩,⟨16,60,76⟩,⟨18,59,77⟩,⟨21,57,78⟩,⟨23,56,79⟩,⟨25,55,80⟩,⟨27,54,81⟩,⟨29,53,82⟩,⟨31,52,83⟩,⟨35,50,85⟩,⟨37,49,86⟩,⟨19,68,87⟩,⟨40,48,88⟩,⟨42,47,89⟩,⟨44,46,90⟩,⟨38,58,96⟩,⟨30,72,102⟩,⟨32,71,103⟩,⟨34,70,104⟩,⟨36,69,105⟩,⟨45,64,109⟩,⟨9,101,110⟩,⟨11,100,111⟩,⟨13,99,112⟩,⟨15,98,113⟩,⟨17,97,114⟩,⟨20,95,115⟩,⟨24,93,117⟩,⟨26,92,118⟩,⟨28,91,119⟩,⟨6,33,39⟩,⟨8,108,116⟩,⟨43,51,94⟩,⟨22,84,106⟩,⟨41,66,107⟩],[],[⟨65,67⟩]⟩
  | 41 => ⟨[⟨10,69,79⟩,⟨12,68,80⟩,⟨14,67,81⟩,⟨16,66,82⟩,⟨18,65,83⟩,⟨20,64,84⟩,⟨23,62,85⟩,⟨25,61,86⟩,⟨27,60,87⟩,⟨29,59,88⟩,⟨31,58,89⟩,⟨33,57,90⟩,⟨35,56,91⟩,⟨37,55,92⟩,⟨39,54,93⟩,⟨41,53,94⟩,⟨21,74,95⟩,⟨44,52,96⟩,⟨48,50,98⟩,⟨42,63,105⟩,⟨34,78,112⟩,⟨36,77,113⟩,⟨38,76,114⟩,⟨40,75,115⟩,⟨43,73,116⟩,⟨45,72,117⟩,⟨47,71,118⟩,⟨9,111,120⟩,⟨11,110,121⟩,⟨13,109,122⟩,⟨15,108,123⟩,⟨17,107,124⟩,⟨19,106,125⟩,⟨22,104,126⟩,⟨26,102,128⟩,⟨28,101,129⟩,⟨30,100,130⟩,⟨32,99,131⟩,⟨6,97,103⟩,⟨8,119,127⟩,⟨24,46,70⟩],[],[⟨49,51⟩]⟩
  | 45 => ⟨[⟨10,75,85⟩,⟨12,74,86⟩,⟨14,73,87⟩,⟨16,72,88⟩,⟨18,71,89⟩,⟨20,70,90⟩,⟨22,69,91⟩,⟨27,66,93⟩,⟨29,65,94⟩,⟨31,64,95⟩,⟨33,63,96⟩,⟨35,62,97⟩,⟨37,61,98⟩,⟨39,60,99⟩,⟨41,59,100⟩,⟨43,58,101⟩,⟨45,57,102⟩,⟨23,80,103⟩,⟨48,56,104⟩,⟨50,55,105⟩,⟨52,54,106⟩,⟨46,68,114⟩,⟨40,83,123⟩,⟨42,82,124⟩,⟨44,81,125⟩,⟨47,79,126⟩,⟨49,78,127⟩,⟨53,76,129⟩,⟨9,121,130⟩,⟨11,120,131⟩,⟨13,119,132⟩,⟨15,118,133⟩,⟨17,117,134⟩,⟨24,113,137⟩,⟨26,112,138⟩,⟨28,111,139⟩,⟨30,110,140⟩,⟨32,109,141⟩,⟨34,108,142⟩,⟨36,107,143⟩,⟨25,67,92⟩,⟨8,128,136⟩,⟨6,116,122⟩,⟨38,77,115⟩,⟨51,84,135⟩],[],[⟨19,21⟩]⟩
  | 49 => ⟨[⟨12,80,92⟩,⟨14,79,93⟩,⟨16,78,94⟩,⟨18,77,95⟩,⟨20,76,96⟩,⟨22,75,97⟩,⟨24,74,98⟩,⟨27,72,99⟩,⟨29,71,100⟩,⟨31,70,101⟩,⟨33,69,102⟩,⟨35,68,103⟩,⟨37,67,104⟩,⟨39,66,105⟩,⟨41,65,106⟩,⟨43,64,107⟩,⟨45,63,108⟩,⟨47,62,109⟩,⟨49,61,110⟩,⟨25,86,111⟩,⟨52,60,112⟩,⟨54,59,113⟩,⟨56,58,114⟩,⟨42,90,132⟩,⟨46,88,134⟩,⟨48,87,135⟩,⟨51,85,136⟩,⟨53,84,137⟩,⟨55,83,138⟩,⟨57,82,139⟩,⟨9,131,140⟩,⟨11,130,141⟩,⟨13,129,142⟩,⟨15,128,143⟩,⟨17,127,144⟩,⟨19,126,145⟩,⟨21,125,146⟩,⟨23,124,147⟩,⟨26,122,148⟩,⟨28,121,149⟩,⟨30,120,150⟩,⟨32,119,151⟩,⟨34,118,152⟩,⟨36,117,153⟩,⟨38,116,154⟩,⟨40,115,155⟩,⟨6,44,50⟩,⟨8,73,81⟩,⟨10,123,133⟩],[],[⟨89,91⟩]⟩
  | 52 => trade (MixedTable.originalPrefix 6 52) [0,9,13] [⟨16,80,96⟩,⟨6,95,101⟩,⟨20,82,102⟩] [⟨115,117⟩]
  | 53 => ⟨[⟨12,86,98⟩,⟨14,85,99⟩,⟨16,84,100⟩,⟨18,83,101⟩,⟨20,82,102⟩,⟨22,81,103⟩,⟨24,80,104⟩,⟨26,79,105⟩,⟨31,76,107⟩,⟨35,74,109⟩,⟨37,73,110⟩,⟨39,72,111⟩,⟨41,71,112⟩,⟨43,70,113⟩,⟨47,68,115⟩,⟨53,65,118⟩,⟨27,92,119⟩,⟨56,64,120⟩,⟨58,63,121⟩,⟨60,62,122⟩,⟨54,78,132⟩,⟨48,95,143⟩,⟨50,94,144⟩,⟨52,93,145⟩,⟨55,91,146⟩,⟨59,89,148⟩,⟨61,88,149⟩,⟨9,141,150⟩,⟨11,140,151⟩,⟨13,139,152⟩,⟨15,138,153⟩,⟨17,137,154⟩,⟨19,136,155⟩,⟨21,135,156⟩,⟨23,134,157⟩,⟨25,133,158⟩,⟨28,131,159⟩,⟨30,130,160⟩,⟨32,129,161⟩,⟨34,128,162⟩,⟨36,127,163⟩,⟨38,126,164⟩,⟨40,125,165⟩,⟨42,124,166⟩,⟨44,123,167⟩,⟨51,66,117⟩,⟨33,114,147⟩,⟨6,90,96⟩,⟨8,108,116⟩,⟨49,57,106⟩,⟨29,46,75⟩,⟨45,97,142⟩,⟨10,77,87⟩],[],[⟨67,69⟩]⟩
  | 57 => ⟨[⟨10,93,103⟩,⟨12,92,104⟩,⟨14,91,105⟩,⟨16,90,106⟩,⟨18,89,107⟩,⟨20,88,108⟩,⟨22,87,109⟩,⟨24,86,110⟩,⟨26,85,111⟩,⟨28,84,112⟩,⟨31,82,113⟩,⟨33,81,114⟩,⟨35,80,115⟩,⟨37,79,116⟩,⟨39,78,117⟩,⟨41,77,118⟩,⟨43,76,119⟩,⟨45,75,120⟩,⟨47,74,121⟩,⟨49,73,122⟩,⟨51,72,123⟩,⟨53,71,124⟩,⟨55,70,125⟩,⟨57,69,126⟩,⟨60,68,128⟩,⟨62,67,129⟩,⟨64,66,130⟩,⟨58,83,141⟩,⟨50,102,152⟩,⟨52,101,153⟩,⟨54,100,154⟩,⟨56,99,155⟩,⟨59,97,156⟩,⟨61,96,157⟩,⟨63,95,158⟩,⟨65,94,159⟩,⟨9,151,160⟩,⟨11,150,161⟩,⟨13,149,162⟩,⟨15,148,163⟩,⟨17,147,164⟩,⟨19,146,165⟩,⟨21,145,166⟩,⟨23,144,167⟩,⟨25,143,168⟩,⟨30,140,170⟩,⟨32,139,171⟩,⟨34,138,172⟩,⟨36,137,173⟩,⟨38,136,174⟩,⟨40,135,175⟩,⟨42,134,176⟩,⟨46,132,178⟩,⟨48,131,179⟩,⟨6,127,133⟩,⟨8,169,177⟩,⟨44,98,142⟩],[],[⟨27,29⟩]⟩
  | 60 => trade (MixedTable.originalPrefix 6 60) [5,11,52,55] [⟨18,168,186⟩,⟨62,122,184⟩,⟨59,112,171⟩,⟨12,94,106⟩] [⟨181,183⟩]
  | 61 => ⟨[⟨10,99,109⟩,⟨12,98,110⟩,⟨14,97,111⟩,⟨16,96,112⟩,⟨18,95,113⟩,⟨20,94,114⟩,⟨22,93,115⟩,⟨24,92,116⟩,⟨26,91,117⟩,⟨28,90,118⟩,⟨30,89,119⟩,⟨33,87,120⟩,⟨37,85,122⟩,⟨41,83,124⟩,⟨45,81,126⟩,⟨47,80,127⟩,⟨49,79,128⟩,⟨53,77,130⟩,⟨55,76,131⟩,⟨59,74,133⟩,⟨61,73,134⟩,⟨31,104,135⟩,⟨64,72,136⟩,⟨66,71,137⟩,⟨68,70,138⟩,⟨62,88,150⟩,⟨54,108,162⟩,⟨56,107,163⟩,⟨60,105,165⟩,⟨63,103,166⟩,⟨65,102,167⟩,⟨67,101,168⟩,⟨69,100,169⟩,⟨9,161,170⟩,⟨11,160,171⟩,⟨13,159,172⟩,⟨15,158,173⟩,⟨17,157,174⟩,⟨19,156,175⟩,⟨21,155,176⟩,⟨23,154,177⟩,⟨25,153,178⟩,⟨27,152,179⟩,⟨29,151,180⟩,⟨32,149,181⟩,⟨34,148,182⟩,⟨36,147,183⟩,⟨38,146,184⟩,⟨40,145,185⟩,⟨42,144,186⟩,⟨44,143,187⟩,⟨46,142,188⟩,⟨48,141,189⟩,⟨50,140,190⟩,⟨52,139,191⟩,⟨57,75,132⟩,⟨58,106,164⟩,⟨6,78,84⟩,⟨35,51,86⟩,⟨8,121,129⟩,⟨39,43,82⟩],[],[⟨123,125⟩]⟩
  | 64 => trade (MixedTable.originalPrefix 6 64) [4,31,53] [⟨60,94,154⟩,⟨11,145,156⟩,⟨38,83,121⟩] [⟨181,183⟩]
  | 65 => ⟨[⟨10,105,115⟩,⟨12,104,116⟩,⟨14,103,117⟩,⟨16,102,118⟩,⟨18,101,119⟩,⟨20,100,120⟩,⟨22,99,121⟩,⟨24,98,122⟩,⟨26,97,123⟩,⟨28,96,124⟩,⟨30,95,125⟩,⟨32,94,126⟩,⟨35,92,127⟩,⟨37,91,128⟩,⟨39,90,129⟩,⟨41,89,130⟩,⟨43,88,131⟩,⟨45,87,132⟩,⟨47,86,133⟩,⟨49,85,134⟩,⟨53,83,136⟩,⟨55,82,137⟩,⟨57,81,138⟩,⟨61,79,140⟩,⟨63,78,141⟩,⟨65,77,142⟩,⟨68,76,144⟩,⟨70,75,145⟩,⟨72,74,146⟩,⟨66,93,159⟩,⟨58,114,172⟩,⟨60,113,173⟩,⟨62,112,174⟩,⟨64,111,175⟩,⟨67,109,176⟩,⟨69,108,177⟩,⟨71,107,178⟩,⟨73,106,179⟩,⟨9,171,180⟩,⟨11,170,181⟩,⟨13,169,182⟩,⟨15,168,183⟩,⟨17,167,184⟩,⟨21,165,186⟩,⟨25,163,188⟩,⟨29,161,190⟩,⟨31,160,191⟩,⟨34,158,192⟩,⟨36,157,193⟩,⟨38,156,194⟩,⟨40,155,195⟩,⟨42,154,196⟩,⟨44,153,197⟩,⟨46,152,198⟩,⟨48,151,199⟩,⟨50,150,200⟩,⟨52,149,201⟩,⟨54,148,202⟩,⟨56,147,203⟩,⟨6,27,33⟩,⟨51,59,110⟩,⟨8,135,143⟩,⟨19,166,185⟩,⟨80,84,164⟩,⟨23,139,162⟩],[],[⟨187,189⟩]⟩
  | 69 => ⟨[⟨10,111,121⟩,⟨12,110,122⟩,⟨14,109,123⟩,⟨16,108,124⟩,⟨18,107,125⟩,⟨20,106,126⟩,⟨22,105,127⟩,⟨24,104,128⟩,⟨28,102,130⟩,⟨30,101,131⟩,⟨32,100,132⟩,⟨34,99,133⟩,⟨37,97,134⟩,⟨39,96,135⟩,⟨43,94,137⟩,⟨45,93,138⟩,⟨47,92,139⟩,⟨49,91,140⟩,⟨51,90,141⟩,⟨53,89,142⟩,⟨55,88,143⟩,⟨57,87,144⟩,⟨59,86,145⟩,⟨61,85,146⟩,⟨63,84,147⟩,⟨65,83,148⟩,⟨67,82,149⟩,⟨69,81,150⟩,⟨35,116,151⟩,⟨72,80,152⟩,⟨74,79,153⟩,⟨76,78,154⟩,⟨70,98,168⟩,⟨64,119,183⟩,⟨66,118,184⟩,⟨68,117,185⟩,⟨71,115,186⟩,⟨73,114,187⟩,⟨77,112,189⟩,⟨9,181,190⟩,⟨11,180,191⟩,⟨13,179,192⟩,⟨15,178,193⟩,⟨17,177,194⟩,⟨23,174,197⟩,⟨25,173,198⟩,⟨27,172,199⟩,⟨29,171,200⟩,⟨31,170,201⟩,⟨33,169,202⟩,⟨36,167,203⟩,⟨38,166,204⟩,⟨42,164,206⟩,⟨44,163,207⟩,⟨46,162,208⟩,⟨50,160,210⟩,⟨52,159,211⟩,⟨54,158,212⟩,⟨56,157,213⟩,⟨58,156,214⟩,⟨60,155,215⟩,⟨26,103,129⟩,⟨41,95,136⟩,⟨40,165,205⟩,⟨8,188,196⟩,⟨6,176,182⟩,⟨62,113,175⟩,⟨48,161,209⟩,⟨75,120,195⟩],[],[⟨19,21⟩]⟩
  | 73 => ⟨[⟨12,116,128⟩,⟨14,115,129⟩,⟨16,114,130⟩,⟨18,113,131⟩,⟨20,112,132⟩,⟨22,111,133⟩,⟨24,110,134⟩,⟨26,109,135⟩,⟨28,108,136⟩,⟨30,107,137⟩,⟨32,106,138⟩,⟨41,101,142⟩,⟨43,100,143⟩,⟨45,99,144⟩,⟨47,98,145⟩,⟨49,97,146⟩,⟨51,96,147⟩,⟨53,95,148⟩,⟨55,94,149⟩,⟨57,93,150⟩,⟨59,92,151⟩,⟨61,91,152⟩,⟨63,90,153⟩,⟨67,88,155⟩,⟨69,87,156⟩,⟨71,86,157⟩,⟨73,85,158⟩,⟨37,122,159⟩,⟨76,84,160⟩,⟨78,83,161⟩,⟨80,82,162⟩,⟨74,103,177⟩,⟨66,126,192⟩,⟨70,124,194⟩,⟨72,123,195⟩,⟨75,121,196⟩,⟨77,120,197⟩,⟨81,118,199⟩,⟨9,191,200⟩,⟨11,190,201⟩,⟨13,189,202⟩,⟨15,188,203⟩,⟨17,187,204⟩,⟨19,186,205⟩,⟨23,184,207⟩,⟨25,183,208⟩,⟨27,182,209⟩,⟨29,181,210⟩,⟨31,180,211⟩,⟨33,179,212⟩,⟨35,178,213⟩,⟨38,176,214⟩,⟨40,175,215⟩,⟨42,174,216⟩,⟨46,172,218⟩,⟨48,171,219⟩,⟨50,170,220⟩,⟨52,169,221⟩,⟨54,168,222⟩,⟨58,166,224⟩,⟨60,165,225⟩,⟨62,164,226⟩,⟨64,163,227⟩,⟨56,117,173⟩,⟨6,217,223⟩,⟨10,79,89⟩,⟨34,105,139⟩,⟨36,68,104⟩,⟨21,119,140⟩,⟨8,198,206⟩,⟨44,141,185⟩,⟨39,154,193⟩,⟨65,102,167⟩],[],[⟨125,127⟩]⟩
  | 77 => ⟨[⟨10,123,133⟩,⟨12,122,134⟩,⟨14,121,135⟩,⟨16,120,136⟩,⟨18,119,137⟩,⟨20,118,138⟩,⟨22,117,139⟩,⟨24,116,140⟩,⟨26,115,141⟩,⟨28,114,142⟩,⟨30,113,143⟩,⟨32,112,144⟩,⟨34,111,145⟩,⟨36,110,146⟩,⟨38,109,147⟩,⟨41,107,148⟩,⟨43,106,149⟩,⟨45,105,150⟩,⟨47,104,151⟩,⟨49,103,152⟩,⟨51,102,153⟩,⟨53,101,154⟩,⟨55,100,155⟩,⟨57,99,156⟩,⟨59,98,157⟩,⟨61,97,158⟩,⟨63,96,159⟩,⟨69,93,162⟩,⟨71,92,163⟩,⟨75,90,165⟩,⟨77,89,166⟩,⟨39,128,167⟩,⟨80,88,168⟩,⟨82,87,169⟩,⟨78,108,186⟩,⟨70,132,202⟩,⟨72,131,203⟩,⟨76,129,205⟩,⟨79,127,206⟩,⟨81,126,207⟩,⟨83,125,208⟩,⟨85,124,209⟩,⟨9,201,210⟩,⟨11,200,211⟩,⟨15,198,213⟩,⟨19,196,215⟩,⟨23,194,217⟩,⟨25,193,218⟩,⟨27,192,219⟩,⟨29,191,220⟩,⟨31,190,221⟩,⟨33,189,222⟩,⟨35,188,223⟩,⟨37,187,224⟩,⟨40,185,225⟩,⟨42,184,226⟩,⟨44,183,227⟩,⟨46,182,228⟩,⟨48,181,229⟩,⟨50,180,230⟩,⟨52,179,231⟩,⟨54,178,232⟩,⟨56,177,233⟩,⟨58,176,234⟩,⟨60,175,235⟩,⟨62,174,236⟩,⟨64,173,237⟩,⟨66,172,238⟩,⟨68,171,239⟩,⟨6,164,170⟩,⟨17,74,91⟩,⟨84,130,214⟩,⟨8,204,212⟩,⟨13,73,86⟩,⟨21,195,216⟩,⟨65,95,160⟩,⟨67,94,161⟩],[],[⟨197,199⟩]⟩
  | 81 => ⟨[⟨10,129,139⟩,⟨12,128,140⟩,⟨14,127,141⟩,⟨16,126,142⟩,⟨18,125,143⟩,⟨20,124,144⟩,⟨22,123,145⟩,⟨26,121,147⟩,⟨28,120,148⟩,⟨30,119,149⟩,⟨32,118,150⟩,⟨34,117,151⟩,⟨36,116,152⟩,⟨38,115,153⟩,⟨40,114,154⟩,⟨43,112,155⟩,⟨45,111,156⟩,⟨47,110,157⟩,⟨49,109,158⟩,⟨51,108,159⟩,⟨57,105,162⟩,⟨59,104,163⟩,⟨61,103,164⟩,⟨63,102,165⟩,⟨67,100,167⟩,⟨69,99,168⟩,⟨71,98,169⟩,⟨73,97,170⟩,⟨75,96,171⟩,⟨77,95,172⟩,⟨81,93,174⟩,⟨41,134,175⟩,⟨84,92,176⟩,⟨86,91,177⟩,⟨88,90,178⟩,⟨82,113,195⟩,⟨74,138,212⟩,⟨76,137,213⟩,⟨78,136,214⟩,⟨80,135,215⟩,⟨83,133,216⟩,⟨85,132,217⟩,⟨87,131,218⟩,⟨89,130,219⟩,⟨9,211,220⟩,⟨13,209,222⟩,⟨17,207,224⟩,⟨19,206,225⟩,⟨21,205,226⟩,⟨23,204,227⟩,⟨25,203,228⟩,⟨27,202,229⟩,⟨29,201,230⟩,⟨33,199,232⟩,⟨35,198,233⟩,⟨37,197,234⟩,⟨39,196,235⟩,⟨42,194,236⟩,⟨46,192,238⟩,⟨48,191,239⟩,⟨50,190,240⟩,⟨54,188,242⟩,⟨56,187,243⟩,⟨58,186,244⟩,⟨60,185,245⟩,⟨62,184,246⟩,⟨64,183,247⟩,⟨66,182,248⟩,⟨68,181,249⟩,⟨70,180,250⟩,⟨72,179,251⟩,⟨79,94,173⟩,⟨24,122,146⟩,⟨15,193,208⟩,⟨6,231,237⟩,⟨8,44,52⟩,⟨31,210,241⟩,⟨11,189,200⟩,⟨65,101,166⟩,⟨53,107,160⟩,⟨55,106,161⟩],[],[⟨221,223⟩]⟩
  | 85 => ⟨[⟨10,135,145⟩,⟨12,134,146⟩,⟨14,133,147⟩,⟨16,132,148⟩,⟨18,131,149⟩,⟨20,130,150⟩,⟨22,129,151⟩,⟨24,128,152⟩,⟨26,127,153⟩,⟨30,125,155⟩,⟨32,124,156⟩,⟨36,122,158⟩,⟨38,121,159⟩,⟨40,120,160⟩,⟨42,119,161⟩,⟨47,116,163⟩,⟨49,115,164⟩,⟨51,114,165⟩,⟨53,113,166⟩,⟨55,112,167⟩,⟨59,110,169⟩,⟨61,109,170⟩,⟨63,108,171⟩,⟨65,107,172⟩,⟨67,106,173⟩,⟨69,105,174⟩,⟨71,104,175⟩,⟨73,103,176⟩,⟨75,102,177⟩,⟨77,101,178⟩,⟨79,100,179⟩,⟨81,99,180⟩,⟨83,98,181⟩,⟨88,96,184⟩,⟨90,95,185⟩,⟨92,94,186⟩,⟨86,118,204⟩,⟨78,144,222⟩,⟨80,143,223⟩,⟨82,142,224⟩,⟨84,141,225⟩,⟨87,139,226⟩,⟨89,138,227⟩,⟨91,137,228⟩,⟨93,136,229⟩,⟨9,221,230⟩,⟨11,220,231⟩,⟨13,219,232⟩,⟨15,218,233⟩,⟨17,217,234⟩,⟨19,216,235⟩,⟨21,215,236⟩,⟨23,214,237⟩,⟨25,213,238⟩,⟨27,212,239⟩,⟨29,211,240⟩,⟨31,210,241⟩,⟨33,209,242⟩,⟨35,208,243⟩,⟨37,207,244⟩,⟨39,206,245⟩,⟨41,205,246⟩,⟨44,203,247⟩,⟨46,202,248⟩,⟨48,201,249⟩,⟨50,200,250⟩,⟨52,199,251⟩,⟨54,198,252⟩,⟨56,197,253⟩,⟨58,196,254⟩,⟨60,195,255⟩,⟨62,194,256⟩,⟨64,193,257⟩,⟨66,192,258⟩,⟨68,191,259⟩,⟨70,190,260⟩,⟨72,189,261⟩,⟨74,188,262⟩,⟨76,187,263⟩,⟨8,154,162⟩,⟨57,126,183⟩,⟨85,97,182⟩,⟨6,111,117⟩,⟨28,140,168⟩,⟨34,123,157⟩],[],[⟨43,45⟩]⟩
  | 89 => ⟨[⟨10,141,151⟩,⟨12,140,152⟩,⟨14,139,153⟩,⟨16,138,154⟩,⟨18,137,155⟩,⟨20,136,156⟩,⟨22,135,157⟩,⟨24,134,158⟩,⟨26,133,159⟩,⟨28,132,160⟩,⟨30,131,161⟩,⟨32,130,162⟩,⟨34,129,163⟩,⟨36,128,164⟩,⟨38,127,165⟩,⟨42,125,167⟩,⟨44,124,168⟩,⟨47,122,169⟩,⟨49,121,170⟩,⟨51,120,171⟩,⟨53,119,172⟩,⟨55,118,173⟩,⟨57,117,174⟩,⟨59,116,175⟩,⟨61,115,176⟩,⟨63,114,177⟩,⟨65,113,178⟩,⟨67,112,179⟩,⟨69,111,180⟩,⟨71,110,181⟩,⟨73,109,182⟩,⟨75,108,183⟩,⟨77,107,184⟩,⟨79,106,185⟩,⟨81,105,186⟩,⟨83,104,187⟩,⟨85,103,188⟩,⟨87,102,189⟩,⟨89,101,190⟩,⟨45,146,191⟩,⟨92,100,192⟩,⟨94,99,193⟩,⟨90,123,213⟩,⟨82,150,232⟩,⟨86,148,234⟩,⟨88,147,235⟩,⟨93,144,237⟩,⟨95,143,238⟩,⟨9,231,240⟩,⟨11,230,241⟩,⟨13,229,242⟩,⟨15,228,243⟩,⟨17,227,244⟩,⟨23,224,247⟩,⟨25,223,248⟩,⟨29,221,250⟩,⟨31,220,251⟩,⟨35,218,253⟩,⟨37,217,254⟩,⟨39,216,255⟩,⟨41,215,256⟩,⟨43,214,257⟩,⟨46,212,258⟩,⟨48,211,259⟩,⟨50,210,260⟩,⟨52,209,261⟩,⟨56,207,263⟩,⟨58,206,264⟩,⟨60,205,265⟩,⟨62,204,266⟩,⟨64,203,267⟩,⟨66,202,268⟩,⟨68,201,269⟩,⟨70,200,270⟩,⟨72,199,271⟩,⟨74,198,272⟩,⟨76,197,273⟩,⟨78,196,274⟩,⟨80,195,275⟩,⟨96,98,194⟩,⟨54,208,262⟩,⟨27,222,249⟩,⟨8,225,233⟩,⟨33,219,252⟩,⟨84,142,226⟩,⟨97,149,246⟩,⟨6,239,245⟩,⟨91,145,236⟩,⟨40,126,166⟩],[],[⟨19,21⟩]⟩
  | 93 => ⟨[⟨10,147,157⟩,⟨12,146,158⟩,⟨14,145,159⟩,⟨16,144,160⟩,⟨18,143,161⟩,⟨20,142,162⟩,⟨22,141,163⟩,⟨24,140,164⟩,⟨28,138,166⟩,⟨30,137,167⟩,⟨32,136,168⟩,⟨34,135,169⟩,⟨36,134,170⟩,⟨38,133,171⟩,⟨40,132,172⟩,⟨42,131,173⟩,⟨44,130,174⟩,⟨46,129,175⟩,⟨49,127,176⟩,⟨51,126,177⟩,⟨53,125,178⟩,⟨57,123,180⟩,⟨59,122,181⟩,⟨61,121,182⟩,⟨63,120,183⟩,⟨65,119,184⟩,⟨67,118,185⟩,⟨69,117,186⟩,⟨71,116,187⟩,⟨73,115,188⟩,⟨75,114,189⟩,⟨79,112,191⟩,⟨81,111,192⟩,⟨83,110,193⟩,⟨85,109,194⟩,⟨87,108,195⟩,⟨89,107,196⟩,⟨91,106,197⟩,⟨93,105,198⟩,⟨47,152,199⟩,⟨96,104,200⟩,⟨98,103,201⟩,⟨100,102,202⟩,⟨94,128,222⟩,⟨90,154,244⟩,⟨95,151,246⟩,⟨97,150,247⟩,⟨99,149,248⟩,⟨9,241,250⟩,⟨13,239,252⟩,⟨15,238,253⟩,⟨17,237,254⟩,⟨19,236,255⟩,⟨21,235,256⟩,⟨23,234,257⟩,⟨25,233,258⟩,⟨27,232,259⟩,⟨29,231,260⟩,⟨31,230,261⟩,⟨33,229,262⟩,⟨35,228,263⟩,⟨37,227,264⟩,⟨39,226,265⟩,⟨41,225,266⟩,⟨43,224,267⟩,⟨45,223,268⟩,⟨48,221,269⟩,⟨50,220,270⟩,⟨52,219,271⟩,⟨54,218,272⟩,⟨56,217,273⟩,⟨58,216,274⟩,⟨60,215,275⟩,⟨62,214,276⟩,⟨66,212,278⟩,⟨68,211,279⟩,⟨70,210,280⟩,⟨72,209,281⟩,⟨74,208,282⟩,⟨76,207,283⟩,⟨80,205,285⟩,⟨82,204,286⟩,⟨84,203,287⟩,⟨78,206,284⟩,⟨64,213,277⟩,⟨8,148,156⟩,⟨101,139,240⟩,⟨26,153,179⟩,⟨55,190,245⟩,⟨6,86,92⟩,⟨11,113,124⟩,⟨88,155,243⟩,⟨77,165,242⟩],[],[⟨249,251⟩]⟩
  | 97 => ⟨[⟨10,242,252⟩,⟨14,240,254⟩,⟨18,238,256⟩,⟨20,237,257⟩,⟨22,236,258⟩,⟨26,234,260⟩,⟨28,233,261⟩,⟨32,231,263⟩,⟨34,230,264⟩,⟨36,229,265⟩,⟨38,228,266⟩,⟨42,226,268⟩,⟨44,225,269⟩,⟨46,224,270⟩,⟨48,223,271⟩,⟨51,222,273⟩,⟨53,221,274⟩,⟨55,220,275⟩,⟨59,218,277⟩,⟨61,217,278⟩,⟨63,216,279⟩,⟨65,215,280⟩,⟨67,214,281⟩,⟨69,213,282⟩,⟨71,212,283⟩,⟨73,211,284⟩,⟨77,209,286⟩,⟨79,208,287⟩,⟨81,207,288⟩,⟨83,206,289⟩,⟨85,205,290⟩,⟨87,204,291⟩,⟨89,203,292⟩,⟨91,202,293⟩,⟨93,201,294⟩,⟨95,200,295⟩,⟨97,199,296⟩,⟨49,198,247⟩,⟨102,196,298⟩,⟨104,195,299⟩,⟨98,174,272⟩,⟨90,153,243⟩,⟨92,152,244⟩,⟨94,151,245⟩,⟨96,150,246⟩,⟨99,149,248⟩,⟨101,148,249⟩,⟨103,147,250⟩,⟨105,146,251⟩,⟨9,145,154⟩,⟨11,144,155⟩,⟨13,143,156⟩,⟨15,142,157⟩,⟨17,141,158⟩,⟨19,140,159⟩,⟨21,139,160⟩,⟨23,138,161⟩,⟨25,137,162⟩,⟨27,136,163⟩,⟨29,135,164⟩,⟨31,134,165⟩,⟨33,133,166⟩,⟨35,132,167⟩,⟨37,131,168⟩,⟨39,130,169⟩,⟨41,129,170⟩,⟨43,128,171⟩,⟨45,127,172⟩,⟨47,126,173⟩,⟨50,125,175⟩,⟨52,124,176⟩,⟨54,123,177⟩,⟨56,122,178⟩,⟨58,121,179⟩,⟨60,120,180⟩,⟨62,119,181⟩,⟨64,118,182⟩,⟨66,117,183⟩,⟨68,116,184⟩,⟨70,115,185⟩,⟨72,114,186⟩,⟨74,113,187⟩,⟨76,112,188⟩,⟨78,111,189⟩,⟨80,110,190⟩,⟨82,109,191⟩,⟨84,108,192⟩,⟨86,107,193⟩,⟨88,106,194⟩,⟨75,210,285⟩,⟨57,219,276⟩,⟨100,197,297⟩,⟨30,232,262⟩,⟨6,235,241⟩,⟨12,227,239⟩,⟨16,24,40⟩,⟨8,259,267⟩],[],[⟨253,255⟩]⟩
  | _ => MixedTable.originalPrefix 6 t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem big (t : ℕ) (lo : 2*6-4<t) (bound : bounded 6 t) :
    Certificate 0 6 t 0 2 := by
  by_cases edit : t=12 ∨ t=13 ∨ t=17 ∨ t=20 ∨ t=21 ∨ t=24 ∨ t=25 ∨ t=28 ∨ t=29 ∨ t=32 ∨ t=33 ∨ t=37 ∨ t=41 ∨ t=45 ∨ t=49 ∨ t=52 ∨ t=53 ∨ t=57 ∨ t=60 ∨ t=61 ∨ t=64 ∨ t=65 ∨ t=69 ∨ t=73 ∨ t=77 ∨ t=81 ∨ t=85 ∨ t=89 ∨ t=93 ∨ t=97
  · refine ⟨boundedPlan t,MixedPlan.valid_of_check ?_,?_⟩ <;> rcases edit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have left : t=9 ∨ t=10 ∨ t=11 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=22 ∨ t=23 ∨ t=26 ∨ t=27 ∨ t=30 ∨ t=31 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=48 ∨ t=50 ∨ t=51 ∨ t=54 ∨ t=55 ∨ t=56 ∨ t=58 ∨ t=59 ∨ t=62 ∨ t=63 ∨ t=66 ∨ t=67 ∨ t=68 ∨ t=70 ∨ t=71 ∨ t=72 ∨ t=74 ∨ t=75 ∨ t=76 ∨ t=78 ∨ t=79 ∨ t=82 ∨ t=83 ∨ t=86 ∨ t=90 := by
      simp only [bounded,seed] at bound
      split_ifs at bound <;> omega
    refine ⟨MixedTable.originalPrefix 6 t,MixedPlan.valid_of_check ?_,?_⟩ <;> rcases left with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem c0_1_2_0 : Certificate 0 6 0 1 2 := by
  refine ⟨⟨[],[⟨6,12,8,10⟩],[⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_6_0 : Certificate 0 6 1 0 6 := by
  refine ⟨⟨[⟨6,8,14⟩],[],[⟨13,15⟩,⟨11,12⟩,⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_1_2_0 : Certificate 0 6 1 1 2 := by
  refine ⟨⟨[⟨6,8,14⟩],[⟨10,15,12,13⟩],[⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_6_0 : Certificate 0 6 2 0 6 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,9,17⟩],[],[⟨10,11⟩,⟨15,16⟩,⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_1_2_0 : Certificate 0 6 2 1 2 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,10,18⟩],[⟨11,17,12,16⟩],[⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_6_0 : Certificate 0 6 3 0 6 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,9,17⟩,⟨10,11,21⟩],[],[⟨15,16⟩,⟨13,14⟩,⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_1_2_0 : Certificate 0 6 3 1 2 := by
  refine ⟨⟨[⟨6,14,20⟩,⟨8,13,21⟩,⟨9,10,19⟩],[⟨15,18,16,17⟩],[⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_6_0 : Certificate 0 6 4 0 6 := by
  refine ⟨⟨[⟨6,10,16⟩,⟨11,13,24⟩,⟨8,12,20⟩,⟨9,14,23⟩],[],[⟨18,19⟩,⟨15,17⟩,⟨21,22⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_1_2_0 : Certificate 0 6 4 1 2 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨9,15,24⟩,⟨8,14,22⟩,⟨10,11,21⟩],[⟨13,23,16,20⟩],[⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_4_0 : Certificate 0 6 5 0 4 := by
  refine ⟨⟨[⟨8,16,24⟩,⟨6,14,20⟩,⟨10,15,25⟩,⟨9,13,22⟩,⟨11,12,23⟩],[],[⟨17,18⟩,⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_1_2_0 : Certificate 0 6 5 1 2 := by
  refine ⟨⟨[⟨6,15,21⟩,⟨8,19,27⟩,⟨9,17,26⟩,⟨10,12,22⟩,⟨11,13,24⟩],[⟨14,20,16,18⟩],[⟨23,25⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_4_0 : Certificate 0 6 6 0 4 := by
  refine ⟨⟨[⟨11,17,28⟩,⟨9,18,27⟩,⟨12,14,26⟩,⟨6,16,22⟩,⟨8,13,21⟩,⟨10,15,25⟩],[],[⟨19,20⟩,⟨23,24⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_3_2_0 : Certificate 0 6 6 3 2 := by
  refine ⟨⟨[⟨12,16,28⟩,⟨9,23,32⟩,⟨17,18,35⟩,⟨8,26,34⟩,⟨10,11,21⟩,⟨13,14,27⟩],[⟨6,33,19,20⟩,⟨30,38,31,37⟩,⟨15,36,22,29⟩],[⟨24,25⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_4_0 : Certificate 0 6 7 0 4 := by
  refine ⟨⟨[⟨8,16,24⟩,⟨6,22,28⟩,⟨11,15,26⟩,⟨13,14,27⟩,⟨12,18,30⟩,⟨9,20,29⟩,⟨10,21,31⟩],[],[⟨23,25⟩,⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_1_2_0 : Certificate 0 6 7 1 2 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,25,33⟩,⟨13,19,32⟩,⟨10,20,30⟩,⟨14,17,31⟩,⟨12,16,28⟩,⟨11,18,29⟩],[⟨21,27,22,26⟩],[⟨23,24⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_4_0 : Certificate 0 6 8 0 4 := by
  refine ⟨⟨[⟨11,15,26⟩,⟨9,19,28⟩,⟨6,21,27⟩,⟨12,17,29⟩,⟨16,18,34⟩,⟨13,20,33⟩,⟨10,14,24⟩,⟨8,22,30⟩],[],[⟨23,25⟩,⟨31,32⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_1_2_0 : Certificate 0 6 8 1 2 := by
  refine ⟨⟨[⟨6,16,22⟩,⟨9,19,28⟩,⟨12,18,30⟩,⟨15,20,35⟩,⟨8,17,25⟩,⟨13,14,27⟩,⟨10,23,33⟩,⟨11,21,32⟩],[⟨24,36,26,34⟩],[⟨29,31⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_2_24 : Certificate 24 6 1 0 2 := by
  refine ⟨⟨[⟨6,8,10⟩],[],[⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_3_26 : Certificate 26 6 1 0 3 := by
  refine ⟨⟨[⟨6,8,12⟩],[],[⟨9,10⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_4_28 : Certificate 28 6 1 0 4 := by
  refine ⟨⟨[⟨6,10,12⟩],[],[⟨8,9⟩,⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_5_30 : Certificate 30 6 1 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩],[],[⟨9,10⟩,⟨11,12⟩,⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_2_30 : Certificate 30 6 2 0 2 := by
  refine ⟨⟨[⟨6,10,14⟩,⟨8,9,13⟩],[],[⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_3_32 : Certificate 32 6 2 0 3 := by
  refine ⟨⟨[⟨6,8,14⟩,⟨9,10,13⟩],[],[⟨11,12⟩,⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_4_34 : Certificate 34 6 2 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩,⟨9,12,13⟩],[],[⟨15,16⟩,⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_5_36 : Certificate 36 6 2 0 5 := by
  refine ⟨⟨[⟨6,13,17⟩,⟨10,12,14⟩],[],[⟨8,9⟩,⟨15,16⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_2_36 : Certificate 36 6 3 0 2 := by
  refine ⟨⟨[⟨6,14,16⟩,⟨8,9,17⟩,⟨10,11,15⟩],[],[⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_3_38 : Certificate 38 6 3 0 3 := by
  refine ⟨⟨[⟨10,12,16⟩,⟨9,11,18⟩,⟨6,8,14⟩],[],[⟨13,0⟩,⟨15,0⟩,⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_4_40 : Certificate 40 6 3 0 4 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,15,17⟩,⟨10,14,16⟩],[],[⟨9,13⟩,⟨11,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_5_42 : Certificate 42 6 3 0 5 := by
  refine ⟨⟨[⟨6,14,20⟩,⟨9,10,19⟩,⟨8,16,18⟩],[],[⟨12,13⟩,⟨15,17⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_2_42 : Certificate 42 6 4 0 2 := by
  refine ⟨⟨[⟨11,12,19⟩,⟨8,14,20⟩,⟨6,10,16⟩,⟨9,15,18⟩],[],[⟨13,0⟩,⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_3_44 : Certificate 44 6 4 0 3 := by
  refine ⟨⟨[⟨8,16,20⟩,⟨6,12,18⟩,⟨10,11,21⟩,⟨13,14,17⟩],[],[⟨9,0⟩,⟨15,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_4_46 : Certificate 46 6 4 0 4 := by
  refine ⟨⟨[⟨10,14,22⟩,⟨6,15,21⟩,⟨11,16,19⟩,⟨8,18,20⟩],[],[⟨12,13⟩,⟨9,17⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_5_48 : Certificate 48 6 4 0 5 := by
  refine ⟨⟨[⟨13,17,18⟩,⟨8,12,20⟩,⟨14,15,19⟩,⟨6,10,16⟩],[],[⟨9,11⟩,⟨21,22⟩,⟨23,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_2_48 : Certificate 48 6 5 0 2 := by
  refine ⟨⟨[⟨14,16,18⟩,⟨6,11,17⟩,⟨9,13,22⟩,⟨10,15,23⟩,⟨8,12,20⟩],[],[⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_3_50 : Certificate 50 6 5 0 3 := by
  refine ⟨⟨[⟨11,17,22⟩,⟨10,19,21⟩,⟨13,14,23⟩,⟨8,12,20⟩,⟨6,18,24⟩],[],[⟨15,16⟩,⟨9,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_2_54 : Certificate 54 6 6 0 2 := by
  refine ⟨⟨[⟨14,16,24⟩,⟨6,15,21⟩,⟨9,13,22⟩,⟨10,18,26⟩,⟨8,17,25⟩,⟨11,12,23⟩],[],[⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_3_56 : Certificate 56 6 6 0 3 := by
  refine ⟨⟨[⟨13,16,27⟩,⟨12,18,26⟩,⟨6,9,15⟩,⟨8,23,25⟩,⟨10,14,24⟩,⟨17,19,20⟩],[],[⟨21,22⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_1_2_62 : Certificate 62 6 6 1 2 := by
  refine ⟨⟨[⟨15,21,26⟩,⟨10,17,27⟩,⟨11,18,29⟩,⟨19,20,23⟩,⟨12,16,28⟩,⟨8,24,30⟩],[⟨6,25,9,22⟩],[⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_1_3_64 : Certificate 64 6 6 1 3 := by
  refine ⟨⟨[⟨18,22,24⟩,⟨11,23,30⟩,⟨13,20,31⟩,⟨16,19,29⟩,⟨10,17,27⟩,⟨15,21,28⟩],[⟨6,14,8,12⟩],[⟨25,26⟩,⟨9,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_2_2_70 : Certificate 70 6 6 2 2 := by
  refine ⟨⟨[⟨12,20,32⟩,⟨19,22,29⟩,⟨14,17,31⟩,⟨16,24,30⟩,⟨9,18,27⟩,⟨13,15,28⟩],[⟨6,25,10,21⟩,⟨8,26,11,23⟩],[⟨33,34⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_2_3_72 : Certificate 72 6 6 2 3 := by
  refine ⟨⟨[⟨6,32,34⟩,⟨16,21,35⟩,⟨9,15,24⟩,⟨19,22,31⟩,⟨12,13,25⟩,⟨8,20,28⟩],[⟨23,33,27,29⟩,⟨10,30,14,26⟩],[⟨17,18⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_2_60 : Certificate 60 6 7 0 2 := by
  refine ⟨⟨[⟨8,16,24⟩,⟨10,18,28⟩,⟨12,13,25⟩,⟨14,19,27⟩,⟨11,15,26⟩,⟨9,20,29⟩,⟨6,17,23⟩],[],[⟨21,22⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_3_62 : Certificate 62 6 7 0 3 := by
  refine ⟨⟨[⟨8,16,24⟩,⟨18,21,23⟩,⟨6,11,17⟩,⟨9,26,27⟩,⟨10,22,30⟩,⟨12,13,25⟩,⟨14,20,28⟩],[],[⟨15,29⟩,⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_2_66 : Certificate 66 6 8 0 2 := by
  refine ⟨⟨[⟨9,16,25⟩,⟨10,24,32⟩,⟨19,20,27⟩,⟨8,18,26⟩,⟨11,17,28⟩,⟨12,23,31⟩,⟨6,15,21⟩,⟨14,22,30⟩],[],[⟨13,0⟩,⟨29,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_3_68 : Certificate 68 6 8 0 3 := by
  refine ⟨⟨[⟨16,25,27⟩,⟨6,18,24⟩,⟨9,26,33⟩,⟨14,17,31⟩,⟨10,22,32⟩,⟨11,19,30⟩,⟨8,12,20⟩,⟨13,15,28⟩],[],[⟨21,0⟩,⟨23,0⟩,⟨29,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem short0 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*0+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 0=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 0=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 0 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c0_1_2_0 e1_2.1 e1_2.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  omega

private theorem short1 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*1+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 1=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 1=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 1 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_2_24 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_3_26 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_4_28 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_5_30 (by decide) (by decide) total (by decide)

private theorem short2 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*2+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 2=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 2=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 2 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_2_30 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_3_32 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_4_34 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_5_36 (by decide) (by decide) total (by decide)

private theorem short3 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*3+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 3=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 3=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 3 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_2_36 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_3_38 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_4_40 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_5_42 (by decide) (by decide) total (by decide)

private theorem short4 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*4+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 4=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 4=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 4 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_2_42 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_3_44 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_4_46 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_5_48 (by decide) (by decide) total (by decide)

private theorem short5 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*5+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 5=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 5=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 5 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_2_48 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_3_50 (by decide) (by decide) total (by decide)

private theorem short6 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*6+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 6=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 6=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 6 q 0 h) := by
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_0_4_0 e0_4.1 e0_4.2 total (by decide)
  by_cases e3_2 : 3 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_3_2_0 e3_2.1 e3_2.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=1 ∧ h=2) ∨ (q=1 ∧ h=3) ∨ (q=2 ∧ h=2) ∨ (q=2 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_2_54 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_3_56 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_1_2_62 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_1_3_64 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_2_2_70 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_2_3_72 (by decide) (by decide) total (by decide)

private theorem short7 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*7+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 7=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 7=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 7=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 7=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 7 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c7_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c7_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c7_0_2_60 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c7_0_3_62 (by decide) (by decide) total (by decide)

private theorem short8 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*8+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 8=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 8=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 8=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 8=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 8 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c8_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c8_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c8_0_2_66 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c8_0_3_68 (by decide) (by decide) total (by decide)

theorem small {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (ht : t ≤ 2*6-4) (hh : 2 ≤ h) (total : 6+3*t+4*q+h=n/2-1)
    (exc : ¬(n=26 ∧ 6=7 ∧ t=1 ∧ h=2))
    (hard : ¬(6=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ t=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n t q 0 h) := by
  interval_cases t
  · exact short0 even hn q h hh total exc hard
  · exact short1 even hn q h hh total exc hard
  · exact short2 even hn q h hh total exc hard
  · exact short3 even hn q h hh total exc hard
  · exact short4 even hn q h hh total exc hard
  · exact short5 even hn q h hh total exc hard
  · exact short6 even hn q h hh total exc hard
  · exact short7 even hn q h hh total exc hard
  · exact short8 even hn q h hh total exc hard

end TwoHams.EvenMixed.Width6
end

/- EvenMixedLarge -/
section
namespace TwoHams.EvenMixed

theorem large_certificate {w t : ℕ} (lo : 4 ≤ w) (hi : w ≤ 7) (finite : ∀ s, 2*w-4<s → bounded w s → Certificate 0 w s 0 2) (large : 2*w-4<t) :
    Certificate 0 w t 0 2 := by
  by_cases b : bounded w t
  · exact finite t large b
  let s := seed w t
  have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := by unfold bounded at b; dsimp [s]; omega
  have p : Certificate 0 w s 0 2 := by
    by_cases z : s=0
    · have ne : w≠6 := by
        rintro rfl
        dsimp [s,seed] at z
        split_ifs at z; omega
      rw [z]
      interval_cases w
      · exact ⟨⟨[],[],[⟨5,6⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
      · exact ⟨⟨[],[],[⟨5,7⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
      · contradiction
      · exact ⟨⟨[],[],[⟨8,9⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
    · have low : 2*w-4<s := by dsimp [s,seed] at z ⊢; split_ifs at z ⊢ <;> omega
      have cap : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
      apply finite s low
      unfold bounded; omega
  have cong : (t-s)%4=(2*(w+3*s+3)-1)%4 := by
    dsimp [s,seed] at room ⊢
    split_ifs at room ⊢ <;> omega
  obtain ⟨P,ok,good⟩ := p
  have all := with_block ok good (odd_langford_triangles (by omega) room.2 cong)
  simpa only [Nat.add_sub_of_le room.1] using all

end TwoHams.EvenMixed
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3]
  intro n ev hn inst w t q h eq hh total exc hard
  subst w
  by_cases span : 2*6-4<t
  · exact EvenMixed.Certificate.complete ev hn (Or.inl rfl) (EvenMixed.large_certificate (by decide) (by decide) EvenMixed.Width6.big span) (Nat.zero_le _) hh total (by omega)
  exact EvenMixed.Width6.small ev hn t q h (by omega) hh total exc hard
