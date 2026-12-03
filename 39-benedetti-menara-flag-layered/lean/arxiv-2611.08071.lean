import OMAStatements.S_arxiv_2611_08071

-- Problem: Diameter bounds for complexes that are close to flag or close to normal
-- Upstream: formal-conjectures statements/arxiv-2611.08071.lean:0 (declaration OMA.S_arxiv_2611_08071.main)
-- Credit: @aliuyar1234
-- Attribution: Formalizes the 30-vertex, 29-layer, 216-triple witness from the IRSI note
-- (https://irsi.ai/notes/flag-layered-family/, Nov 2026), providing the first machine-checked
-- Lean 4.33.1 disproof of Conjecture 7.1 of arXiv:2611.08071.

namespace Arxiv261108071

open OMA.S_arxiv_2611_08071

-- The six rows are AB, AC, AD, BC, BD, CD, in that order.
private def left : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def right : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
private def offset : Fin 6 → ℕ := ![0, 6, 12, 12, 6, 18]
private def incident (r : Fin 6) (c : Fin 4) := c = left r ∨ c = right r

private theorem ordered : ∀ r, left r ≠ right r := by decide

private theorem commonClass : ∀ r s, r ≠ s → ∀ c d, incident r c → incident s c →
    incident r d → incident s d → c = d := by
  unfold incident
  decide

private def core (c : Fin 4) (i : Fin 6) : Fin 30 := ⟨6 * c.val + i.val, by omega⟩
private def label (r : Fin 6) : Fin 30 := ⟨24 + r.val, by omega⟩

private theorem core_eq {c d i j} : core c i = core d j ↔ c = d ∧ i = j := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    change 6 * c.val + i.val = 6 * d.val + j.val at e
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem core_ne_label (c i r) : core c i ≠ label r := by
  intro h
  have e := congrArg Fin.val h
  change 6 * c.val + i.val = 24 + r.val at e
  omega

private theorem label_eq {r s} : label r = label s ↔ r = s := by
  simp [label, Fin.ext_iff]

private def facet (r i j : Fin 6) : Finset (Fin 30) :=
  {core (left r) i, core (right r) j, label r}

private theorem core_mem {c h r i j} : core c h ∈ facet r i j ↔
    (c = left r ∧ h = i) ∨ (c = right r ∧ h = j) := by
  simp [facet, core_eq, core_ne_label]

private theorem label_mem {s r i j} : label s ∈ facet r i j ↔ s = r := by
  simp [facet, Ne.symm (core_ne_label _ _ _), label_eq]

private theorem core_unique {c h h' r i j} (hx : core c h ∈ facet r i j)
    (hy : core c h' ∈ facet r i j) : h = h' := by
  have := ordered r
  rcases core_mem.mp hx with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases core_mem.mp hy with ⟨d,e⟩ | ⟨d,e⟩ <;> grind

private theorem facet_card (r i j) : (facet r i j).card = 3 := by
  simp [facet, core_eq, ordered, core_ne_label]

private noncomputable def layers : Layers 30 28 := by
  classical
  exact fun t => Finset.univ.filter fun F => ∃ r i j : Fin 6,
    F = facet r i j ∧ t.val = offset r + i.val + j.val

private theorem mem_layers {F t} : F ∈ layers t ↔ ∃ r i j : Fin 6,
    F = facet r i j ∧ t.val = offset r + i.val + j.val := by
  classical
  simp [layers]

private theorem seen_facet {S t r i j} (h : S ⊆ facet r i j)
    (e : t.val = offset r + i.val + j.val) : Seen layers S t :=
  ⟨_, mem_layers.mpr ⟨r, i, j, rfl, e⟩, h⟩

-- Every integer between the two extreme sums is realized inside the rectangle.
private theorem split_sum (a b c d t : ℕ) (hab : a ≤ b) (hcd : c ≤ d)
    (lo : a + c ≤ t) (hi : t ≤ b + d) :
    ∃ x y, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x + y = t := by
  refine ⟨max a (t - d), t - max a (t - d), ?_⟩
  omega

private theorem covers : ∀ t : Fin 29, ∃ r, offset r ≤ t.val ∧ t.val ≤ offset r + 10 := by
  decide

private theorem occupied (t) : (layers t).Nonempty := by
  obtain ⟨r, hl, hu⟩ := covers t
  obtain ⟨i, j, _, hi, _, hj, e⟩ := split_sum 0 5 0 5 (t.val - offset r)
    (by decide) (by decide) (by omega) (by omega)
  exact ⟨_, mem_layers.mpr ⟨r, ⟨i, by omega⟩, ⟨j, by omega⟩, rfl, by simpa using
    (show t.val = offset r + i + j by omega)⟩⟩

private theorem separated : Pairwise (fun i j => Disjoint (layers i) (layers j)) := by
  intro t u htu
  apply Finset.disjoint_left.mpr
  intro F ht hu
  obtain ⟨r, i, j, rfl, et⟩ := mem_layers.mp ht
  obtain ⟨s, p, q, eq, eu⟩ := mem_layers.mp hu
  have move {v} (h : v ∈ facet r i j) : v ∈ facet s p q := eq ▸ h
  have hrs := label_mem.mp (move (label_mem.mpr rfl))
  subst s
  have hip := core_mem.mp (move (core_mem.mpr (Or.inl ⟨rfl, rfl⟩)))
  have hjq := core_mem.mp (move (core_mem.mpr (Or.inr ⟨rfl, rfl⟩)))
  exact htu (Fin.ext (by grind [ordered]))

-- Within a row interpolate the two coordinates separately. A coordinate
-- shared by the endpoint facets is fixed throughout the rectangle.
private theorem within_row {S : Finset (Fin 30)} {t : Fin 29} {r i j p q : Fin 6}
    (h₁ : S ⊆ facet r i j) (h₂ : S ⊆ facet r p q)
    (hl : offset r + i.val + j.val ≤ t.val) (hu : t.val ≤ offset r + p.val + q.val) :
    Seen layers S t := by
  obtain ⟨x, y, xlo, xhi, ylo, yhi, e⟩ :=
    split_sum (min i.val p.val) (max i.val p.val) (min j.val q.val)
      (max j.val q.val) (t.val - offset r) (by omega) (by omega) (by omega) (by omega)
  let a : Fin 6 := ⟨x, by omega⟩
  let b : Fin 6 := ⟨y, by omega⟩
  apply seen_facet (r := r) (i := a) (j := b) _ (by change t.val = offset r + x + y; omega)
  intro v hv
  obtain hx | hx | hx := (show v = core (left r) i ∨ v = core (right r) j ∨ v = label r by
    simpa [facet] using h₁ hv)
  · subst v
    obtain h | h := core_mem.mp (h₂ hv)
    · have hp := congrArg Fin.val h.2
      exact core_mem.mpr (Or.inl ⟨rfl, Fin.ext (by change i.val = x; omega)⟩)
    · exact (ordered r h.1).elim
  · subst v
    obtain h | h := core_mem.mp (h₂ hv)
    · exact (ordered r h.1.symm).elim
    · have hq := congrArg Fin.val h.2
      exact core_mem.mpr (Or.inr ⟨rfl, Fin.ext (by change j.val = y; omega)⟩)
  · subst v
    exact label_mem.mpr rfl

-- At a given core class the offsets of the three incident rows differ by six.
private def firstOffset (c : Fin 4) : ℕ := if c.val < 2 then 0 else 6

private theorem offset_bounds : ∀ r c, incident r c →
    firstOffset c ≤ offset r ∧ offset r ≤ firstOffset c + 12 := by
  unfold incident
  decide

private theorem offset_blocks : ∀ c (k : Fin 3), ∃ r,
    incident r c ∧ offset r = firstOffset c + 6 * k.val := by
  unfold incident
  decide

private theorem core_bounds {r i j c h} (hx : core c h ∈ facet r i j) :
    firstOffset c + h.val ≤ offset r + i.val + j.val ∧
    offset r + i.val + j.val ≤ firstOffset c + h.val + 17 := by
  rcases core_mem.mp hx with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have := offset_bounds r c (Or.inl hc)
    omega
  · have := offset_bounds r c (Or.inr hc)
    omega

private theorem core_seen {S : Finset (Fin 30)} {t : Fin 29} {c h}
    (hs : ∀ v ∈ S, v = core c h)
    (hl : firstOffset c + h.val ≤ t.val) (hu : t.val ≤ firstOffset c + h.val + 17) :
    Seen layers S t := by
  let n := t.val - (firstOffset c + h.val)
  have hn : n ≤ 17 := by dsimp [n]; omega
  let k : Fin 3 := ⟨n / 6, by omega⟩
  let d : Fin 6 := ⟨n % 6, by omega⟩
  obtain ⟨r, hr, he⟩ := offset_blocks c k
  change offset r = firstOffset c + 6 * (n / 6) at he
  have ht : t.val = offset r + h.val + d.val := by
    change t.val = offset r + h.val + n % 6
    dsimp [n] at *
    omega
  rcases hr with hc | hc
  · apply seen_facet (i := h) (j := d) _ ht
    intro v hv
    rw [hs v hv]
    exact core_mem.mpr (Or.inl ⟨hc, rfl⟩)
  · apply seen_facet (i := d) (j := h) (r := r) _ (by omega)
    intro v hv
    rw [hs v hv]
    exact core_mem.mpr (Or.inr ⟨hc, rfl⟩)


private theorem core_incident {c h r i j} (hx : core c h ∈ facet r i j) : incident r c :=
  (core_mem.mp hx).elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)

private theorem shared_vertex {r s i j p q v} (hrs : r ≠ s)
    (h₁ : v ∈ facet r i j) (h₂ : v ∈ facet s p q) :
    ∃ c h, v = core c h ∧ incident r c ∧ incident s c := by
  rcases (show v = core (left r) i ∨ v = core (right r) j ∨ v = label r by
    simpa [facet] using h₁) with rfl | rfl | rfl
  · exact ⟨_, _, rfl, Or.inl rfl, core_incident h₂⟩
  · exact ⟨_, _, rfl, Or.inr rfl, core_incident h₂⟩
  · exact (hrs (label_mem.mp h₂)).elim

private theorem oneLayered : IsOneLayered 3 layers := by
  refine ⟨occupied, ?_, separated, ?_⟩
  · intro t F h
    obtain ⟨r, i, j, rfl, _⟩ := mem_layers.mp h
    exact facet_card r i j
  · rintro S ⟨v, hv⟩ t u w htu huw ⟨F, hF, h₁⟩ ⟨G, hG, h₂⟩
    obtain ⟨r, i, j, rfl, et⟩ := mem_layers.mp hF
    obtain ⟨s, p, q, rfl, ew⟩ := mem_layers.mp hG
    change t.val ≤ u.val at htu
    change u.val ≤ w.val at huw
    by_cases hrs : r = s
    · subst s
      exact within_row h₁ h₂ (by omega) (by omega)
    obtain ⟨c, h, rfl, hr, hs⟩ := shared_vertex hrs (h₁ hv) (h₂ hv)
    have lo := core_bounds (h₁ hv)
    have hi := core_bounds (h₂ hv)
    apply core_seen (c := c) (h := h) _ (by omega) (by omega)
    intro z hz
    obtain ⟨d, k, rfl, hr', hs'⟩ := shared_vertex hrs (h₁ hz) (h₂ hz)
    obtain rfl := commonClass r s hrs c d hr hs hr' hs'
    rw [core_unique (h₁ hz) (h₁ hv)]

-- A clique containing a label can use only the two classes in its row.
-- Within either class the clique can contain at most one vertex.
private theorem flagFamily : IsFlagFamily 3 layers := by
  intro t F hF C hC hFC clique
  obtain ⟨r, i, j, rfl, _⟩ := mem_layers.mp hF
  have uniqueInClique {c h k} (hh : core c h ∈ C) (hk : core c k ∈ C) : h = k := by
    by_contra hne
    obtain ⟨u, G, hu, hg, hg'⟩ := clique _ hh _ hk (by simp [core_eq, hne])
    obtain ⟨s, a, b, rfl, _⟩ := mem_layers.mp hu
    exact hne (core_unique hg hg')
  have sub : C ⊆ facet r i j := by
    intro v hv
    by_cases eq : v = label r
    · exact eq ▸ label_mem.mpr rfl
    obtain ⟨u, G, hu, hvg, hzg⟩ := clique _ hv _ (hFC (label_mem.mpr rfl)) eq
    obtain ⟨s, a, b, rfl, _⟩ := mem_layers.mp hu
    obtain rfl := label_mem.mp hzg
    rcases (show v = core (left r) a ∨ v = core (right r) b ∨ v = label r by
      simpa [facet] using hvg) with h | h | h
    · subst v
      exact core_mem.mpr (Or.inl ⟨rfl, uniqueInClique hv (hFC (core_mem.mpr (Or.inl ⟨rfl, rfl⟩)))⟩)
    · subst v
      exact core_mem.mpr (Or.inr ⟨rfl, uniqueInClique hv (hFC (core_mem.mpr (Or.inr ⟨rfl, rfl⟩)))⟩)
    · exact (eq h).elim
  have := Finset.card_le_card sub
  rw [facet_card, hC] at this
  omega

end Arxiv261108071

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_08071.main) := by
  intro bound
  have := bound 30 3 28 (by decide) (by decide) _ Arxiv261108071.oneLayered
    Arxiv261108071.flagFamily
  omega
