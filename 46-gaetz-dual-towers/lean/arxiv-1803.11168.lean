import OMAStatements.S_arxiv_1803_11168

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def pullChar (e : A ≃* B) (χ : IrreducibleCharacter B) : IrreducibleCharacter A :=
  ⟨fun g => χ.val (e g), by
    obtain ⟨d, ρ, hρ⟩ := χ.property.1
    exact ⟨⟨d, ρ.comp e.toMonoidHom, fun g => hρ (e g)⟩,
      (e.toEquiv.sum_comp (fun g => Complex.normSq (χ.val g))).trans
        (χ.property.2.trans (congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_congr e.toEquiv).symm))⟩⟩

def charEquiv (e : A ≃* B) : IrreducibleCharacter A ≃ IrreducibleCharacter B where
  toFun := pullChar e.symm
  invFun := pullChar e
  left_inv χ := Subtype.ext (funext fun g => congrArg χ.val (e.symm_apply_apply g))
  right_inv χ := Subtype.ext (funext fun g => congrArg χ.val (e.apply_symm_apply g))

theorem branching_transport (i : A →* B) (j : C →* D) (e : A ≃* C) (f : B ≃* D)
    (h : ∀ a, f (i a) = j (e a)) (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B) :
    branching i χ ψ = branching j (charEquiv e χ) (charEquiv f ψ) := by
  unfold branching
  apply congrArg₂ HDiv.hDiv _ (congrArg (fun n : ℕ => (n : ℂ)) (Fintype.card_congr e.toEquiv))
  rw [← e.toEquiv.sum_comp (fun g : C => star ((charEquiv e χ).val g) * (charEquiv f ψ).val (j g))]
  apply Finset.sum_congr rfl
  intro a _
  change _ = star (χ.val (e.symm (e a))) * ψ.val (f.symm (j (e a)))
  rw [← h, f.symm_apply_apply, e.symm_apply_apply]

theorem positive_degree (χ : IrreducibleCharacter A) :
    ∃ d : ℕ, 0 < d ∧ χ.val 1 = (d : ℂ) := by
  obtain ⟨d, ρ, hρ⟩ := χ.property.1
  refine ⟨d, ?_, by simpa using hρ 1⟩
  by_contra! h
  obtain rfl : d = 0 := by omega
  have hz (g : A) : χ.val g = 0 := by simp [hρ, Matrix.trace]
  have hcard := χ.property.2
  simp [hz] at hcard
  exact (Fintype.card_ne_zero (α := A)) (by exact_mod_cast hcard.symm)

def trivialChar (A : Type) [Group A] [Fintype A] : IrreducibleCharacter A :=
  ⟨fun _ => 1, ⟨⟨1, 1, by intro g; simp⟩, by simp⟩⟩

theorem trivial_rank_unique (h : Fintype.card A = 1) (χ : IrreducibleCharacter A) :
    χ = trivialChar A := by
  classical
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h
  have hone (g : A) : g = 1 := (ha g).trans (ha 1).symm
  obtain ⟨d, hd, he⟩ := positive_degree χ
  have hc := χ.property.2
  have hχ (g : A) : χ.val g = (d : ℂ) := by rw [hone g, he]
  simp [hχ, h, Complex.normSq_natCast] at hc
  have hd1 : d = 1 := by exact_mod_cast (show (d : ℝ) = 1 by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd])
  exact Subtype.ext (funext fun g => by simp [hχ, hd1, trivialChar])

theorem branching_zero (i : A →* B) (h : Fintype.card A = 1)
    (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B) :
    branching i χ ψ = ψ.val 1 := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h
  have hv (g : A) : ψ.val (i g) = ψ.val 1 := by rw [show g = 1 from (ha g).trans (ha 1).symm, map_one]
  simp [branching, trivial_rank_unique h χ, trivialChar, hv, h]

end Gaetz

namespace Gaetz

variable {K X C : Type} [Group K] [MulAction K X] [MulAction K C]

/-- Independently prescribe one image point in each of finitely many fibers. -/
theorem adjust_fibers (S : Subgroup K) (pr : X → C) (I : Finset C)
    (localMove : ∀ c ∈ I, ∀ x y, pr x = c → pr y = c → ∃ k ∈ S,
      k • x = y ∧ (∀ z, pr z ≠ c → k • z = z) ∧ ∀ d ∈ I, k • d = d)
    (v w : C → X) (hv : ∀ c ∈ I, pr (v c) = c) (hw : ∀ c ∈ I, pr (w c) = c) :
    ∃ k ∈ S, (∀ c ∈ I, k • v c = w c) ∧ ∀ d ∈ I, k • d = d := by
  classical
  have aux (J : Finset C) (sub : J ⊆ I) : ∃ k ∈ S,
      (∀ c ∈ J, k • v c = w c) ∧ (∀ c ∈ I, c ∉ J → k • v c = v c) ∧ ∀ d ∈ I, k • d = d := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,by simp,by simp,by simp⟩
    | @insert c J hc ih =>
      have hI := sub (Finset.mem_insert_self c J)
      obtain ⟨k,hk,hJ,hr,hfix⟩ := ih ((Finset.subset_insert _ _).trans sub)
      obtain ⟨l,hl,hc',hother,hfix'⟩ := localMove c hI _ _ (hv c hI) (hw c hI)
      refine ⟨l*k,S.mul_mem hl hk,?_,?_,fun d hd => by rw [mul_smul,hfix d hd,hfix' d hd]⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · rw [mul_smul,hr _ hI hc,hc']
        · rw [mul_smul,hJ d hd,hother]
          rw [hw d (sub (Finset.mem_insert_of_mem hd))]
          exact fun e => hc (e ▸ hd)
      · intro d hd hne
        rw [mul_smul,hr d hd (fun h => hne (Finset.mem_insert_of_mem h)),hother]
        rw [hv d hd]
        exact fun e => hne (e ▸ Finset.mem_insert_self c J)
  obtain ⟨k,hk,h1,_,h2⟩ := aux I Finset.Subset.rfl
  exact ⟨k,hk,h1,h2⟩

/-- Count a subgroup by the ordered images of points selected in the fibers.
The prescribed set P can be the whole symmetric group or a point stabilizer. -/
theorem frame_lower_bound [Fintype C] [Finite X] [Finite K] (S : Subgroup K)
    (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    (P : Set (Equiv.Perm C)) (v : C → X) (hv : ∀ c, pr (v c) = c)
    (r : ℕ) (hb : ∀ c, Nat.card {x // pr x = c} = r)
    (hperm : ∀ p ∈ P, ∃ k ∈ S, ∀ c, k • c = p c)
    (localMove : ∀ c : C, ∀ x y, pr x = c → pr y = c → ∃ k ∈ S,
      k • x = y ∧ (∀ z, pr z ≠ c → k • z = z) ∧ ∀ d : C, k • d = d) :
    Nat.card P * r ^ Fintype.card C ≤ Nat.card S := by
  classical
  let T := P × ((c : C) → {x // pr x = c})
  have hit (t : T) : ∃ k : S, (∀ c : C, k.val • c = t.1.val c) ∧
        ∀ c : C, k.val • v (t.1.val.symm c) = (t.2 c).val := by
    obtain ⟨k,hk,hπ⟩ := hperm t.1 t.1.property
    obtain ⟨l,hl,hw,hf⟩ := adjust_fibers S pr Finset.univ
      (fun c _ x y hx hy => by
        obtain ⟨g,hg,hxy,hz,hd⟩ := localMove c x y hx hy
        exact ⟨g,hg,hxy,hz,fun d _ => hd d⟩)
      (fun c => k • v (t.1.val.symm c)) (fun c => (t.2 c).val)
      (fun c _ => by rw [he,hv,hπ,t.1.val.apply_symm_apply]) (fun c _ => (t.2 c).property)
    exact ⟨⟨l*k,S.mul_mem hl hk⟩,fun c => by simp [mul_smul,hπ,hf],
      fun c => (mul_smul _ _ _).trans (hw c (Finset.mem_univ _))⟩
  have inj : Function.Injective (fun t => (hit t).choose) := by
    rintro ⟨p,u⟩ ⟨q,w⟩ heq
    have hu := (hit (p,u)).choose_spec
    have hw := (hit (q,w)).choose_spec
    change (hit (p,u)).choose = (hit (q,w)).choose at heq
    rw [heq] at hu
    have hp : p = q := Subtype.ext (Equiv.ext (fun c => (hu.1 c).symm.trans (hw.1 c)))
    subst q
    exact Prod.ext rfl (funext fun c => Subtype.ext ((hu.2 c).symm.trans (hw.2 c)))
  have hh := Nat.card_le_card_of_injective _ inj
  change Nat.card (P × ((c : C) → {x // pr x = c})) ≤ _ at hh
  simpa only [Nat.card_prod,Nat.card_pi,hb,Finset.prod_const,Finset.card_univ] using hh

end Gaetz

namespace Gaetz

/-- A standard tableau in growth order. Its nth box is entered after each smaller box. -/
structure GrowthTableau (n : ℕ) where
  box : Fin n → ℕ × ℕ
  inj : Function.Injective box
  prior : ∀ i b, b < box i → ∃ j < i, box j = b

variable {n : ℕ}

theorem growth_ext {T U : GrowthTableau n} (h : ∀ i, T.box i = U.box i) : T = U := by
  cases T
  cases U
  congr
  exact funext h

def growthShape (T : GrowthTableau n) : YoungDiagram where
  cells := Finset.univ.image T.box
  isLowerSet := by
    intro b a h ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain hlt | rfl := lt_or_eq_of_le h
    · obtain ⟨j,_,rfl⟩ := T.prior i _ hlt
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem growthShape_card (T : GrowthTableau n) : (growthShape T).cells.card = n := by
  simp [growthShape,Finset.card_image_of_injective _ T.inj]

def cellContent (b : ℕ × ℕ) : ℤ := (b.2 : ℤ) - b.1

theorem content_comparable (a b : ℕ × ℕ) (h : cellContent a = cellContent b) : a ≤ b ∨ b ≤ a := by
  obtain ⟨i,j⟩ := a
  obtain ⟨u,v⟩ := b
  change (j : ℤ)-i = (v : ℤ)-u at h
  change i ≤ u ∧ j ≤ v ∨ u ≤ i ∧ v ≤ j
  omega

/-- A sequence of contents recovers every box, even across different final shapes. -/
theorem growth_content_injective :
    Function.Injective (fun T : GrowthTableau n => fun i => cellContent (T.box i)) := by
  intro T U he
  apply growth_ext
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hn (A B : GrowthTableau n) (h : ∀ j < i, A.box j = B.box j) : ¬ A.box i < B.box i := by
      intro hl
      obtain ⟨j,hj,hb⟩ := B.prior i _ hl
      exact hj.ne (A.inj ((h j hj).trans hb))
    obtain hab | hba := content_comparable _ _ (congrFun he i)
    · exact (eq_of_le_of_not_lt hab (hn T U ih))
    · exact (eq_of_le_of_not_lt hba (hn U T (fun j hj => (ih j hj).symm))).symm

def growthPrefix (T : GrowthTableau (n+1)) : GrowthTableau n where
  box i := T.box i.castSucc
  inj := T.inj.comp (Fin.castSucc_injective n)
  prior i b h := by
    obtain ⟨j,hj,he⟩ := T.prior i.castSucc b h
    have hj' : j.val < i.val := hj
    exact ⟨⟨j.val,lt_trans hj' i.isLt⟩,hj',he⟩

theorem growth_last_fresh (T : GrowthTableau (n+1)) :
    T.box (Fin.last n) ∉ growthShape (growthPrefix T) := by
  intro h
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
  exact Fin.castSucc_ne_last j (T.inj he)

theorem growthShape_prefix (T : GrowthTableau (n+1)) :
    (growthShape T).cells = insert (T.box (Fin.last n)) (growthShape (growthPrefix T)).cells := by
  ext b
  change _ ∈ Finset.univ.image T.box ↔ _ ∈ insert _ (Finset.univ.image _)
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    exact Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k,rfl⟩) j
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last n,rfl⟩
    · exact ⟨j.castSucc,rfl⟩

def growthAppend (T : GrowthTableau n) (b : ℕ × ℕ) (fresh : b ∉ growthShape T)
    (corner : ∀ a < b, a ∈ growthShape T) : GrowthTableau (n+1) where
  box := Fin.lastCases b T.box
  inj := by
    intro j k
    induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    · simp
    · intro he
      exact (fresh (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · intro he
      exact (fresh (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · exact fun he => congrArg Fin.castSucc (T.inj he)
  prior := by
    intro i a ha
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨j,_,he⟩ := Finset.mem_image.mp (corner a (by simpa using ha))
      exact ⟨j.castSucc,Fin.castSucc_lt_last j,by simpa using he⟩
    | cast j =>
      obtain ⟨l,hl,he⟩ := T.prior j a (by simpa using ha)
      exact ⟨l.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hl,by simpa using he⟩

end Gaetz

open OMA.S_arxiv_1803_11168
open scoped BigOperators

namespace Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

abbrev Cosets (i : A →* B) := B ⧸ i.range

noncomputable def fixed (i : A →* B) (x : B) : ℕ :=
  Nat.card {q : Cosets i // x • q = q}

noncomputable def moved (i : A →* B) (x : B) : ℕ := Nat.card (Cosets i) - fixed i x

omit [Fintype A] [Fintype B] in
theorem fixed_mk_iff (i : A →* B) (x g : B) :
    x • (QuotientGroup.mk g : Cosets i) = QuotientGroup.mk g ↔ g⁻¹ * x * g ∈ i.range := by
  rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp [mul_assoc]

theorem induce_one (i : A →* B) (hi : Function.Injective i) (x : B) :
    induce i (fun _ => 1) x = (fixed i x : ℂ) := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  let e : B ≃ Cosets i × i.range := Subgroup.groupEquivQuotientProdSubgroup
  have he (g : B) : (e g).1 = QuotientGroup.mk g := rfl
  let f (q : Cosets i) : ℂ := if x • q = q then 1 else 0
  have h (g : B) : (∑ a : A, if g⁻¹ * x * g = i a then (1 : ℂ) else 0) = f (e g).1 := by
    rw [he]
    unfold f
    simp only [fixed_mk_iff]
    by_cases hm : g⁻¹ * x * g ∈ i.range
    · obtain ⟨a, ha⟩ := hm
      simp [← ha, hi.eq_iff]
    · have hne (a : A) : g⁻¹ * x * g ≠ i a := fun h => hm ⟨a, h.symm⟩
      simp [hne, hm]
  have hc : Fintype.card i.range = Fintype.card A := (Fintype.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
  have hf : (∑ q : Cosets i, f q) = (fixed i x : ℂ) := by
    simp [f, fixed, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold induce
  simp_rw [h]
  rw [e.sum_comp (fun p : Cosets i × i.range => f p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hf]
  rw [hc]
  field_simp

theorem fixed_one (i : A →* B) : fixed i 1 = Nat.card (Cosets i) := by
  classical
  simp [fixed]

omit [Fintype A] in
theorem fixed_le (i : A →* B) (x : B) : fixed i x ≤ Nat.card (Cosets i) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem card_mul_cosets (i : A →* B) (hi : Function.Injective i) :
    Nat.card (Cosets i) * Fintype.card A = Fintype.card B := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, ← Nat.card_prod]
  exact Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := i.range)).symm

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem first_index (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) :
    Nat.card (Cosets (i 0)) = r := by
  have h := ht.1 (fun _ => 1) (fun _ _ => rfl) 1
  rw [map_one, induce_one _ (hi 0), fixed_one, mul_one] at h
  exact_mod_cast h

theorem fixed_succ (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) :
    fixed (i (n+1)) (i (n+1) x) = fixed (i n) x + r := by
  have h := ht.2 n (fun _ => 1) (fun _ _ => rfl) x
  change induce _ (fun _ => 1) _ - induce _ (fun _ => 1) _ = _ * 1 at h
  rw [induce_one _ (hi _), induce_one _ (hi _), mul_one] at h
  exact_mod_cast (show (_ : ℂ) = _ from (sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

theorem index_eq (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) : Nat.card (Cosets (i n)) = r * (n+1) := by
  induction n with
  | zero => simpa using first_index hi ht
  | succ n ih =>
    have h := fixed_succ hi ht n 1
    simpa [map_one, fixed_one, ih, Nat.mul_succ] using h

theorem tower_order (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (n : ℕ) :
    Fintype.card (G n) = r ^ n * n.factorial := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [← card_mul_cosets _ (hi n), index_eq hi ht, ih, pow_succ, Nat.factorial_succ]
    ring

theorem moved_succ (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) : moved (i (n+1)) (i (n+1) x) = moved (i n) x := by
  simp only [moved, index_eq hi ht, fixed_succ hi ht, Nat.mul_succ]
  omega

end Gaetz

namespace Gaetz

/-- Finite choices with a nearest-neighbor condition glue into a single sequence. -/
theorem glue_choices {X : ℕ → Type} [∀ n, Finite (X n)]
    (R : ∀ n, X n → X (n+1) → Prop)
    (h : ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → X n,
      ∀ n : Fin m, R n (f n.castSucc) (f n.succ)) :
    ∃ f : (n : ℕ) → X n, ∀ n, R n (f n) (f (n+1)) := by
  let T (m : ℕ) := {f : (n : Fin (m+1)) → X n //
      ∀ n : Fin m, R n (f n.castSucc) (f n.succ)}
  have inst (n : ℕ) : Nonempty (T n) := by
    obtain ⟨f, hf⟩ := h n
    exact ⟨⟨f, hf⟩⟩
  let res {a b : ℕ} (hab : a ≤ b) (t : T b) : T a :=
    ⟨fun n => t.val ⟨n, by omega⟩, fun n => t.property ⟨n, by omega⟩⟩
  obtain ⟨p, hp⟩ := exists_seq_forall_proj_of_forall_finite (α := T) (@res)
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  let f (n : ℕ) : X n := (p n).val (Fin.last n)
  refine ⟨f, fun n => ?_⟩
  have he := congrArg (fun t : T n => t.val (Fin.last n)) (hp (Nat.le_succ n))
  change R n ((p n).val (Fin.last n)) _
  rw [← he]
  exact (p (n+1)).property (Fin.last n)

/-- At arbitrarily large ranks the factorial term excludes components larger than r.
Only a cofinal set of ranks is needed to classify every finite initial segment. -/
theorem large_rank (r C L : ℕ) (hr : 0 < r) :
    ∃ N ≥ L, ∀ b t : ℕ, r ≤ b → b * t = r * N →
      r ^ N * N.factorial ≤ C ^ (r*N) * t.factorial → b = r := by
  let k := C ^ (r * (r+1)) + L + 1
  let N := (r+1)*k
  have hk : 0 < k := by dsimp [k]; omega
  have hN : L ≤ N := by dsimp [N]; rw [Nat.add_mul, one_mul]; dsimp [k]; omega
  refine ⟨N, hN, fun b t hb ht h => ?_⟩
  by_contra hne
  have hb' : r+1 ≤ b := by omega
  have ht' : t ≤ r*k := by
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (by omega)
    calc
      (r+1)*t ≤ b*t := Nat.mul_le_mul_right _ hb'
      _ = (r+1)*(r*k) := by rw [ht]; dsimp [N]; ring
  have hbase : C^(r*(r+1)) < r*k+1 := by
    have := Nat.le_mul_of_pos_left k hr
    dsimp [k] at *
    omega
  have hpow : C^(r*N) < (r*k+1)^k := by
    rw [show r*N = (r*(r+1))*k by dsimp [N]; ring, pow_mul]
    exact Nat.pow_lt_pow_left hbase hk.ne'
  have hu : C^(r*N)*t.factorial < N.factorial := calc
    _ ≤ C^(r*N)*(r*k).factorial := Nat.mul_le_mul_left _ (Nat.factorial_le ht')
    _ < (r*k+1)^k*(r*k).factorial := Nat.mul_lt_mul_of_pos_right hpow (Nat.factorial_pos _)
    _ ≤ N.factorial := by
      rw [mul_comm, show N = r*k+k by dsimp [N]; ring]
      exact Nat.factorial_mul_pow_le_factorial
  exact (not_le_of_gt hu) ((Nat.le_mul_of_pos_left _ (pow_pos hr _)).trans h)

end Gaetz

namespace Gaetz

variable {M : Type} [Monoid M]

structure AdjacentLaws (s : ℕ → M) (n : ℕ) : Prop where
  square : ∀ i < n, s i * s i = 1
  far : ∀ i j, i+1 < j → j < n → s i * s j = s j * s i
  braid : ∀ i, i+1 < n → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)

def adjacentSegment (s : ℕ → M) (j : ℕ) : ℕ → M
  | 0 => 1
  | l+1 => s j * adjacentSegment s (j+1) l

theorem segment_commute {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n) (i j l : ℕ)
    (hij : i+1 < j) (hn : j+l ≤ n) :
    s i * adjacentSegment s j l = adjacentSegment s j l * s i := by
  induction l generalizing j with
  | zero => simp [adjacentSegment]
  | succ l ih =>
    rw [adjacentSegment,← mul_assoc,h.far i j hij (by omega),mul_assoc,
      ih (j+1) (by omega) (by omega),mul_assoc]

theorem segment_slide {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n) (i j l : ℕ)
    (hji : j < i) (hi : i < j+l) (hn : j+l ≤ n) :
    s i * adjacentSegment s j l = adjacentSegment s j l * s (i-1) := by
  induction l generalizing j with
  | zero => omega
  | succ l ih =>
    by_cases he : i = j+1
    · subst i
      cases l with
      | zero => omega
      | succ l =>
        simp only [adjacentSegment,Nat.add_sub_cancel]
        rw [← mul_assoc (s j) (s (j+1)),← mul_assoc,← mul_assoc (s (j+1)) (s j),← h.braid j (by omega)]
        simp only [mul_assoc]
        rw [segment_commute h j (j+1+1) l (by omega) (by omega)]
    · rw [adjacentSegment,← mul_assoc,← h.far j i (by omega) (by omega),mul_assoc,
        ih (j+1) (by omega) (by omega) (by omega),mul_assoc]

noncomputable def adjacentForms (s : ℕ → M) : ℕ → Finset M
  | 0 => {1}
  | n+1 => by
    classical
    exact Finset.image₂ (fun j x => adjacentSegment s j (n+1-j) * x)
      (Finset.range (n+2)) (adjacentForms s n)

theorem one_mem_adjacentForms (s : ℕ → M) (n : ℕ) : 1 ∈ adjacentForms s n := by
  classical
  induction n with
  | zero => simp [adjacentForms]
  | succ n ih =>
    apply Finset.mem_image₂.mpr
    exact ⟨n+1,by simp,1,ih,by simp [adjacentSegment]⟩

theorem adjacentForms_stable {s : ℕ → M} {n : ℕ} (h : AdjacentLaws s n)
    (i : ℕ) (hi : i < n) (x : M) (hx : x ∈ adjacentForms s n) : s i*x ∈ adjacentForms s n := by
  classical
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have h' : AdjacentLaws s n := ⟨fun i hi => h.square i (by omega),
      fun i j hij hj => h.far i j hij (by omega),fun i hi => h.braid i (by omega)⟩
    obtain ⟨j,hj,y,hy,rfl⟩ := Finset.mem_image₂.mp hx
    have hj' : j ≤ n+1 := by have := Finset.mem_range.mp hj; omega
    apply Finset.mem_image₂.mpr
    by_cases hlo : i+1 < j
    · refine ⟨j,hj,s i*y,ih h' i (by omega) y hy,?_⟩
      rw [← mul_assoc,← segment_commute h i j _ hlo (by omega),mul_assoc]
    by_cases hpre : i+1 = j
    · subst j
      refine ⟨i,by simp; omega,y,hy,?_⟩
      rw [show n+1-i = (n+1-(i+1))+1 by omega,adjacentSegment,mul_assoc]
    by_cases heq : i = j
    · subst j
      refine ⟨i+1,by simp; omega,y,hy,?_⟩
      rw [show n+1-i = (n+1-(i+1))+1 by omega,adjacentSegment,← mul_assoc,← mul_assoc,h.square i hi,one_mul]
    · refine ⟨j,hj,s (i-1)*y,ih h' _ (by omega) y hy,?_⟩
      rw [← mul_assoc,← segment_slide h i j _ (by omega) (by omega) (by omega),mul_assoc]

theorem adjacentForms_card (s : ℕ → M) (n : ℕ) : (adjacentForms s n).card ≤ (n+1).factorial := by
  classical
  induction n with
  | zero => simp [adjacentForms]
  | succ n ih =>
    have h := Finset.card_image₂_le (f := fun j x => adjacentSegment s j (n+1-j) * x)
      (s := Finset.range (n+2)) (t := adjacentForms s n)
    simpa only [adjacentForms,Finset.card_range,Nat.factorial_succ (n+1)] using h.trans (Nat.mul_le_mul_left _ ih)

end Gaetz

namespace Gaetz

open SimpleGraph

/-- An automorphism is determined by the permutation of components, the set of
images of one root per component, and the local images of incident edges. -/
theorem graph_bound {X : Type} [Fintype X] (S : SimpleGraph X) (D : ℕ)
    (hd : ∀ x, Nat.card (S.neighborSet x) ≤ D) :
    Nat.card (S ≃g S) ≤ (2 * (D+1)^D)^(Fintype.card X) *
      (Nat.card S.ConnectedComponent).factorial := by
  classical
  let _ := Fintype.ofFinite S.ConnectedComponent
  let _ (x : X) := Fintype.ofFinite (S.neighborSet x)
  let root (c : S.ConnectedComponent) := c.nonempty_supp.choose
  have hr (c) : S.connectedComponentMk (root c) = c := c.nonempty_supp.choose_spec
  let label (x : X) : S.neighborSet x ↪ Fin D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hd x))
  let lab (x y : X) : Option (Fin D) := if h : S.Adj x y then some (label x ⟨y,h⟩) else none
  have lab_inj {x y z : X} (hy : S.Adj x y) (hz : S.Adj x z)
      (h : lab x y = lab x z) : y = z := by
    have he : (⟨y,hy⟩ : S.neighborSet x) = ⟨z,hz⟩ := by simpa [lab, hy, hz] using h
    exact congrArg Subtype.val he
  let roots (f : S ≃g S) := Set.range (fun c => f (root c))
  let localMap (f : S ≃g S) (x : X) (y : S.neighborSet x) := lab (f x) (f y.val)
  let code (f : S ≃g S) := (f.connectedComponentEquiv, roots f, localMap f)
  have hc : Function.Injective code := by
    intro f g h
    have hc := congrArg Prod.fst h
    have hs := congrArg (fun z => z.2.1) h
    have hl := congrArg (fun z => z.2.2) h
    change f.connectedComponentEquiv = g.connectedComponentEquiv at hc
    change roots f = roots g at hs
    change localMap f = localMap g at hl
    have hroot (c) : f (root c) = g (root c) := by
      have hin : f (root c) ∈ roots g := hs ▸ ⟨c, rfl⟩
      obtain ⟨d, he⟩ := hin
      have hcomp (a : S ≃g S) (k) :
          S.connectedComponentMk (a (root k)) = a.connectedComponentEquiv k := by
        conv_rhs => rw [← hr k]
        rfl
      have hdc := congrArg S.connectedComponentMk he
      rw [hcomp, hcomp, hc] at hdc
      simpa [g.connectedComponentEquiv.injective hdc] using he.symm
    have step {x y} (hxy : S.Adj x y) (he : f x = g x) : f y = g y := by
      have hval := congrFun (congrFun hl x) ⟨y, hxy⟩
      change lab (f x) (f y) = lab (g x) (g y) at hval
      rw [he] at hval
      exact lab_inj (he ▸ f.map_rel_iff.mpr hxy) (g.map_rel_iff.mpr hxy) hval
    ext x
    have hreach : S.Reachable (root (S.connectedComponentMk x)) x :=
      ConnectedComponent.exact (hr _)
    have path := (S.reachable_iff_reflTransGen _ _).mp hreach
    have prop {u v : X} (p : Relation.ReflTransGen S.Adj u v) (hu : f u = g u) : f v = g v := by
      induction p with
      | refl => exact hu
      | tail _ hy ih => exact step hy ih
    exact prop path (hroot _)
  have hcount := Nat.card_le_card_of_injective code hc
  change Nat.card (S ≃g S) ≤ Nat.card ((Equiv.Perm S.ConnectedComponent) ×
    (Set X) × ((x : X) → S.neighborSet x → Option (Fin D))) at hcount
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_set, Fintype.card_option, Fintype.card_fin] at hcount
  have hprod : (∏ x : X, (D+1)^Fintype.card (S.neighborSet x)) ≤ ((D+1)^D)^Fintype.card X := by
    calc
      _ ≤ ∏ _x : X, (D+1)^D := Finset.prod_le_prod' (fun x _ =>
        Nat.pow_le_pow_right (by omega) (by simpa [Nat.card_eq_fintype_card] using hd x))
      _ = _ := by simp
  rw [Nat.card_eq_fintype_card (α := S.ConnectedComponent), mul_pow]
  calc
    _ ≤ _ := hcount
    _ ≤ _ := by
      grw [hprod]
      exact le_of_eq (by ring)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

noncomputable def boundedSums (T : Finset ℂ) : ℕ → Finset ℂ
  | 0 => {0}
  | n+1 => by
    classical
    exact insert 0 (Finset.image₂ (·+·) T (boundedSums T n))

theorem sum_in_bounded (T : Finset ℂ) (n : ℕ) (s : Multiset ℂ)
    (h : s.card ≤ n) (hm : ∀ a ∈ s, a ∈ T) : s.sum ∈ boundedSums T n := by
  classical
  induction n generalizing s with
  | zero =>
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [this,boundedSums]
  | succ n ih =>
    induction s using Multiset.induction_on with
    | empty => simp [boundedSums]
    | cons a t _ =>
      have ht : t.card ≤ n := by simpa using h
      exact Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
        ⟨a,hm _ (by simp),t.sum,ih _ ht (fun x hx => hm x (by simp [hx])),by simp⟩)

theorem finite_characters (A : Type) [Group A] [Fintype A] : Finite (IrreducibleCharacter A) := by
  classical
  let M := Fintype.card A
  let roots := Polynomial.nthRootsFinset M (1 : ℂ)
  let T := boundedSums roots M
  have values (χ : IrreducibleCharacter A) (g : A) : χ.val g ∈ T := by
    obtain ⟨d,ρ,hρ⟩ := χ.property.1
    have hone : χ.val 1 = (d : ℂ) := by simpa using hρ 1
    have hn := Finset.single_le_sum (f := fun a : A => Complex.normSq (χ.val a))
      (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ (1 : A))
    rw [χ.property.2,hone,Complex.normSq_natCast] at hn
    have hd : d*d ≤ M := by exact_mod_cast hn
    have hdim : d ≤ M := by nlinarith [Nat.zero_le ((d-1)*(d-1)),Nat.le_mul_self d]
    rw [hρ,Matrix.trace_eq_sum_roots_charpoly]
    apply sum_in_bounded
    · simpa [IsAlgClosed.card_roots_eq_natDegree] using hdim
    · intro z hz
      by_cases h0 : d = 0
      · subst d
        simp at hz
      have _ : NeZero d := ⟨h0⟩
      let B : Matrix (Fin d) (Fin d) ℂ := ↑(ρ g)
      have hB : B ^ M = 1 := by
        change (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)^Fintype.card A = 1
        rw [← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one,map_one,Units.val_one]
      have hσ := B.mem_spectrum_of_isRoot_charpoly ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz)
      have hp := spectrum.pow_mem_pow B M hσ
      rw [hB,spectrum.one_eq] at hp
      exact (Polynomial.mem_nthRootsFinset Fintype.card_pos _).mpr hp
  let F (χ : IrreducibleCharacter A) (g : A) : T := ⟨χ.val g,values χ g⟩
  exact Finite.of_injective F (fun a b h => Subtype.ext (funext fun g => congrArg Subtype.val (congrFun h g)))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped ComplexOrder Matrix

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

theorem matrix_trace_inverse (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (t : G) :
    star (Matrix.trace (↑(ρ t) : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.trace (↑(ρ t⁻¹) : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  let R (g : G) : Matrix (Fin d) (Fin d) ℂ := ↑(ρ g)
  let A := ∑ g : G, (R g)ᴴ * R g
  have hpos : A.PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun g _ =>
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit (ρ g).isUnit))
  obtain ⟨U,hU⟩ := hpos.isUnit
  have hm (g h : G) : R (g*h) = R g * R h := by simp [R]
  have hinv : (R t)ᴴ * A * R t = A := by
    calc
      _ = ∑ g : G, (R (g*t))ᴴ * R (g*t) := by
        simp [A,Finset.mul_sum,Finset.sum_mul,hm,Matrix.mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight t) (fun g => (R g)ᴴ * R g)
  let V : Matrix (Fin d) (Fin d) ℂ := ↑U⁻¹
  have hAV : A * V = 1 := hU ▸ U.mul_inv
  have ht : R t * R t⁻¹ = 1 := by rw [← hm,mul_inv_cancel]; simp [R]
  have he : (R t)ᴴ = (↑U : Matrix (Fin d) (Fin d) ℂ) * R t⁻¹ * V := calc
    _ = (R t)ᴴ * (A * ((R t * R t⁻¹)*V)) := by rw [ht,one_mul,hAV,mul_one]
    _ = ((R t)ᴴ * A * R t) * R t⁻¹ * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hinv,hU]
  change star (R t).trace = (R t⁻¹).trace
  rw [← Matrix.trace_conjTranspose,he]
  exact Matrix.trace_units_conj U _

theorem char_inverse (χ : IrreducibleCharacter G) (g : G) : star (χ.val g) = χ.val g⁻¹ := by
  obtain ⟨d,ρ,hρ⟩ := χ.property.1
  rw [hρ,hρ,matrix_trace_inverse ρ]

noncomputable def matrixRep (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp ρ)

omit [Fintype G] in
theorem matrixRep_character (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (g : G) :
    (matrixRep ρ).character g = Matrix.trace (↑(ρ g) : Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.trace_toLin'_eq _

theorem branching_finrank {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    {a b : ℕ} (i : A →* B) (χ : IrreducibleCharacter A) (ψ : IrreducibleCharacter B)
    (ρ : A →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : B →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (hρ : ∀ g, χ.val g = (matrixRep ρ).character g) (hσ : ∀ g, ψ.val g = (matrixRep σ).character g) :
    branching i χ ψ = (Module.finrank ℂ ((matrixRep ρ).IntertwiningMap ((matrixRep σ).comp i)) : ℂ) := by
  let _ : Invertible (Nat.card A : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  calc
    _ = (Nat.card A : ℂ)⁻¹ * ∑ g : A, ψ.val (i g) * χ.val g⁻¹ := by
      rw [branching,div_eq_inv_mul,Nat.card_eq_fintype_card]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [char_inverse,mul_comm]
    _ = _ := by
      simp only [hρ,hσ]
      exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank (matrixRep ρ) ((matrixRep σ).comp i)

end Gaetz

namespace Gaetz

noncomputable def seminormalDiag (x y : ℤ) : ℂ := ((y : ℂ) - x)⁻¹

/-- At the two forbidden distances the switched tableau has coefficient zero. -/
noncomputable def seminormalOff (x y : ℤ) : ℂ :=
  if y-x = 1 ∨ x-y = 1 then 0 else 1 + seminormalDiag x y

theorem seminormalDiag_flip (x y : ℤ) : seminormalDiag y x = -seminormalDiag x y := by
  simp [seminormalDiag,← inv_neg,neg_sub]

theorem seminormalOff_flip (x y : ℤ) :
    seminormalOff x y * seminormalOff y x = 1 - seminormalDiag x y ^ 2 := by
  unfold seminormalOff
  simp only [show (x-y = 1 ∨ y-x = 1) ↔ (y-x = 1 ∨ x-y = 1) from or_comm,seminormalDiag_flip x y]
  split_ifs with h
  · rcases h with h | h
    · have he : (y : ℂ)-x = 1 := by exact_mod_cast h
      simp [seminormalDiag,he]
    · have he : (y : ℂ)-x = -1 := by exact_mod_cast (show y-x = -1 by omega)
      simp [seminormalDiag,he]
  · ring

theorem seminormal_three_diags (x y z : ℤ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    seminormalDiag x y * seminormalDiag y z =
      (seminormalDiag x y + seminormalDiag y z) * seminormalDiag x z := by
  have ha : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy.symm)
  have hb : (z : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hyz.symm)
  have hc : (z : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxz.symm)
  unfold seminormalDiag
  field_simp
  ring

noncomputable def seminormalPair (x y : ℤ) (u v : ℂ) : ℂ :=
  seminormalDiag x y * u + seminormalOff x y * v

theorem seminormal_square (x y : ℤ) (u v : ℂ) :
    seminormalPair x y (seminormalPair x y u v) (seminormalPair y x v u) = u := by
  unfold seminormalPair
  rw [seminormalDiag_flip x y]
  linear_combination u * seminormalOff_flip x y

noncomputable def seminormalLeft (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ :=
  seminormalPair x y (F x y z) (F y x z)

noncomputable def seminormalRight (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ) : ℂ :=
  seminormalPair y z (F x y z) (F x z y)

/-- The three-label braid identity, including blocked row and column switches. -/
theorem seminormal_braid (F : ℤ → ℤ → ℤ → ℂ) (x y z : ℤ)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    seminormalLeft (seminormalRight (seminormalLeft F)) x y z =
      seminormalRight (seminormalLeft (seminormalRight F)) x y z := by
  simp only [seminormalLeft,seminormalRight,seminormalPair]
  rw [seminormalDiag_flip x y,seminormalDiag_flip y z]
  linear_combination
    (F x y z * (seminormalDiag x y - seminormalDiag y z) +
      F y x z * seminormalOff x y - F x z y * seminormalOff y z) * seminormal_three_diags x y z hxy hyz hxz +
    F x y z * seminormalDiag x z * seminormalOff_flip x y -
    F x y z * seminormalDiag x z * seminormalOff_flip y z

end Gaetz

namespace Gaetz

variable {n : ℕ}

theorem growth_order (T : GrowthTableau n) {i j : Fin n} (h : T.box i < T.box j) : i < j := by
  obtain ⟨k,hk,he⟩ := T.prior j _ h
  exact T.inj he ▸ hk

theorem growth_adjacent_cover (T : GrowthTableau (n+1)) (i : Fin n)
    (h : T.box i.castSucc < T.box i.succ) : T.box i.castSucc ⋖ T.box i.succ := by
  refine ⟨h,fun b hb hb' => ?_⟩
  obtain ⟨k,hk,rfl⟩ := T.prior i.succ b hb'
  have hh := growth_order T hb
  change k.val < i.val+1 at hk
  change i.val < k.val at hh
  omega

def axialDistance (T : GrowthTableau (n+1)) (i : Fin n) : ℤ :=
  cellContent (T.box i.succ) - cellContent (T.box i.castSucc)

theorem axialDistance_cover (T : GrowthTableau (n+1)) (i : Fin n)
    (h : T.box i.castSucc < T.box i.succ) : axialDistance T i = 1 ∨ axialDistance T i = -1 := by
  have hc := Prod.covBy_iff.mp (growth_adjacent_cover T i h)
  simp only [Order.covBy_iff_add_one_eq] at hc
  unfold axialDistance cellContent
  omega

theorem axialDistance_incomparable (T : GrowthTableau (n+1)) (i : Fin n)
    (h : ¬ T.box i.castSucc < T.box i.succ) : axialDistance T i ≤ -2 ∨ 2 ≤ axialDistance T i := by
  have neq : T.box i.castSucc ≠ T.box i.succ := T.inj.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
  have hab : ¬ T.box i.castSucc ≤ T.box i.succ := fun he => h (lt_of_le_of_ne he neq)
  have hba : ¬ T.box i.succ ≤ T.box i.castSucc := fun he =>
    (show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_gt (growth_order T (lt_of_le_of_ne he neq.symm))
  rw [Prod.le_def] at hab hba
  unfold axialDistance cellContent
  omega

theorem axialDistance_ne_zero (T : GrowthTableau (n+1)) (i : Fin n) : axialDistance T i ≠ 0 := by
  by_cases h : T.box i.castSucc < T.box i.succ
  · rcases axialDistance_cover T i h with h | h <;> omega
  · rcases axialDistance_incomparable T i h with h | h <;> omega

theorem adjacent_reorder_lt (i : Fin n) {j k : Fin (n+1)} (hj : j < k)
    (hpair : ¬ (j = i.castSucc ∧ k = i.succ)) :
    Equiv.swap i.castSucc i.succ j < Equiv.swap i.castSucc i.succ k := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

def growthSwap (T : GrowthTableau (n+1)) (i : Fin n) (h : ¬ T.box i.castSucc < T.box i.succ) :
    GrowthTableau (n+1) where
  box := T.box ∘ Equiv.swap i.castSucc i.succ
  inj := T.inj.comp (Equiv.swap _ _).injective
  prior j b hb := by
    let s := Equiv.swap i.castSucc i.succ
    obtain ⟨k,hk,rfl⟩ := T.prior (s j) b hb
    have hn : ¬ (k = i.castSucc ∧ s j = i.succ) := by
      rintro ⟨rfl,he⟩
      change T.box i.castSucc < T.box (s j) at hb
      exact h (he ▸ hb)
    have hl := adjacent_reorder_lt i hk hn
    exact ⟨s k,by simpa [s] using hl,by simp [s]⟩

theorem growthSwap_shape (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    growthShape (growthSwap T i h) = growthShape T := by
  apply YoungDiagram.ext
  ext b
  simp only [growthShape,Finset.mem_image,Finset.mem_univ,true_and,growthSwap,Function.comp_apply]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨Equiv.swap i.castSucc i.succ j,by simpa using hj⟩

theorem growthSwap_axialDistance (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    axialDistance (growthSwap T i h) i = -axialDistance T i := by
  simp [axialDistance,growthSwap]

theorem growthSwap_incomparable (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    ¬ (growthSwap T i h).box i.castSucc < (growthSwap T i h).box i.succ := by
  simp only [growthSwap,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  exact fun hc => (show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_gt (growth_order T hc)

theorem growthSwap_invol (T : GrowthTableau (n+1)) (i : Fin n) (h) :
    growthSwap (growthSwap T i h) i (growthSwap_incomparable T i h) = T := by
  apply growth_ext
  simp [growthSwap]

theorem growth_nearby_content (T : GrowthTableau n) {i j : Fin n} (hij : i < j)
    (hgap : j.val ≤ i.val+2) : cellContent (T.box i) ≠ cellContent (T.box j) := by
  intro hc
  have neq := T.inj.ne hij.ne
  obtain hf | hb := content_comparable _ _ hc
  · obtain ⟨r,s,he⟩ : ∃ r s, T.box i = (r,s) := ⟨_,_,rfl⟩
    obtain ⟨u,v,he'⟩ : ∃ u v, T.box j = (u,v) := ⟨_,_,rfl⟩
    rw [he,he'] at hc hf neq
    change (s : ℤ)-r = (v : ℤ)-u at hc
    change r ≤ u ∧ s ≤ v at hf
    have hrs : r < u ∧ s < v := by
      have hh : ¬ (r = u ∧ s = v) := fun he => neq (Prod.ext he.1 he.2)
      omega
    have mid (b : ℕ × ℕ) (hl : (r,s) < b) (hu : b < (u,v)) :
        ∃ k : Fin n, i < k ∧ k < j ∧ T.box k = b := by
      obtain ⟨k,hk,hb⟩ := T.prior j b (he'.symm ▸ hu)
      exact ⟨k,growth_order T (he.symm ▸ hb.symm ▸ hl),hk,hb⟩
    obtain ⟨k,hik,hkj,hk⟩ := mid (r+1,s)
      (Prod.lt_of_lt_of_le (Nat.lt_succ_self _) le_rfl) (Prod.lt_of_le_of_lt hrs.1 hrs.2)
    obtain ⟨l,hil,hlj,hl⟩ := mid (r,s+1)
      (Prod.lt_of_le_of_lt le_rfl (Nat.lt_succ_self _)) (Prod.lt_of_lt_of_le hrs.1 hrs.2)
    have hkl : k = l := by
      simp only [Fin.lt_def] at hik hkj hil hlj
      apply Fin.ext
      omega
    subst l
    have := congrArg Prod.fst (hk.symm.trans hl)
    simp at this
  · exact hij.not_gt (growth_order T (lt_of_le_of_ne hb neq.symm))

end Gaetz

namespace Gaetz

abbrev ShapeTableaux (n : ℕ) (Y : YoungDiagram) := {T : GrowthTableau n // growthShape T = Y}

theorem shapeTableaux_finite (n : ℕ) (Y : YoungDiagram) : Finite (ShapeTableaux n Y) := by
  let f (T : ShapeTableaux n Y) (j : Fin n) : Y.cells := ⟨T.val.box j,by
    obtain ⟨T,rfl⟩ := T
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  exact Finite.of_injective f (fun T U h => Subtype.ext (growth_ext (fun j =>
    congrArg Subtype.val (congrFun h j))))

theorem single_growth_cell (Y Z : YoungDiagram) (hle : Y ≤ Z)
    (hc : Z.cells.card = Y.cells.card+1) :
    ∃ b ∉ Y, Z.cells = insert b Y.cells ∧ ∀ a < b, a ∈ Y := by
  classical
  have hh : (Z.cells \ Y.cells).card = 1 := by rw [Finset.card_sdiff_of_subset hle,hc]; omega
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hh
  have hb' : b ∈ Z.cells ∧ b ∉ Y.cells := Finset.mem_sdiff.mp (by rw [hb]; simp)
  have he : Z.cells = insert b Y.cells := by
    ext x
    constructor
    · intro h
      by_cases hy : x ∈ Y.cells
      · exact Finset.mem_insert_of_mem hy
      · have : x ∈ Z.cells \ Y.cells := Finset.mem_sdiff.mpr ⟨h,hy⟩
        rw [hb,Finset.mem_singleton] at this
        exact Finset.mem_insert.mpr (Or.inl this)
    · intro h
      obtain rfl | hy := Finset.mem_insert.mp h
      · exact hb'.1
      · exact hle hy
  refine ⟨b,hb'.2,he,fun a ha => ?_⟩
  have hh : a ∈ Z.cells := Z.isLowerSet ha.le hb'.1
  rw [he,Finset.mem_insert] at hh
  exact hh.resolve_left ha.ne

theorem growthPrefix_le {n : ℕ} (T : GrowthTableau (n+1)) :
    growthShape (growthPrefix T) ≤ growthShape T := by
  change _ ⊆ (growthShape T).cells
  rw [growthShape_prefix]
  exact Finset.subset_insert _ _

/-- Deleting the last label partitions the basis by diagrams one box smaller. -/
noncomputable def cornerBranchEquiv {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1) :
    ShapeTableaux (n+1) Z ≃ Σ Y : {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}, ShapeTableaux n Y.val := by
  let f (T : ShapeTableaux (n+1) Z) :
      Σ Y : {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}, ShapeTableaux n Y.val :=
    ⟨⟨growthShape (growthPrefix T.val),(growthPrefix_le T.val).trans_eq T.property,growthShape_card _⟩,
      growthPrefix T.val,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro T U he
    have hp : growthPrefix T.val = growthPrefix U.val := congrArg (fun p => p.2.val) he
    have hf := growth_last_fresh T.val
    have hu := (growthShape_prefix T.val).symm.trans
      ((congrArg YoungDiagram.cells (T.property.trans U.property.symm)).trans (growthShape_prefix U.val))
    rw [← hp] at hu
    have hin := Finset.mem_insert_self (T.val.box (Fin.last n)) (growthShape (growthPrefix T.val)).cells
    rw [hu,Finset.mem_insert] at hin
    apply Subtype.ext
    apply growth_ext
    exact Fin.lastCases (hin.resolve_right hf) (fun j => congrArg (fun t : GrowthTableau n => t.box j) hp)
  · rintro ⟨⟨Y,hy,hn⟩,⟨T,ht⟩⟩
    obtain ⟨b,hb,he,hc⟩ := single_growth_cell Y Z hy (by omega)
    change growthShape T = Y at ht
    subst Y
    let U := growthAppend T b hb hc
    have hp : growthPrefix U = T := growth_ext (fun j => by simp [U,growthPrefix,growthAppend])
    have hu : growthShape U = Z := by
      apply YoungDiagram.ext
      rw [growthShape_prefix,hp,he]
      simp [U,growthAppend]
    refine ⟨⟨U,hu⟩,?_⟩
    apply Sigma.ext (Subtype.ext (congrArg growthShape hp))
    exact (Subtype.heq_iff_coe_eq (fun t => by change growthShape t = growthShape (growthPrefix U) ↔ growthShape t = growthShape T; rw [hp])).mpr hp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype B]

theorem fixed_pos_iff (i : A →* B) (x : B) :
    0 < fixed i x ↔ ∃ g : B, ∃ a : A, g⁻¹ * x * g = i a := by
  rw [fixed, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨q, hq⟩⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha⟩ := (fixed_mk_iff i x g).mp hq
      exact ⟨g, a, ha.symm⟩
  · rintro ⟨g, a, ha⟩
    exact ⟨⟨⟨QuotientGroup.mk g, (fixed_mk_iff i x g).mpr ⟨a, ha.symm⟩⟩⟩, inferInstance⟩

omit [Fintype B] in
theorem moved_conj (i : A →* B) (x g : B) : moved i (g⁻¹ * x * g) = moved i x := by
  unfold moved fixed
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAction.toPerm g)
  intro q
  change (g⁻¹ * x * g) • q = q ↔ x • (g • q) = g • q
  simp [mul_smul, inv_smul_eq_iff]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem first_fixed_eq_zero (h0 : Fintype.card (G 0) = 1) {x : G 1} (hx : x ≠ 1) :
    fixed (i 0) x = 0 := by
  by_contra! h
  obtain ⟨g, a, ha⟩ := (fixed_pos_iff (i 0) x).mp (Nat.pos_of_ne_zero h)
  obtain ⟨b, hb⟩ := Fintype.card_eq_one_iff.mp h0
  have : a = 1 := (hb a).trans (hb 1).symm
  apply hx
  simpa [this, mul_assoc] using congrArg (fun z => g * z * g⁻¹) ha

theorem moved_eq_zero_iff (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (n : ℕ) (x : G (n+1)) : moved (i n) x = 0 ↔ x = 1 := by
  refine ⟨?_, fun h => by simp [h, moved, fixed_one]⟩
  induction n with
  | zero =>
    intro h
    by_contra hx
    rw [moved, first_fixed_eq_zero h0 hx, Nat.sub_zero] at h
    exact (Nat.card_pos (α := Cosets (i 0))).ne' h
  | succ n ih =>
    intro h
    have hc := Nat.card_pos (α := Cosets (i (n+1)))
    have hp : 0 < fixed (i (n+1)) x := by unfold moved at h; omega
    obtain ⟨g, a, ha⟩ := (fixed_pos_iff _ _).mp hp
    have hh := moved_conj (i (n+1)) x g
    rw [ha, moved_succ hi ht, h] at hh
    simpa [ih a hh, mul_assoc] using congrArg (fun z => g * z * g⁻¹) ha

theorem coset_faithful (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (n : ℕ) :
    Function.Injective (MulAction.toPermHom (G (n+1)) (Cosets (i n))) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply (moved_eq_zero_iff h0 hi ht n x).mp
  have hall (q : Cosets (i n)) : x • q = q := Equiv.congr_fun hx q
  simp [moved, fixed, hall]

theorem rank_one_symmetric (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) (n : ℕ) :
    Nonempty (G (n+1) ≃* Equiv.Perm (Fin (n+1))) := by
  classical
  let X := Cosets (i n)
  let _ : Fintype X := Fintype.ofFinite X
  have hx : Fintype.card X = n+1 := by simpa [X, Nat.card_eq_fintype_card] using index_eq hi ht n
  let e := (Fintype.equivFin X).trans (finCongr hx)
  let ρ := MulAction.toPermHom (G (n+1)) X
  have hρ : Function.Bijective ρ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨coset_faithful h0 hi ht n, by simp [Fintype.card_perm, hx, tower_order h0 hi ht]⟩
  exact ⟨(MulEquiv.ofBijective ρ hρ).trans (Equiv.permCongrHom e)⟩

end Gaetz

namespace Gaetz

open Equiv

def adjacentPerm (n i : ℕ) : Perm (Fin (n+1)) :=
  if hi : i < n then Equiv.swap (Fin.castSucc ⟨i,hi⟩) (Fin.succ ⟨i,hi⟩) else 1

theorem adjacentPerm_laws (n : ℕ) : AdjacentLaws (adjacentPerm n) n := by
  constructor
  · intro i hi
    simp [adjacentPerm,hi]
  · intro i j hij hj
    have hi : i < n := by omega
    simp only [adjacentPerm,dif_pos hi,dif_pos hj]
    apply Perm.Disjoint.commute
    apply Perm.disjoint_swap_swap
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    simp_all
    omega
  · intro i hj
    have hi : i < n := by omega
    let a : Fin (n+1) := ⟨i,by omega⟩
    let b : Fin (n+1) := ⟨i+1,by omega⟩
    let c : Fin (n+1) := ⟨i+2,by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b,c] at this; omega
    rw [adjacentPerm,adjacentPerm,dif_pos hi,dif_pos hj]
    change swap a b * swap b c * swap a b = swap b c * swap a b * swap b c
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a,c] at this; omega
    apply Equiv.ext
    intro x
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;>
      simp_all [Perm.mul_apply,Equiv.swap_apply_def] <;> grind

/-- The graph of this map is generated by paired adjacent transpositions. The normal-form bound
forces the projection of that graph to the symmetric group to be a bijection. -/
theorem symmetric_lift_exists {M : Type} [Monoid M] {n : ℕ} (s : ℕ → M) (h : AdjacentLaws s n) :
    ∃ f : Perm (Fin (n+1)) →* M, ∀ j : Fin n, f (swap j.castSucc j.succ) = s j := by
  classical
  let t (j : ℕ) := (adjacentPerm n j,s j)
  have ht : AdjacentLaws t n := ⟨fun i hi => Prod.ext ((adjacentPerm_laws n).square i hi) (h.square i hi),
    fun i j hij hj => Prod.ext ((adjacentPerm_laws n).far i j hij hj) (h.far i j hij hj),
    fun i hi => Prod.ext ((adjacentPerm_laws n).braid i hi) (h.braid i hi)⟩
  let S := Submonoid.closure (Set.range (fun j : Fin n => t j))
  let p := (MonoidHom.fst _ _).comp S.subtype
  have gen (j : Fin n) : t j ∈ S := Submonoid.subset_closure ⟨j,rfl⟩
  have hp (j : Fin n) : p ⟨t j,gen j⟩ = swap j.castSucc j.succ := by
    change adjacentPerm n j = _
    simp [adjacentPerm,j.isLt]
  have sur : Function.Surjective p := by
    intro g
    apply Submonoid.induction_of_closure_eq_top_left (motive := fun g => ∃ a : S, p a = g) (Perm.mclosure_swap_castSucc_succ n) g
    · exact ⟨1,p.map_one⟩
    · rintro _ ⟨j,rfl⟩ _ ⟨y,rfl⟩
      exact ⟨⟨t j,gen j⟩*y,by rw [map_mul,hp]⟩
  have mem (x : S) : x.val ∈ adjacentForms t n := by
    apply Submonoid.closure_induction_left (motive := fun v _ => v ∈ adjacentForms t n)
      (one_mem_adjacentForms t n) _ x.property
    rintro _ ⟨j,rfl⟩ y _ hy
    exact adjacentForms_stable ht j j.isLt y hy
  let embed (x : S) : adjacentForms t n := ⟨x.val,mem x⟩
  have inj : Function.Injective embed := fun _ _ he => Subtype.ext (congrArg (fun z : adjacentForms t n => z.val) he)
  let _ := Finite.of_injective embed inj
  let _ := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ Fintype.card (Perm (Fin (n+1))) := by
    have bound := Fintype.card_le_of_injective embed inj
    rw [Fintype.card_coe] at bound
    simpa [Fintype.card_perm] using bound.trans (adjacentForms_card t n)
  let e := MulEquiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sur,le_antisymm hcard (Fintype.card_le_of_surjective p sur)⟩)
  refine ⟨(MonoidHom.snd _ _).comp (S.subtype.comp e.symm.toMonoidHom),fun j => ?_⟩
  change (e.symm (swap j.castSucc j.succ)).val.2 = _
  rw [← hp j]
  exact congrArg (fun x : S => x.val.2) (e.symm_apply_apply ⟨t j,gen j⟩)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

def emptyTuple (k : ℕ) : DiagramsAt k 0 := ⟨fun _ => ⊥,by simp [YoungDiagram.cells_bot]⟩

theorem empty_unique {k : ℕ} (Y : DiagramsAt k 0) : Y = emptyTuple k := by
  apply Subtype.ext
  funext j
  apply YoungDiagram.ext
  have hh := Finset.single_le_sum (f := fun l => (Y.val l).cells.card)
    (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [Y.property] at hh
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)

def oneBox : YoungDiagram where
  cells := {(0,0)}
  isLowerSet := by
    rintro ⟨x,y⟩ ⟨i,j⟩ ⟨h₁,h₂⟩ h
    obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 0 := by simpa using h
    simpa only [Finset.mem_coe,Finset.mem_singleton,Prod.mk.injEq] using (show i = 0 ∧ j = 0 from ⟨Nat.eq_zero_of_le_zero h₁,Nat.eq_zero_of_le_zero h₂⟩)

theorem oneBox_unique (Y : YoungDiagram) (h : Y.cells.card = 1) : Y = oneBox := by
  obtain ⟨⟨a,b⟩,he⟩ := Finset.card_eq_one.mp h
  have hin : (a,b) ∈ Y := by change _ ∈ Y.cells; simp [he]
  have hzero := Y.up_left_mem (Nat.zero_le a) (Nat.zero_le b) hin
  change (0,0) ∈ Y.cells at hzero
  rw [he,Finset.mem_singleton] at hzero
  exact YoungDiagram.ext (he.trans (congrArg (fun z => ({z} : Finset _)) hzero.symm))

def coloredBox {k : ℕ} (j : Fin k) : DiagramsAt k 1 :=
  ⟨fun l => if j = l then oneBox else ⊥, by classical simp [oneBox,YoungDiagram.cells_bot,apply_ite]⟩

theorem coloredBox_bijective (k : ℕ) : Function.Bijective (coloredBox (k := k)) := by
  classical
  constructor
  · intro j l he
    by_contra hn
    have hh := congrArg (fun Y : DiagramsAt k 1 => (Y.val j).cells.card) he
    simp [coloredBox,oneBox,YoungDiagram.cells_bot,(Ne.symm hn)] at hh
  · intro Y
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ l, (Y.val l).cells.card) ≠ 0 by rw [Y.property]; decide)
    have htotal := Finset.sum_erase_add Finset.univ (fun l => (Y.val l).cells.card) (Finset.mem_univ j)
    rw [Y.property] at htotal
    have hone : (Y.val j).cells.card = 1 := by omega
    refine ⟨j,Subtype.ext (funext fun l => ?_)⟩
    by_cases h : j = l
    · subst l; simpa [coloredBox] using (oneBox_unique _ hone).symm
    · have hle := Finset.single_le_sum (f := fun l => (Y.val l).cells.card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase_of_ne_of_mem (Ne.symm h) (Finset.mem_univ l))
      have hz : (Y.val l).cells.card = 0 := by omega
      exact YoungDiagram.ext (by simpa [coloredBox,h,YoungDiagram.cells_bot] using (Finset.card_eq_zero.mp hz).symm)

theorem first_edge {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    diagramEdges d (emptyTuple k) (coloredBox j) = d j := by
  classical
  unfold diagramEdges
  rw [Finset.sum_eq_single j]
  · simp [emptyTuple,coloredBox,oneBox,YoungDiagram.cells_bot]
  · intro l _ hl
    simp [emptyTuple,coloredBox,hl.symm,YoungDiagram.cells_bot]
  · simp

theorem rank_zero_one_branching {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (i : A →* B) (h0 : Fintype.card A = 1) :
    ∃ (d : Fin (Nat.card (IrreducibleCharacter B)) → ℕ)
        (F : IrreducibleCharacter A ≃ DiagramsAt (Nat.card (IrreducibleCharacter B)) 0)
        (L : IrreducibleCharacter B ≃ DiagramsAt (Nat.card (IrreducibleCharacter B)) 1),
      (∀ j, 0 < d j) ∧ ∀ χ ψ, branching i χ ψ = diagramEdges d (F χ) (L ψ) := by
  classical
  let _ := finite_characters B
  let _ := Fintype.ofFinite (IrreducibleCharacter B)
  let k := Nat.card (IrreducibleCharacter B)
  let e : IrreducibleCharacter B ≃ Fin k := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let L := e.trans (Equiv.ofBijective coloredBox (coloredBox_bijective k))
  let F : IrreducibleCharacter A ≃ DiagramsAt k 0 :=
    ⟨fun _ => emptyTuple k,fun _ => trivialChar A,fun χ => (trivial_rank_unique h0 χ).symm,
      fun Y => (empty_unique Y).symm⟩
  choose d hd he using fun j : Fin k => positive_degree (e.symm j)
  refine ⟨d,F,L,hd,fun χ ψ => ?_⟩
  change branching i χ ψ = diagramEdges d (emptyTuple k) (coloredBox (e ψ))
  rw [first_edge,branching_zero i h0]
  simpa only [e.symm_apply_apply] using he (e ψ)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped MonoidAlgebra

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

noncomputable def basedMatrix (ρ : Representation ℂ G V) :
    G →* Matrix.GeneralLinearGroup (Fin (Module.finrank ℂ V)) ℂ :=
  ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toAlgHom.toRingHom.toMonoidHom.comp ρ).toHomUnits

omit [Fintype G] in
theorem based_trace (ρ : Representation ℂ G V) (g : G) :
    Matrix.trace (↑(basedMatrix ρ g) : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) = ρ.character g := by
  change (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (ρ g)).trace = _
  exact (LinearMap.trace_eq_matrix_trace _ _ _).symm

theorem norm_iff_end_one (ρ : Representation ℂ G V) :
    (∑ g : G, Complex.normSq (ρ.character g)) = (Fintype.card G : ℝ) ↔
      Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1 := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hc (g : G) : star (ρ.character g) = ρ.character g⁻¹ := by
    simpa only [based_trace] using matrix_trace_inverse (basedMatrix ρ) g
  have hh := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [Nat.card_eq_fintype_card] at hh
  have he (g : G) : ρ.character g * ρ.character g⁻¹ = (Complex.normSq (ρ.character g) : ℂ) := by
    rw [← hc]; exact Complex.mul_conj _
  simp_rw [he] at hh
  rw [← Complex.ofReal_sum] at hh
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq := (inv_mul_eq_iff_eq_mul₀ hcard).mp hh
  constructor
  · intro hn
    rw [hn] at eq
    have H : (Module.finrank ℂ (ρ.IntertwiningMap ρ) : ℂ) = 1 := by
      push_cast at eq
      exact mul_left_cancel₀ hcard (by simpa using eq.symm)
    exact_mod_cast H
  · intro hn
    rw [hn] at eq
    exact_mod_cast (by simpa using eq : ((∑ g, Complex.normSq (ρ.character g) : ℝ) : ℂ) = (Fintype.card G : ℂ))

omit [FiniteDimensional ℂ V] in
theorem simple_of_end_one (ρ : Representation ℂ G V) [Nontrivial V]
    (h : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1) : ρ.IsIrreducible := by
  have _ : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let A := ℂ[G]
  let W := ρ.asModule
  let _ : Nontrivial W := inferInstanceAs (Nontrivial V)
  have he : Module.finrank ℂ (Module.End A W) = 1 :=
    (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq.symm.trans h
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  rw [isSimpleModule_iff]
  refine ⟨fun P => or_iff_not_imp_left.mpr (fun hP => ?_)⟩
  obtain ⟨Q,hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl P
  obtain ⟨x,hx,hx0⟩ := P.ne_bot_iff.mp hP
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Module.End A W) one_ne_zero).mp he (P.projection Q hQ)
  have hh : c • x = x := (LinearMap.congr_fun hc x).trans (P.projection_apply_of_mem_left hQ hx)
  obtain rfl : c = 1 := smul_left_injective ℂ hx0 (hh.trans (one_smul ℂ x).symm)
  rw [one_smul] at hc
  rw [← P.range_projection hQ,← hc]
  exact LinearMap.range_id

noncomputable def packIrrep (ρ : Representation ℂ G V) [ρ.IsIrreducible] : IrreducibleCharacter G :=
  ⟨ρ.character,⟨⟨_,basedMatrix ρ,fun g => (based_trace ρ g).symm⟩,
    (norm_iff_end_one _).mpr (Representation.IsIrreducible.finrank_intertwiningMap_self _)⟩⟩

theorem unpackIrrep (χ : IrreducibleCharacter G) :
    ∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      (matrixRep ρ).IsIrreducible ∧ χ.val = (matrixRep ρ).character := by
  obtain ⟨d,ρ,hρ⟩ := χ.property.1
  have hh : χ.val = (matrixRep ρ).character := funext fun g => (hρ g).trans (matrixRep_character _ _).symm
  have hd : d ≠ 0 := by
    obtain ⟨a,ha,he⟩ := positive_degree χ
    have hv : χ.val 1 = (d : ℂ) := by simpa using hρ 1
    have had : a = d := by exact_mod_cast he.symm.trans hv
    omega
  have _ : NeZero d := ⟨hd⟩
  exact ⟨d,ρ,simple_of_end_one _ ((norm_iff_end_one _).mp (hh ▸ χ.property.2)),hh⟩

end Gaetz

namespace Gaetz

variable {I : Type} [DecidableEq I]

noncomputable def wordStep (i j : I) (F : (I → ℤ) → ℂ) (w : I → ℤ) : ℂ :=
  seminormalPair (w i) (w j) (F w) (F (w ∘ Equiv.swap i j))

theorem wordStep_square (i j : I) (F : (I → ℤ) → ℂ) (w : I → ℤ) :
    wordStep i j (wordStep i j F) w = F w := by
  have he : (w ∘ Equiv.swap i j) ∘ Equiv.swap i j = w := by funext a; simp
  simpa only [wordStep,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,he] using
    (seminormal_square (w i) (w j) (F w) (F (w ∘ Equiv.swap i j)))

theorem wordStep_commute (i j k l : I) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (F : (I → ℤ) → ℂ) (w : I → ℤ) :
    wordStep i j (wordStep k l F) w = wordStep k l (wordStep i j F) w := by
  have hc : (w ∘ Equiv.swap i j) ∘ Equiv.swap k l = (w ∘ Equiv.swap k l) ∘ Equiv.swap i j := by
    funext a
    by_cases h : a = i <;> by_cases h' : a = j <;> by_cases h'' : a = k <;> by_cases h''' : a = l <;>
      simp_all [Equiv.swap_apply_def] <;> grind
  simp only [wordStep,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl,Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,hc,seminormalPair]
  ring

set_option maxHeartbeats 800000 in
theorem wordStep_braid (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : (I → ℤ) → ℂ) (w : I → ℤ) (hxy : w i ≠ w j) (hyz : w j ≠ w k) (hxz : w i ≠ w k) :
    wordStep i j (wordStep j k (wordStep i j F)) w =
      wordStep j k (wordStep i j (wordStep j k F)) w := by
  let v (x y z : ℤ) (a : I) := if a = i then x else if a = j then y else if a = k then z else w a
  have ho : v (w i) (w j) (w k) = w := by funext a; dsimp [v]; split_ifs <;> simp_all
  have hl (x y z : ℤ) : v x y z ∘ Equiv.swap i j = v y x z := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> simp_all [v,Equiv.swap_apply_def]
    grind
  have hr (x y z : ℤ) : v x y z ∘ Equiv.swap j k = v x z y := by
    funext a
    by_cases ha : a = i <;> by_cases hb : a = j <;> by_cases hc : a = k <;> simp_all [v,Equiv.swap_apply_def] <;> grind
  have hL (f : (I → ℤ) → ℂ) (x y z : ℤ) : wordStep i j f (v x y z) =
      seminormalLeft (fun a b c => f (v a b c)) x y z := by
    unfold wordStep seminormalLeft
    rw [hl]
    simp [v,hij.symm]
  have hR (f : (I → ℤ) → ℂ) (x y z : ℤ) : wordStep j k f (v x y z) =
      seminormalRight (fun a b c => f (v a b c)) x y z := by
    unfold wordStep seminormalRight
    rw [hr]
    simp [v,hij.symm,hik.symm,hjk.symm]
  conv_lhs => arg 4; rw [← ho]
  conv_rhs => arg 4; rw [← ho]
  simp_rw [hL,hR,hL,hR]
  exact seminormal_braid (fun x y z => F (v x y z)) (w i) (w j) (w k) hxy hyz hxz

end Gaetz

namespace Gaetz

abbrev YoungShapes (n : ℕ) := {Y : YoungDiagram // Y.cells.card = n}

theorem cellsOfRows_card (l : List ℕ) : (YoungDiagram.cellsOfRowLens l).card = l.sum := by
  induction l with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a l ih =>
    rw [YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ h1 h2
      obtain ⟨⟨k,z⟩,_,he⟩ := Finset.mem_map.mp h2
      have hh : k+1 = i := congrArg Prod.fst he
      simp at h1
      omega

def partitionShape {n : ℕ} (p : n.Partition) : YoungShapes n := by
  let l := p.parts.sort (· ≥ ·)
  have hs : l.SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  refine ⟨YoungDiagram.ofRowLens l hs,?_⟩
  change (YoungDiagram.cellsOfRowLens l).card = n
  rw [cellsOfRows_card]
  exact (congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))).trans p.parts_sum

theorem partitionShape_injective {n : ℕ} : Function.Injective (partitionShape (n := n)) := by
  intro p q he
  let rows (p : n.Partition) := p.parts.sort (· ≥ ·)
  have hrows (p : n.Partition) : (partitionShape p).val.rowLens = rows p := by
    refine YoungDiagram.rowLens_ofRowLens_eq_self (hw := (Multiset.pairwise_sort _ _).sortedGE) (fun x hx => p.parts_pos ?_)
    rw [← Multiset.sort_eq p.parts (· ≥ ·)]
    exact hx
  have hh := congrArg (fun z : YoungShapes n => z.val.rowLens) he
  rw [hrows,hrows] at hh
  apply Nat.Partition.ext
  simpa only [rows,Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hh

end Gaetz

namespace Gaetz

theorem tableau_nonempty {n : ℕ} (Y : YoungDiagram) (hy : Y.cells.card = n) :
    Nonempty (ShapeTableaux n Y) := by
  classical
  induction n generalizing Y with
  | zero =>
    let T : GrowthTableau 0 := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    refine ⟨⟨T,YoungDiagram.ext ?_⟩⟩
    rw [Finset.card_eq_zero.mp hy]
    simp [growthShape]
  | succ n ih =>
    have hn : Y.cells.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b,hb,hmax⟩ := Y.cells.exists_max_image (fun b => b.1+b.2) hn
    let Z : YoungDiagram := ⟨Y.cells.erase b,by
      intro u v hvu hu
      have hh := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨?_,Y.isLowerSet hvu hh.2⟩
      intro hvb
      subst v
      have hsum : u.1+u.2 ≤ b.1+b.2 := hmax u hh.2
      have h₁ := hvu.1
      have h₂ := hvu.2
      exact hh.1 (Prod.ext (by omega) (by omega))⟩
    have hz : Z.cells.card = n := by
      change (Y.cells.erase b).card = _
      rw [Finset.card_erase_of_mem hb,hy]
      omega
    obtain ⟨T⟩ := ih Z hz
    have hle : Z ≤ Y := fun c (hc : c ∈ Y.cells.erase b) => Finset.mem_of_mem_erase hc
    exact ⟨(cornerBranchEquiv Y hy).symm ⟨⟨Z,hle,hz⟩,T⟩⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

def extendPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j => (p j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j => (p.symm j).castSucc)
  left_inv := Fin.lastCases (by simp) (fun j => by simp)
  right_inv := Fin.lastCases (by simp) (fun j => by simp)

def permIncl (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) where
  toFun := extendPerm
  map_one' := Equiv.ext (Fin.lastCases (by simp [extendPerm]) (fun j => by simp [extendPerm]))
  map_mul' p q := Equiv.ext (Fin.lastCases (by simp [extendPerm]) (fun j => by simp [extendPerm]))

def baseIncl (H : Type) [Group H] (n : ℕ) : (Fin n → H) →* (Fin (n+1) → H) where
  toFun f := Fin.lastCases 1 f
  map_one' := funext (Fin.lastCases (by simp) (fun j => by simp))
  map_mul' f g := funext (Fin.lastCases (by simp) (fun j => by simp))

def stdIncl (H : Type) [Group H] (n : ℕ) : Wreath H n →* Wreath H (n+1) :=
  SemidirectProduct.map (baseIncl H n) (permIncl n) (fun p => by
    ext f j
    change Fin.lastCases (motive := fun _ => H) 1 (fun k => f (p.symm k)) j = Fin.lastCases (motive := fun _ => H) 1 f (Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun k => (p.symm k).castSucc) j)
    exact Fin.lastCases (by simp) (fun k => by simp) j)

theorem stdIncl_injective (H : Type) [Group H] (n : ℕ) : Function.Injective (stdIncl H n) := by
  intro x y he
  apply SemidirectProduct.ext
  · funext j
    simpa [stdIncl, baseIncl] using congrArg (fun w => w.left j.castSucc) he
  · apply Equiv.ext
    intro j
    simpa [stdIncl, permIncl, extendPerm] using congrArg (fun w => w.right j.castSucc) he

theorem wreath_card (H : Type) [Group H] [Fintype H] (n : ℕ) :
    Nat.card (Wreath H n) = Fintype.card H ^ n * n.factorial := by
  rw [Nat.card_congr SemidirectProduct.equivProd]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem glue_wreath {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n+1))
    (h : ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) (x : G n), f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x)) :
    ∃ f : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, f (n+1) (i n x) = stdIncl (G 1) n (f n x) := by
  let inst (n : ℕ) : Finite (Wreath (G 1) n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact glue_choices (X := fun n => G n ≃* Wreath (G 1) n)
    (fun n e f => ∀ x, f (i n x) = stdIncl (G 1) n (e x)) h

/-- Left translations on labelled blocks give the wreath product multiplication.
The cocycle is indexed by the destination block. -/
def wreathHom {H K : Type} [Group H] [Group K] {n : ℕ}
    (π : K →* Equiv.Perm (Fin n)) (c : K → Fin n → H)
    (hc1 : ∀ j, c 1 j = 1)
    (hcm : ∀ a b j, c (a*b) j = c a j * c b ((π a).symm j)) :
    K →* Wreath H n where
  toFun g := ⟨c g, π g⟩
  map_one' := SemidirectProduct.ext (funext hc1) π.map_one
  map_mul' a b := SemidirectProduct.ext (funext (hcm a b)) (π.map_mul a b)

theorem wreath_recognition {H K : Type} [Group H] [Group K] [Fintype H] [Fintype K] {n : ℕ}
    (F : K →* Wreath H n) (hf : Function.Injective F)
    (hc : Fintype.card K = Fintype.card H ^ n * n.factorial) : Nonempty (K ≃* Wreath H n) := by
  let _ : Finite (Wreath H n) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let _ := Fintype.ofFinite (Wreath H n)
  exact ⟨MulEquiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hf, by rw [← Nat.card_eq_fintype_card (α := Wreath H n), wreath_card, hc]⟩)⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

noncomputable def stabilizer_fiber (i : A →* B) (hi : Function.Injective i) (p : B → Prop)
    (hp : ∀ g x, p (g⁻¹ * x * g) ↔ p x) (q : Cosets i) :
    {a : A // p (i a)} ≃ {x : {x // p x} // x.val • q = q} := by
  classical
  apply Classical.choice
  induction q using QuotientGroup.induction_on with
  | H g =>
    let emb (a : {a : A // p (i a)}) : {x : {x // p x} // x.val • (QuotientGroup.mk g : Cosets i) = QuotientGroup.mk g} :=
      ⟨⟨g * i a * g⁻¹, (hp g _).mp (by simpa [mul_assoc] using a.property)⟩,
        (fixed_mk_iff _ _ _).mpr ⟨a, by simp [mul_assoc]⟩⟩
    apply Nonempty.intro
    apply Equiv.ofBijective emb
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hi
      have h := congrArg (fun z => z.val.val) hab
      simpa [emb] using h
    · rintro ⟨⟨x, hx⟩, hq⟩
      obtain ⟨a, ha⟩ := (fixed_mk_iff _ _ _).mp hq
      refine ⟨⟨a, ha.symm ▸ (hp g x).mpr hx⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      simp [emb, ha, mul_assoc]

omit [Fintype A] in
/-- Count a conjugation-stable set of elements fixing a point in two orders. -/
theorem count_fixed_pairs (i : A →* B) (hi : Function.Injective i) (p : B → Prop)
    (hp : ∀ g x, p (g⁻¹ * x * g) ↔ p x) (v : ℕ) (hv : ∀ x, p x → fixed i x = v) :
    Nat.card {x // p x} * v = Nat.card (Cosets i) * Nat.card {a // p (i a)} := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  let e := stabilizer_fiber i hi p hp
  let swap : (Σ x : {x // p x}, {q : Cosets i // x.val • q = q}) ≃
      (Σ q : Cosets i, {x : {x // p x} // x.val • q = q}) :=
    ⟨fun z => ⟨z.2.val, z.1, z.2.property⟩, fun z => ⟨z.2.val, z.1, z.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h := Nat.card_congr swap
  rw [Nat.card_sigma, Nat.card_sigma] at h
  change (∑ x : {x // p x}, fixed i x) = _ at h
  simpa only [fun x : {x // p x} => hv x x.property, fun q => (Nat.card_congr (e q)).symm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] using h

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def firstMap (i : ∀ n, G n →* G (n+1)) : (n : ℕ) → G 1 →* G (n+1)
  | 0 => MonoidHom.id _
  | n+1 => (i (n+1)).comp (firstMap i n)

theorem first_moved_iff (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 0 < r) (x : G 1) : moved (i 0) x = r ↔ x ≠ 1 := by
  by_cases hx : x = 1
  · simp [hx, moved, fixed_one, hr.ne]
  · simp [hx, moved, first_fixed_eq_zero h0 hx, first_index hi ht]

theorem moved_iff_from_first (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r)
    (n : ℕ) (x : G (n+1)) :
    moved (i n) x = r ↔ ∃ a : G 1, a ≠ 1 ∧ IsConj (firstMap i n a) x := by
  induction n with
  | zero =>
    rw [first_moved_iff h0 hi ht hr]
    constructor
    · exact fun h => ⟨x, h, IsConj.refl _⟩
    · rintro ⟨a, ha, hc⟩ rfl
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      apply ha
      simpa [firstMap, mul_assoc] using congrArg (fun z => g⁻¹ * z * g) hg
  | succ n ih =>
    constructor
    · intro hx
      have hp : 0 < fixed (i (n+1)) x := by
        unfold moved at hx
        rw [index_eq hi ht, Nat.mul_succ] at hx
        by_contra! hq
        rw [Nat.eq_zero_of_le_zero hq, Nat.sub_zero] at hx
        have hpos : 0 < r*(n+1) := Nat.mul_pos hr (Nat.succ_pos n)
        omega
      obtain ⟨g, y, hy⟩ := (fixed_pos_iff _ _).mp hp
      have hm := moved_conj (i (n+1)) x g
      rw [hy, moved_succ hi ht, hx] at hm
      obtain ⟨a, ha, hconj⟩ := (ih y).mp hm
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      have hc : IsConj (firstMap i (n+1) a) (i (n+1) y) := isConj_iff.mpr ⟨i (n+1) u, by simpa [firstMap] using congrArg (i (n+1)) hu⟩
      refine ⟨a, ha, hc.trans (isConj_iff.mpr ⟨g, ?_⟩)⟩
      simp [← hy, mul_assoc]
    · rintro ⟨a, ha, hc⟩
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      have h := moved_conj (i (n+1)) (firstMap i (n+1) a) g⁻¹
      rw [inv_inv] at h
      rw [h]
      change moved _ (i (n+1) _) = _
      rw [moved_succ hi ht]
      exact (ih _).mpr ⟨a, ha, IsConj.refl _⟩

theorem count_minimal (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r) (n : ℕ) :
    Nat.card {x : G (n+1) // moved (i n) x = r} = (n+1)*(r-1) := by
  classical
  induction n with
  | zero =>
    rw [Nat.card_congr (Equiv.subtypeEquivRight (first_moved_iff h0 hi ht hr)),
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, tower_order h0 hi ht]
    simp
  | succ n ih =>
    let p (x : G (n+2)) := moved (i (n+1)) x = r
    have hc := count_fixed_pairs (i (n+1)) (hi _) p
      (fun g x => by simp [p, moved_conj]) (r*(n+1)) (by
        intro x hx
        change Nat.card (Cosets (i (n+1))) - fixed (i (n+1)) x = r at hx
        rw [index_eq hi ht, Nat.mul_succ] at hx
        have hl := fixed_le (i (n+1)) x
        rw [index_eq hi ht, Nat.mul_succ] at hl
        omega)
    have hsub := Nat.card_congr (Equiv.subtypeEquivRight
      (show ∀ x : G (n+1), p (i (n+1) x) ↔ moved (i n) x = r by simp [p, moved_succ hi ht]))
    rw [index_eq hi ht, hsub, ih] at hc
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r*(n+1) by positivity)
    exact hc.trans (by ring)

end Gaetz

namespace Gaetz

variable {n : ℕ} {Y : YoungDiagram}

def contentWord (T : ShapeTableaux n Y) (j : Fin n) : ℤ := cellContent (T.val.box j)

theorem contentWord_injective : Function.Injective (contentWord (n := n) (Y := Y)) :=
  fun _ _ he => Subtype.ext (growth_content_injective he)

def switchedTableau (i : Fin n) (T : ShapeTableaux (n+1) Y) (h : ¬ T.val.box i.castSucc < T.val.box i.succ) :
    ShapeTableaux (n+1) Y := ⟨growthSwap T.val i h,(growthSwap_shape T.val i h).trans T.property⟩

noncomputable def seminormalGenerator (i : Fin n) :
    Module.End ℂ (ShapeTableaux (n+1) Y → ℂ) := by
  classical
  let w (T : ShapeTableaux (n+1) Y) := contentWord T
  let S (T : ShapeTableaux (n+1) Y) := if h : T.val.box i.castSucc < T.val.box i.succ then T
    else switchedTableau i T h
  exact
    { toFun := fun f T => seminormalPair (w T i.castSucc) (w T i.succ) (f T) (f (S T))
      map_add' := by intro f g; funext T; simp [seminormalPair]; ring
      map_smul' := by intro c f; funext T; simp [seminormalPair]; ring }

theorem generator_content (i : Fin n) (F : (Fin (n+1) → ℤ) → ℂ) :
    seminormalGenerator (Y := Y) i (F ∘ contentWord) =
      wordStep i.castSucc i.succ F ∘ contentWord := by
  classical
  funext T
  change seminormalPair _ _ _ (F (contentWord (if h : T.val.box i.castSucc < T.val.box i.succ then T
    else switchedTableau i T h))) = _
  by_cases h : T.val.box i.castSucc < T.val.box i.succ
  · have hc := axialDistance_cover T.val i h
    have hz : seminormalOff (contentWord T i.castSucc) (contentWord T i.succ) = 0 := by
      unfold seminormalOff
      apply if_pos
      change axialDistance T.val i = 1 ∨ _ = 1
      unfold axialDistance at hc ⊢
      change _ ∨ cellContent (T.val.box i.castSucc) - cellContent (T.val.box i.succ) = 1
      omega
    simp [wordStep,seminormalPair,Function.comp_apply,hz]
  · rw [dif_neg h]
    rfl

theorem seminormalGenerator_square (i : Fin n) :
    seminormalGenerator (Y := Y) i * seminormalGenerator i = 1 := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator i (F ∘ contentWord)) T = _
  rw [generator_content,generator_content]
  exact wordStep_square _ _ _ _

theorem seminormalGenerator_distant (i j : Fin n) (h : i.val+1 < j.val) :
    Commute (seminormalGenerator (Y := Y) i) (seminormalGenerator (Y := Y) j) := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator j (F ∘ contentWord)) T =
    seminormalGenerator j (seminormalGenerator i (F ∘ contentWord)) T
  rw [generator_content,generator_content,generator_content,generator_content]
  apply wordStep_commute
  all_goals simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]; omega

theorem seminormalGenerator_braid (i j : Fin n) (h : i.val+1 = j.val) :
    seminormalGenerator (Y := Y) i * seminormalGenerator j * seminormalGenerator i =
      seminormalGenerator j * seminormalGenerator i * seminormalGenerator j := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨F,hF⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
  subst f
  funext T
  change seminormalGenerator i (seminormalGenerator j (seminormalGenerator i (F ∘ contentWord))) T =
    seminormalGenerator j (seminormalGenerator i (seminormalGenerator j (F ∘ contentWord))) T
  simp only [generator_content,Function.comp_apply]
  have he : j.castSucc = i.succ := Fin.ext h.symm
  rw [he]
  apply wordStep_braid
  · exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
  · exact (show i.succ < j.succ from by change i.val+1 < j.val+1; omega).ne
  · exact (show i.castSucc < j.succ from by change i.val < j.val+1; omega).ne
  all_goals apply growth_nearby_content T.val <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open Equiv

def colorStabilizer (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin n → C) : Subgroup (Wreath H n) where
  carrier := {g | ∀ j, col (g.right j) = col j}
  one_mem' := fun _ => rfl
  mul_mem' {a b} ha hb j := (ha (b.right j)).trans (hb j)
  inv_mem' {a} ha j := by simpa using (ha (a.right.symm j)).symm

theorem permIncl_range (n : ℕ) (p : Perm (Fin (n+1))) (h : p (Fin.last n) = Fin.last n) :
    ∃ π, permIncl n π = p := by
  let e := finSuccAboveEquiv (Fin.last n)
  have he (j : Fin n) : (e j).val = j.castSucc := by simp [e,finSuccAboveEquiv_apply]
  have hiff (x : Fin (n+1)) : p x ≠ Fin.last n ↔ x ≠ Fin.last n := by
    conv_lhs => rw [← h]
    exact p.injective.ne_iff
  let q := p.subtypePerm (p := fun j => j ≠ Fin.last n) hiff
  let π := e.symm.permCongr q
  refine ⟨π,Equiv.ext (fun j => ?_)⟩
  refine Fin.lastCases (by simpa [permIncl,extendPerm] using h.symm) (fun k => ?_) j
  change Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n) (fun i => (π i).castSucc) k.castSucc = p k.castSucc
  rw [Fin.lastCases_castSucc,← he,← he]
  exact congrArg Subtype.val (e.apply_symm_apply (q (e k)))

theorem color_coset_iff (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C)
    (a b : Wreath H (n+1)) :
    b ∈ DoubleCoset.doubleCoset a (stdIncl H n).range (colorStabilizer H col) ↔
      col (a.right.symm (Fin.last n)) = col (b.right.symm (Fin.last n)) := by
  classical
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_,⟨l,rfl⟩,k,hk,rfl⟩
    change col _ = col (k.right.symm (a.right.symm ((extendPerm l.right).symm (Fin.last n))))
    have he : (extendPerm l.right).symm (Fin.last n) = Fin.last n := by simp [extendPerm]
    rw [he]
    simpa using (hk (k.right.symm (a.right.symm (Fin.last n))))
  · intro hc
    let x := a.right.symm (Fin.last n)
    let y := b.right.symm (Fin.last n)
    let s := swap x y
    let p : Perm (Fin (n+1)) := b.right * s * a.right⁻¹
    have hp : p (Fin.last n) = Fin.last n := by
      change b.right (s x) = Fin.last n
      simp [s,y]
    obtain ⟨π,hπ⟩ := permIncl_range n p hp
    let l := stdIncl H n (SemidirectProduct.inr π)
    have hl : l.right = p := hπ
    let k := a⁻¹ * l⁻¹ * b
    have hk : k.right = s := by
      change a.right⁻¹ * l.right⁻¹ * b.right = s
      rw [hl]
      dsimp [p]
      simp [mul_assoc,s]
    refine ⟨l,⟨_,rfl⟩,k,?_,by dsimp [k]; group⟩
    intro j
    rw [hk]
    by_cases h : j = x
    · simpa only [h,s,swap_apply_left] using hc.symm
    by_cases h' : j = y
    · simpa only [h',s,swap_apply_right] using hc
    rw [show s j = j from swap_apply_of_ne_of_ne h h']

theorem color_intersection (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C)
    (a : Wreath H (n+1)) (v : Wreath H n) :
    a⁻¹ * stdIncl H n v * a ∈ colorStabilizer H col ↔
      v ∈ colorStabilizer H (fun j : Fin n => col (a.right.symm j.castSucc)) := by
  change (∀ z, col (a.right.symm ((extendPerm v.right) (a.right z))) = col z) ↔ _
  constructor
  · intro h j
    simpa [extendPerm] using h (a.right.symm j.castSucc)
  · intro h z
    obtain ⟨y,rfl⟩ := a.right.symm.surjective z
    rw [a.right.apply_symm_apply]
    refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [extendPerm]
    · simpa [extendPerm] using h j

/-- The nonempty colors index the actual double cosets used in the Mackey restriction. -/
noncomputable def colorDoubleCosets (H : Type) [Group H] {n : ℕ} {C : Type} (col : Fin (n+1) → C) :
    DoubleCoset.Quotient (G := Wreath H (n+1)) (stdIncl H n).range (colorStabilizer H col) ≃ Set.range col := by
  classical
  let f (g : Wreath H (n+1)) : Set.range col := ⟨col (g.right.symm (Fin.last n)),_,rfl⟩
  let F : DoubleCoset.Quotient (G := Wreath H (n+1)) (stdIncl H n).range (colorStabilizer H col) → Set.range col :=
    Quotient.lift f (fun a b h => Subtype.ext ((color_coset_iff H col a b).mp
      (DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.rel_iff.mp h))))
  apply Equiv.ofBijective F
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h =>
        intro he
        exact Quotient.sound (DoubleCoset.rel_iff.mpr (DoubleCoset.mem_doubleCoset.mp
          ((color_coset_iff _ _ _ _).mpr (congrArg Subtype.val he))))
  · rintro ⟨_,j,rfl⟩
    refine ⟨Quotient.mk _ (SemidirectProduct.inr (swap (Fin.last n) j)),Subtype.ext ?_⟩
    change col ((swap (Fin.last n) j).symm (Fin.last n)) = col j
    simp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

def StandardInitialSegments {G : ℕ → Type} [∀ n, Group (G n)]
    (i : ∀ n, G n →* G (n+1)) : Prop :=
  ∀ m : ℕ, ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
    ∀ (n : Fin m) (x : G n), f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x)

def HasYoungBranching {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (i : ∀ n, G n →* G (n+1)) : Prop :=
  ∃ (k : ℕ) (d : Fin k → ℕ) (f : ∀ n, IrreducibleCharacter (G n) ≃ DiagramsAt k n),
    (∀ j, 0 < d j) ∧ ∀ n χ ψ, branching (i n) χ ψ = diagramEdges d (f n χ) (f (n+1) ψ)

noncomputable abbrev wreathFintype (H : Type) [Group H] [Fintype H] (n : ℕ) :
    Fintype (Wreath H n) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def WreathBranching (H : Type) [Group H] [Fintype H] : Prop :=
  @HasYoungBranching (Wreath H) (fun _ => inferInstance) (wreathFintype H) (stdIncl H)

theorem assemble {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} {r : ℕ}
    (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    (hseg : StandardInitialSegments i) (hw : WreathBranching (G 1)) :
    HasYoungBranching i ∧ Fintype.card (G 1) = r ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) := by
  let _ := wreathFintype (G 1)
  obtain ⟨e,he⟩ := glue_wreath i hseg
  obtain ⟨k,d,f,hd,hf⟩ := hw
  refine ⟨⟨k,d,fun n => (charEquiv (e n)).trans (f n),hd,?_⟩,
    by simpa using tower_order h0 hi ht 1, fun n => ⟨e n⟩⟩
  intro n χ ψ
  exact (branching_transport _ _ _ _ (he n) χ ψ).trans (hf _ _ _)

theorem wreath_when_one {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) (n : ℕ) :
    Nonempty (G n ≃* Wreath (G 1) n) := by
  have hh : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hh
  let _ : Subsingleton (G 1) := ⟨fun x y => (ha x).trans (ha y).symm⟩
  have e : Equiv.Perm (Fin n) ≃* Wreath (G 1) n := MulEquiv.ofBijective SemidirectProduct.inr
    ⟨fun x y h => congrArg SemidirectProduct.right h,
      fun g => ⟨g.right, SemidirectProduct.ext (Subsingleton.elim _ _) rfl⟩⟩
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h0
    let _ : Subsingleton (G 0) := ⟨fun a b => (hx a).trans (hx b).symm⟩
    exact ⟨(MulEquiv.ofBijective (1 : G 0 →* Equiv.Perm (Fin 0))
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩).trans e⟩
  | succ n =>
    obtain ⟨f⟩ := rank_one_symmetric h0 hi ht n
    exact ⟨f.trans e⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H X : Type} [Group H] {n : ℕ}

def coordinatePerm (w : Wreath H n) : Equiv.Perm (Fin n × H) where
  toFun x := (w.right x.1, w.left (w.right x.1) * x.2)
  invFun x := (w.right.symm x.1, (w.left x.1)⁻¹ * x.2)
  left_inv := by rintro ⟨j,a⟩; simp
  right_inv := by rintro ⟨j,a⟩; simp

def coordinateHom (H : Type) [Group H] (n : ℕ) : Wreath H n →* Equiv.Perm (Fin n × H) where
  toFun := coordinatePerm
  map_one' := Equiv.ext (fun x => by simp [coordinatePerm])
  map_mul' w v := by
    apply Equiv.ext
    rintro ⟨j,a⟩
    change (w.right (v.right j), (w.left _ * v.left (w.right.symm (w.right (v.right j)))) * a) =
      (w.right (v.right j), w.left _ * (v.left _ * a))
    simp [mul_assoc,coordinatePerm]

theorem coordinate_injective : Function.Injective (coordinateHom H n) := by
  intro u v h
  have hr : u.right = v.right := Equiv.ext (fun j => congrArg (fun p : Equiv.Perm (Fin n × H) => (p (j,1)).1) h)
  apply SemidirectProduct.ext _ hr
  funext j
  have h' := congrArg (fun p : Equiv.Perm (Fin n × H) => (p (u.right.symm j,1)).2) h
  simpa [coordinateHom,coordinatePerm,hr] using h'

noncomputable def chartHom (e : Fin n × H ↪ X) : Wreath H n →* Equiv.Perm X :=
  (Equiv.Perm.viaEmbeddingHom e).comp (coordinateHom H n)

theorem chart_injective (e : Fin n × H ↪ X) : Function.Injective (chartHom e) :=
  (Equiv.Perm.viaEmbeddingHom_injective e).comp coordinate_injective

theorem chart_apply (e : Fin n × H ↪ X) (w : Wreath H n) (j : Fin n) (a : H) :
    chartHom e w (e (j,a)) = e (w.right j,w.left (w.right j)*a) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

theorem chart_outside (e : Fin n × H ↪ X) (w : Wreath H n) (x : X) (hx : x ∉ Set.range e) :
    chartHom e w x = x := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx

theorem chart_extends (e : Fin n × H ↪ X) (E : Fin (n+1) × H ↪ X)
    (h : ∀ j a, E (j.castSucc,a) = e (j,a)) (w : Wreath H n) :
    chartHom E (stdIncl H n w) = chartHom e w := by
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range E
  · obtain ⟨⟨j,a⟩,rfl⟩ := hx
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hnot : E (Fin.last n,a) ∉ Set.range e := by
        rintro ⟨⟨j,b⟩,hj⟩
        rw [← h] at hj
        exact Fin.castSucc_ne_last j (congrArg Prod.fst (E.injective hj))
      rw [chart_apply,chart_outside _ _ _ hnot]
      simp [stdIncl,permIncl,baseIncl,extendPerm]
    · rw [chart_apply,h k a,chart_apply]
      simp [stdIncl,permIncl,baseIncl,extendPerm,h]
  · have hh : x ∉ Set.range e := by rintro ⟨⟨j,a⟩,rfl⟩; exact hx ⟨(j.castSucc,a),h _ _⟩
    rw [chart_outside _ _ _ hx,chart_outside _ _ _ hh]

/-- An orbit of the required size forces the candidate subgroup to be all of K. -/
theorem fill_by_orbit {A K Y T : Type} [Group A] [Group K] [Fintype A] [Fintype K] [Fintype T]
    [MulAction K Y] (i : A →* K) (hi : Function.Injective i) (S : Subgroup K)
    (hsub : ∀ a, i a ∈ S) (y : Y) (hfix : ∀ a, i a • y = y)
    (label : T ↪ Y) (horb : ∀ t, ∃ s ∈ S, s • y = label t)
    (hc : Fintype.card K = Fintype.card T * Fintype.card A) : S = ⊤ := by
  classical
  choose s hs hsy using horb
  let F (z : T × A) : S := ⟨s z.1 * i z.2,S.mul_mem (hs _) (hsub _)⟩
  have hf : Function.Injective F := by
    rintro ⟨x,a⟩ ⟨z,b⟩ h
    have hh := congrArg (fun t : S => t.val • y) h
    have hx : x = z := label.injective (by simpa [F,mul_smul,hfix,hsy] using hh)
    subst z
    exact Prod.ext rfl (hi (by simpa [F] using congrArg Subtype.val h))
  apply Subgroup.eq_top_of_card_eq
  simp only [Nat.card_eq_fintype_card]
  exact le_antisymm (Fintype.card_subtype_le _)
    (by simpa only [hc,Fintype.card_prod] using Fintype.card_le_of_injective F hf)

theorem equal_ranges {K A B : Type} [Group K] [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* K) (g : B →* K) (hf : Function.Injective f) (hg : Function.Injective g)
    (hsub : f.range ≤ g.range) (hc : Nat.card A = Nat.card B) :
    ∃ e : A ≃* B, ∀ x, g (e x) = f x := by
  have hcard : Nat.card f.range = Nat.card g.range :=
    (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans
      (hc.trans (Nat.card_congr (MonoidHom.ofInjective hg).toEquiv))
  let _ : Finite g.range := Finite.of_equiv B (MonoidHom.ofInjective hg).toEquiv
  have hr : f.range = g.range := Subgroup.eq_of_le_of_card_ge hsub hcard.ge
  let e := (MonoidHom.ofInjective hf).trans ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hg).symm)
  exact ⟨e,fun x => MonoidHom.apply_ofInjective_symm hg _⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {A B : Type} [Group A] [Group B]

def suppGraph (i : A →* B) (r : ℕ) : SimpleGraph (Cosets i) where
  Adj q z := q ≠ z ∧ ∃ x : B, moved i x = r ∧ x • q ≠ q ∧ x • z ≠ z
  symm := by constructor; rintro q z ⟨hne, x, hx, hq, hz⟩; exact ⟨hne.symm, x, hx, hz, hq⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem smul_adj (i : A →* B) (r : ℕ) (g : B) {q z : Cosets i}
    (h : (suppGraph i r).Adj q z) : (suppGraph i r).Adj (g • q) (g • z) := by
  obtain ⟨hne, x, hx, hq, hz⟩ := h
  refine ⟨fun he => hne (MulAction.injective g he), g*x*g⁻¹, ?_, ?_, ?_⟩
  · simpa using (moved_conj i x g⁻¹).trans hx
  · simpa [mul_smul] using hq
  · simpa [mul_smul] using hz

def graphPerm (i : A →* B) (r : ℕ) (g : B) : suppGraph i r ≃g suppGraph i r where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro q z
    constructor
    · intro h
      simpa using smul_adj i r g⁻¹ h
    · exact smul_adj i r g

variable [Fintype B]

theorem card_support (i : A →* B) (x : B) : Nat.card {q : Cosets i // x • q ≠ q} = moved i x := by
  classical
  let _ := Fintype.ofFinite (Cosets i)
  simp only [moved, fixed, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem graph_degree (i : A →* B) (r m : ℕ) (q : Cosets i)
    (h : Nat.card {x : {x : B // moved i x = r} // x.val • q ≠ q} = m) :
    Nat.card ((suppGraph i r).neighborSet q) ≤ m*r := by
  classical
  let E := {x : {x : B // moved i x = r} // x.val • q ≠ q}
  let pairs := Σ x : E, {z : Cosets i // x.val.val • z ≠ z}
  have hw (z : (suppGraph i r).neighborSet q) : ∃ t : pairs, t.2.val = z.val := by
    obtain ⟨_, x, hx, hq, hz⟩ := z.property
    exact ⟨⟨⟨⟨x,hx⟩,hq⟩,⟨z,hz⟩⟩, rfl⟩
  have inj : Function.Injective (fun z => (hw z).choose) := by
    intro z w he
    exact Subtype.ext ((hw z).choose_spec.symm.trans ((congrArg (fun t : pairs => t.2.val) he).trans (hw w).choose_spec))
  apply (Nat.card_le_card_of_injective _ inj).trans_eq
  change Nat.card (Σ x : E, {z : Cosets i // x.val.val • z ≠ z}) = _
  rw [Nat.card_sigma]
  simpa only [card_support, fun x : E => x.val.property, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] using congrArg (· * r) h

theorem component_large (i : A →* B) (r : ℕ) (q : Cosets i)
    (x : B) (hx : moved i x = r) (hq : x • q ≠ q) :
    r ≤ Nat.card (((suppGraph i r).connectedComponentMk q).supp) := by
  apply ((card_support i x).trans hx).ge.trans
  let f (z : {z : Cosets i // x • z ≠ z}) :
      ((suppGraph i r).connectedComponentMk q).supp :=
    ⟨z.val, by
      by_cases he : z.val = q
      · simp [he]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (suppGraph i r).Adj z.val q from ⟨he, x, hx, z.property, hq⟩)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : ((suppGraph i r).connectedComponentMk q).supp => z.val) h))

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem movers_through (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 0 < r)
    (n : ℕ) (q : Cosets (i (n+1))) :
    Nat.card {x : {x : G (n+2) // moved (i (n+1)) x = r} // x.val • q ≠ q} = r-1 := by
  classical
  let p (x : G (n+2)) := moved (i (n+1)) x = r
  let e := stabilizer_fiber (i (n+1)) (hi _) p (fun g x => by simp [p, moved_conj]) q
  have hsub := Nat.card_congr (Equiv.subtypeEquivRight
    (show ∀ x : G (n+1), p (i (n+1) x) ↔ moved (i n) x = r by simp [p, moved_succ hi ht]))
  have hfix := (Nat.card_congr e).symm.trans (hsub.trans (count_minimal h0 hi ht hr n))
  change Nat.card {x : {x : G (n+2) // p x} // ¬ x.val • q = q} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hfix]
  change Nat.card {x : G (n+2) // moved (i (n+1)) x = r} - _ = _
  rw [count_minimal h0 hi ht hr, Nat.succ_mul, Nat.add_sub_cancel_left]

theorem high_components (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r) (L : ℕ) :
    ∃ n : ℕ, L ≤ n+2 ∧ ∀ c : (suppGraph (i (n+1)) r).ConnectedComponent,
      Nat.card c.supp = r := by
  classical
  let D := (r-1)*r
  let C := 2 * (D+1)^D
  obtain ⟨N, hN, hlarge⟩ := large_rank r C (L+2) (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  let S := suppGraph (i (n+1)) r
  let X := Cosets (i (n+1))
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype S.ConnectedComponent := Fintype.ofFinite _
  let q : X := QuotientGroup.mk 1
  let c₀ := S.connectedComponentMk q
  let b := Nat.card c₀.supp
  let t := Nat.card S.ConnectedComponent
  have hb (c : S.ConnectedComponent) : Nat.card c.supp = b := by
    obtain ⟨v,hv⟩ := c.nonempty_supp
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (G (n+2)) q v
    let f := graphPerm (i (n+1)) r g
    have hc : f.connectedComponentEquiv c₀ = c := by
      change S.connectedComponentMk (g • q) = c
      rwa [hg]
    rw [← hc]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp f c₀)).symm
  have hcard : Fintype.card X = r*(n+2) := by
    rw [← Nat.card_eq_fintype_card]
    exact index_eq hi ht _
  have hbt : b*t = r*(n+2) := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv S.connectedComponentMk)
    rw [Nat.card_sigma] at h
    change (∑ c : S.ConnectedComponent, Nat.card c.supp) = Nat.card X at h
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
    simpa [t, Nat.card_eq_fintype_card, hcard, mul_comm] using h
  have hl : r ≤ b := by
    have hm := movers_through h0 hi ht (by omega) n q
    have hpos : 0 < Nat.card {x : {x : G (n+2) // moved (i (n+1)) x = r} // x.val • q ≠ q} := by omega
    obtain ⟨⟨⟨x,hx⟩,hp⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact component_large _ r q x hx hp
  have hg := graph_bound S D (fun x => graph_degree _ r _ x (movers_through h0 hi ht (by omega) n x))
  have hi' : Function.Injective (graphPerm (i (n+1)) r) := by
    intro x y he
    exact coset_faithful h0 hi ht (n+1) (congrArg (fun f => f.toEquiv) he)
  let _ : Finite (S ≃g S) := Finite.of_injective (fun f : S ≃g S => (f : X → X)) DFunLike.coe_injective
  have hc := (Nat.card_le_card_of_injective _ hi').trans hg
  rw [Nat.card_eq_fintype_card (α := G (n+2)), tower_order h0 hi ht, hcard] at hc
  exact ⟨n, by omega, fun c => (hb c).trans (hlarge b t hl hbt hc)⟩

end Gaetz

namespace Gaetz

open Equiv

noncomputable def youngGenerators (n : ℕ) (Y : YoungDiagram) (j : ℕ) :
    Module.End ℂ (ShapeTableaux (n+1) Y → ℂ) :=
  if h : j < n then seminormalGenerator ⟨j,h⟩ else 1

theorem youngGeneratorLaws (n : ℕ) (Y : YoungDiagram) : AdjacentLaws (youngGenerators n Y) n := by
  constructor
  · intro j hj
    simpa [youngGenerators,hj] using seminormalGenerator_square (Y := Y) (⟨j,hj⟩ : Fin n)
  · intro i j hij hj
    have hi : i < n := by omega
    simpa [youngGenerators,hi,hj] using
      (seminormalGenerator_distant (Y := Y) (⟨i,hi⟩ : Fin n) ⟨j,hj⟩ hij).eq
  · intro i hi
    have hj : i < n := by omega
    simpa [youngGenerators,hj,hi] using
      seminormalGenerator_braid (Y := Y) (⟨i,hj⟩ : Fin n) ⟨i+1,hi⟩ rfl

/-- Young's seminormal action on functions on the finite set of standard tableaux. -/
noncomputable def youngRep (n : ℕ) (Y : YoungDiagram) :
    Representation ℂ (Perm (Fin n)) (ShapeTableaux n Y → ℂ) :=
  match n with
  | 0 => 1
  | r+1 => (symmetric_lift_exists (youngGenerators r Y) (youngGeneratorLaws r Y)).choose

theorem youngRep_swap {n : ℕ} (Y : YoungDiagram) (i : Fin n) :
    youngRep (n+1) Y (swap i.castSucc i.succ) = seminormalGenerator i := by
  simpa only [youngRep,youngGenerators,dif_pos i.isLt] using
    (symmetric_lift_exists (youngGenerators n Y) (youngGeneratorLaws n Y)).choose_spec i

end Gaetz

namespace Gaetz

variable {n : ℕ} {Y : YoungDiagram}

noncomputable def tableauPositions (T : ShapeTableaux n Y) : Fin n ≃ Y.cells := by
  let f (i : Fin n) : Y.cells := ⟨T.val.box i,by
    obtain ⟨T,rfl⟩ := T
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    exact T.val.inj (congrArg Subtype.val h)
  · rintro ⟨b,hb⟩
    rw [← T.property] at hb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    exact ⟨j,Subtype.ext hj⟩

theorem swap_raises_score (p : Fin (n+1) → Fin (n+1)) (i : Fin n) (h : p i.succ < p i.castSucc) :
    (∑ j, (j.val : ℤ) * (p j).val) <
      ∑ j, (j.val : ℤ) * (p (Equiv.swap i.castSucc i.succ j)).val := by
  classical
  let D (j : Fin (n+1)) : ℤ := j.val * (p (Equiv.swap i.castSucc i.succ j)).val - j.val * (p j).val
  have he : (∑ j, D j) = D i.castSucc + D i.succ := by
    rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc,i.succ}) (f := D)]
    · simp [(show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne]
    · intro a _ ha
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
      simp [D,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  change 0 < ∑ j, D j
  rw [he]
  simp [D]
  change (p i.succ).val < (p i.castSucc).val at h
  nlinarith

theorem tableau_switch_connected {A : Type} (f : ShapeTableaux (n+1) Y → A)
    (hs : ∀ i T h, f (switchedTableau i T h) = f T) (T U : ShapeTableaux (n+1) Y) :
    f T = f U := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  let p (S : ShapeTableaux (n+1) Y) := (tableauPositions S).trans (tableauPositions U).symm
  let score (S : ShapeTableaux (n+1) Y) := ∑ j, (j.val : ℤ) * ((p S j).val : ℤ)
  let Q := Finset.univ.filter (fun S => f S = f T)
  obtain ⟨S,hS,hmax⟩ := Q.exists_max_image score ⟨T,by simp [Q]⟩
  have hST := (Finset.mem_filter.mp hS).2
  have hb (j : Fin (n+1)) : U.val.box (p S j) = S.val.box j :=
    congrArg Subtype.val ((tableauPositions U).apply_symm_apply ((tableauPositions S) j))
  have hm : StrictMono (p S) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_contra! h
    have hne := (p S).injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
    have hl := lt_of_le_of_ne h hne.symm
    have hn : ¬ S.val.box i.castSucc < S.val.box i.succ := by
      rw [← hb,← hb]
      exact fun he => hl.not_gt (growth_order U.val he)
    let W := switchedTableau i S hn
    have hw : W ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hs i S hn).trans hST⟩
    have hp (j : Fin (n+1)) : p W j = p S (Equiv.swap i.castSucc i.succ j) := by
      exact congrArg (tableauPositions U).symm (show tableauPositions W j = tableauPositions S (Equiv.swap i.castSucc i.succ j) from Subtype.ext rfl)
    have hlt : score S < score W := by
      simpa only [score,hp] using swap_raises_score (p S) i hl
    exact hlt.not_ge (hmax _ hw)
  have he : S = U := by
    apply Subtype.ext
    apply growth_ext
    intro j
    simpa only [hm.eq_id, id_eq] using (hb j).symm
  exact hST.symm.trans (congrArg f he)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem irrep_chars_iff {K V W : Type} [Group K] [Fintype K]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    ρ.character = σ.character ↔ Nonempty (ρ.Equiv σ) := by
  classical
  let _ : Invertible (Nat.card K : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  constructor
  · intro hh
    by_contra hn
    have orth := Representation.char_orthonormal σ ρ
    rw [if_neg hn,← hh] at orth
    have self := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at self
    exact one_ne_zero (self.symm.trans orth)
  · rintro ⟨e⟩
    exact Representation.char_iso e

section
variable (H : Type) [Group H] [Fintype H] {k : ℕ} (d : Fin k → ℕ)
    (b : (n : ℕ) → DiagramsAt k n → ℕ)
    (R : ∀ n Y, Wreath H n →* Matrix.GeneralLinearGroup (Fin (b n Y)) ℂ)

/-- Four concrete representation-theoretic inputs suffice for the standard tower. -/
theorem wreath_branching_of_models (hd : ∀ j, 0 < d j)
    (irr : ∀ n Y, (matrixRep (R n Y)).IsIrreducible)
    (sep : ∀ n Y Z, Nonempty ((matrixRep (R n Y)).Equiv (matrixRep (R n Z))) → Y = Z)
    (all : ∀ n (a : ℕ) (σ : Wreath H n →* Matrix.GeneralLinearGroup (Fin a) ℂ),
      (matrixRep σ).IsIrreducible → ∃ Y, Nonempty ((matrixRep (R n Y)).Equiv (matrixRep σ)))
    (edges : ∀ n Y Z,
      (Module.finrank ℂ ((matrixRep (R n Y)).IntertwiningMap
        ((matrixRep (R (n+1) Z)).comp (stdIncl H n))) : ℂ) = diagramEdges d Y Z) :
    WreathBranching H := by
  classical
  let _ := wreathFintype H
  let F (n : ℕ) (Y : DiagramsAt k n) : IrreducibleCharacter (Wreath H n) :=
    @packIrrep _ _ _ _ _ _ _ (matrixRep (R n Y)) (irr n Y)
  have bij (n : ℕ) : Function.Bijective (F n) := by
    constructor
    · intro Y Z he
      let _ := irr n Y
      let _ := irr n Z
      exact sep n Y Z ((irrep_chars_iff _ _).mp (congrArg Subtype.val he))
    · intro χ
      obtain ⟨a,σ,hσ,hχ⟩ := unpackIrrep χ
      obtain ⟨Y,⟨e⟩⟩ := all _ _ σ hσ
      exact ⟨Y,Subtype.ext ((Representation.char_iso e).trans hχ.symm)⟩
  let labels (n : ℕ) := (Equiv.ofBijective (F n) (bij n)).symm
  refine ⟨k,d,labels,hd,fun n χ ψ => ?_⟩
  obtain ⟨Y,rfl⟩ := (bij n).surjective χ
  obtain ⟨Z,rfl⟩ := (bij (n+1)).surjective ψ
  change branching _ _ _ = diagramEdges d ((Equiv.ofBijective (F n) (bij n)).symm (F n Y))
    ((Equiv.ofBijective (F (n+1)) (bij (n+1))).symm (F (n+1) Z))
  rw [Equiv.ofBijective_symm_apply_apply,Equiv.ofBijective_symm_apply_apply]
  exact (branching_finrank (stdIncl H n) (F n Y) (F (n+1) Z) _ _ (fun _ => rfl) (fun _ => rfl)).trans
    (edges n Y Z)

end

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {n : ℕ}

def lastSwap (H : Type) [Group H] {n : ℕ} (b : Fin n) : Wreath H (n+1) :=
  ⟨1,Equiv.swap b.castSucc (Fin.last n)⟩

/-- Adjoining the swap of a new block with an old one generates the next wreath group. -/
theorem generate_next [Fintype H] (b : Fin n) (S : Subgroup (Wreath H (n+1)))
    (hi : ∀ w, stdIncl H n w ∈ S) (hs : lastSwap H b ∈ S) : S = ⊤ := by
  classical
  let _ := Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := wreathAction H n)).symm
  let _ := Fintype.ofEquiv _ (SemidirectProduct.equivProd (φ := wreathAction H (n+1))).symm
  let _ : MulAction (Wreath H (n+1)) (Fin (n+1) × H) := MulAction.compHom _ (coordinateHom H (n+1))
  let y : Fin (n+1) × H := (Fin.last n,1)
  have old (j : Fin n) (a : H) : ∃ w ∈ S, w • y = (j.castSucc,a) := by
    let l : Wreath H n := ⟨fun _ => a, Equiv.swap b j⟩
    refine ⟨stdIncl H n l * lastSwap H b, S.mul_mem (hi _) hs, ?_⟩
    rw [mul_smul]
    change coordinatePerm (stdIncl H n l) (coordinatePerm (lastSwap H b) y) = _
    simp [coordinatePerm,y,stdIncl,permIncl,baseIncl,extendPerm,l,lastSwap]
  refine fill_by_orbit (stdIncl H n) (stdIncl_injective H n) S hi y
    (fun w => ?_) (Function.Embedding.refl _) ?_ ?_
  · change coordinatePerm (stdIncl H n w) y = y
    simp [coordinatePerm,y,stdIncl,permIncl,baseIncl,extendPerm]
  · rintro ⟨j,a⟩
    change ∃ w ∈ S, w • y = (j,a)
    refine Fin.lastCases ?_ (fun k => old k a) j
    obtain ⟨w,hw,hy⟩ := old b a
    refine ⟨lastSwap H b * w,S.mul_mem hs hw,?_⟩
    rw [mul_smul,hy]
    change coordinatePerm (lastSwap H b) (b.castSucc,a) = _
    simp [coordinatePerm,lastSwap]
  · rw [← Nat.card_eq_fintype_card (α := Wreath H (n+1)),← Nat.card_eq_fintype_card (α := Wreath H n),
      wreath_card,wreath_card]
    simp [Fintype.card_prod,Nat.factorial_succ,pow_succ]
    ring

theorem chart_step {X K : Type} [Group K] [Fintype H] (ρ : K →* Equiv.Perm X)
    (e : Fin n × H ↪ X) (E : Fin (n+1) × H ↪ X) (b : Fin n)
    (h : ∀ j a, E (j.castSucc,a) = e (j,a))
    (hold : (chartHom e).range ≤ ρ.range) (hs : chartHom E (lastSwap H b) ∈ ρ.range) :
    (chartHom E).range ≤ ρ.range := by
  let S := ρ.range.comap (chartHom E)
  have ht : S = ⊤ := generate_next b S (fun w => by
    change chartHom E (stdIncl H n w) ∈ ρ.range
    rw [chart_extends e E h]
    exact hold ⟨w,rfl⟩) hs
  rintro _ ⟨w,rfl⟩
  change w ∈ S
  rw [ht]
  trivial

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def embed (i : ∀ n, G n →* G (n+1)) {m n : ℕ} (h : m ≤ n) : G m →* G n :=
  Nat.leRecOn h (@fun k f => (i k).comp f) (MonoidHom.id _)

omit [∀ n, Fintype (G n)] in
theorem embed_injective (hi : ∀ n, Function.Injective (i n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embed i h) := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self, Function.Injective]
  | step h ih => simpa [embed, Nat.leRecOn_succ h] using (hi _).comp ih

theorem embed_moved (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {m n : ℕ} (h : m ≤ n) (x : G (m+1)) :
    moved (i n) (embed i (Nat.succ_le_succ h) x) = moved (i m) x := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self]
  | step h ih =>
    rw [embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply, moved_succ hi ht]
    exact ih

variable {A B : Type} [Group A] [Group B] [Fintype B]

theorem support_is_component (j : A →* B) (r : ℕ) (hr : 0 < r)
    (hb : ∀ c : (suppGraph j r).ConnectedComponent, Nat.card c.supp = r)
    (x : B) (hx : moved j x = r) :
    ∃ c : (suppGraph j r).ConnectedComponent, ∀ q : Cosets j, x • q ≠ q ↔ q ∈ c.supp := by
  let U := {q : Cosets j | x • q ≠ q}
  have hu : Nat.card U = r := (card_support j x).trans hx
  obtain ⟨⟨q,hq⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card U by omega)).1
  let c := (suppGraph j r).connectedComponentMk q
  have hsub : U ⊆ c.supp := by
    intro z hz
    by_cases h : z = q
    · subst z; exact rfl
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (suppGraph j r).Adj z q from ⟨h, x, hx, hz, hq⟩)
  have he : U = c.supp := Set.eq_of_subset_of_ncard_le hsub (by
    change Nat.card c.supp ≤ Nat.card U
    rw [hb, hu])
  exact ⟨c, fun z => Set.ext_iff.mp he z⟩

/-- All movers in a subgroup with single-component supports must share a component. -/
theorem common_component {K X : Type} [Group K] [MulAction K X] (S : SimpleGraph X)
    (k₀ : K) (hk₀ : k₀ ≠ 1)
    (h : ∀ k : K, k ≠ 1 → ∃ c : S.ConnectedComponent, ∀ x : X, k • x ≠ x ↔ x ∈ c.supp) :
    ∃ c : S.ConnectedComponent, ∀ k : K, k ≠ 1 → ∀ x : X, k • x ≠ x ↔ x ∈ c.supp := by
  obtain ⟨c,hc⟩ := h k₀ hk₀
  refine ⟨c, fun k hk => ?_⟩
  obtain ⟨d,hd⟩ := h k hk
  by_cases he : c = d
  · exact he ▸ hd
  obtain ⟨x,hx⟩ := c.nonempty_supp
  obtain ⟨y,hy⟩ := d.nonempty_supp
  have hxd : x ∉ d.supp := fun hh => he (SimpleGraph.ConnectedComponent.eq_of_common_vertex hx hh)
  have hyc : y ∉ c.supp := fun hh => he (SimpleGraph.ConnectedComponent.eq_of_common_vertex hh hy)
  have hfix : k • x = x := not_not.mp (fun hh => hxd ((hd x).mp hh))
  have hfix' : k₀ • y = y := not_not.mp (fun hh => hyc ((hc y).mp hh))
  have hm : (k₀*k) • x ≠ x := by simpa [mul_smul, hfix] using (hc x).mpr hx
  have hm' : (k₀*k) • y ≠ y := by
    intro hh
    exact (hd y).mpr hy (MulAction.injective k₀ ((mul_smul k₀ k y).symm.trans (hh.trans hfix'.symm)))
  have hne : k₀*k ≠ 1 := fun hh => hm (by rw [hh, one_smul])
  obtain ⟨e,he'⟩ := h _ hne
  exact False.elim (he ((SimpleGraph.ConnectedComponent.eq_of_common_vertex hx ((he' x).mp hm)).trans
    (SimpleGraph.ConnectedComponent.eq_of_common_vertex ((he' y).mp hm') hy)))

theorem first_block {n : ℕ} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r) (hr : 2 ≤ r)
    (hb : ∀ c : (suppGraph (i n) r).ConnectedComponent, Nat.card c.supp = r) :
    ∃ c : (suppGraph (i n) r).ConnectedComponent,
      ∀ a : G 1, a ≠ 1 → ∀ q : Cosets (i n),
        (embed i (Nat.succ_le_succ (Nat.zero_le n)) a) • q ≠ q ↔ q ∈ c.supp := by
  let f := embed i (Nat.succ_le_succ (Nat.zero_le n))
  let _ : MulAction (G 1) (Cosets (i n)) := MulAction.compHom _ f
  have hcard : 1 < Fintype.card (G 1) := by simpa [tower_order h0 hi ht] using (show 1 < r by omega)
  have hn := Fintype.exists_ne_of_one_lt_card hcard (1 : G 1)
  obtain ⟨a,ha⟩ := hn
  apply common_component (K := G 1) _ a ha
  intro k hk
  apply support_is_component _ _ (by omega) hb (f k)
  exact (embed_moved hi ht (Nat.zero_le n) k).trans ((first_moved_iff h0 hi ht (by omega) k).mpr hk)

end Gaetz

namespace Gaetz

open Equiv

abbrev PreviousShape (n : ℕ) (Z : YoungDiagram) := {Y : YoungDiagram // Y ≤ Z ∧ Y.cells.card = n}

noncomputable def addLastCorner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) : ShapeTableaux (n+1) Z :=
  (cornerBranchEquiv Z hz).symm ⟨Y,T⟩

theorem addLastCorner_prefix {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) :
    growthPrefix (addLastCorner Z hz Y T).val = T.val :=
  congrArg (fun p => p.2.val) ((cornerBranchEquiv Z hz).apply_symm_apply ⟨Y,T⟩)

theorem corner_last_unique {n : ℕ} {Z : YoungDiagram} (T U : ShapeTableaux (n+1) Z)
    (hp : growthShape (growthPrefix T.val) = growthShape (growthPrefix U.val)) :
    T.val.box (Fin.last n) = U.val.box (Fin.last n) := by
  have he := (growthShape_prefix T.val).symm.trans
    ((congrArg YoungDiagram.cells (T.property.trans U.property.symm)).trans (growthShape_prefix U.val))
  rw [← hp] at he
  have hin := Finset.mem_insert_self (T.val.box (Fin.last n)) (growthShape (growthPrefix T.val)).cells
  rw [he,Finset.mem_insert] at hin
  exact hin.resolve_right (growth_last_fresh T.val)

theorem addLastCorner_box {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (T : ShapeTableaux n Y.val) (j : Fin n) :
    (addLastCorner Z hz Y T).val.box j.castSucc = T.val.box j :=
  congrArg (fun t : GrowthTableau n => t.box j) (addLastCorner_prefix Z hz Y T)

theorem addLastCorner_switch {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1+1)
    (Y : PreviousShape (n+1) Z) (T : ShapeTableaux (n+1) Y.val) (i : Fin n) (h) :
    ∃ h', switchedTableau i.castSucc (addLastCorner Z hz Y T) h' =
      addLastCorner Z hz Y (switchedTableau i T h) := by
  let U := addLastCorner Z hz Y T
  have key (j : Fin (n+1)) :
      swap i.castSucc.castSucc i.castSucc.succ j.castSucc = (swap i.castSucc i.succ j).castSucc := by
    by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;> simp_all [swap_apply_def,Fin.ext_iff]
  have h' : ¬ U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ := by
    change ¬ (addLastCorner Z hz Y T).val.box i.castSucc.castSucc < (addLastCorner Z hz Y T).val.box i.succ.castSucc
    simpa only [addLastCorner_box] using h
  refine ⟨h',Subtype.ext (growth_ext (Fin.lastCases ?_ (fun j => ?_)))⟩
  · have hb := corner_last_unique U (addLastCorner Z hz Y (switchedTableau i T h)) (by
      simp only [U,addLastCorner_prefix,T.property,(switchedTableau i T h).property])
    change U.val.box (swap _ _ (Fin.last (n+1))) = _
    rw [swap_apply_of_ne_of_ne (show Fin.last (n+1) ≠ i.castSucc.castSucc from (Fin.castSucc_ne_last _).symm)
      (show Fin.last (n+1) ≠ i.castSucc.succ from (Fin.castSucc_ne_last i.succ).symm)]
    exact hb
  · change U.val.box (swap _ _ j.castSucc) = _
    rw [key,addLastCorner_box]
    exact (addLastCorner_box Z hz Y (switchedTableau i T h) j).symm

theorem generator_corner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1+1)
    (Y : PreviousShape (n+1) Z) (i : Fin n) (f : ShapeTableaux (n+1+1) Z → ℂ) :
    (seminormalGenerator i.castSucc f) ∘ addLastCorner Z hz Y =
      seminormalGenerator i (f ∘ addLastCorner Z hz Y) := by
  classical
  funext T
  let U := addLastCorner Z hz Y T
  have hw (j : Fin (n+1)) : contentWord U j.castSucc = contentWord T j :=
    congrArg cellContent (addLastCorner_box Z hz Y T j)
  have he : U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ ↔ T.val.box i.castSucc < T.val.box i.succ := by
    change (addLastCorner Z hz Y T).val.box i.castSucc.castSucc < (addLastCorner Z hz Y T).val.box i.succ.castSucc ↔ _
    rw [addLastCorner_box,addLastCorner_box]
  by_cases h : T.val.box i.castSucc < T.val.box i.succ
  · change seminormalGenerator i.castSucc f U = _
    simp only [seminormalGenerator,LinearMap.coe_mk,AddHom.coe_mk,dif_pos (he.mpr h),dif_pos h,Function.comp_apply]
    rw [hw,show i.castSucc.succ = i.succ.castSucc from rfl,hw]
  · obtain ⟨hu,hs⟩ := addLastCorner_switch Z hz Y T i h
    change seminormalGenerator i.castSucc f U = _
    change ¬ U.val.box i.castSucc.castSucc < U.val.box i.castSucc.succ at hu
    change switchedTableau i.castSucc U hu = _ at hs
    simp only [seminormalGenerator,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hu,dif_neg h,Function.comp_apply]
    rw [hw,show i.castSucc.succ = i.succ.castSucc from rfl,hw,hs]

theorem permIncl_swap {n : ℕ} (i : Fin n) :
    permIncl (n+1) (swap i.castSucc i.succ) = swap i.castSucc.castSucc i.castSucc.succ := by
  apply Equiv.ext
  intro j
  induction j using Fin.lastCases with
  | last => simp [permIncl,extendPerm,swap_apply_def,Fin.ext_iff,show n+1 ≠ i.val by omega,show n ≠ i.val by omega]
  | cast j =>
    by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;>
      simp_all [permIncl,extendPerm,swap_apply_def,Fin.ext_iff]

theorem youngRep_corner {n : ℕ} (Z : YoungDiagram) (hz : Z.cells.card = n+1)
    (Y : PreviousShape n Z) (g : Perm (Fin n)) (f : ShapeTableaux (n+1) Z → ℂ) :
    (youngRep (n+1) Z (permIncl n g) f) ∘ addLastCorner Z hz Y =
      youngRep n Y.val g (f ∘ addLastCorner Z hz Y) := by
  cases n with
  | zero =>
    rw [Subsingleton.elim g 1]
    simp
  | succ n =>
    revert f
    apply Submonoid.induction_of_closure_eq_top_left (motive := fun g => ∀ f,
      (youngRep _ Z (permIncl _ g) f) ∘ addLastCorner Z hz Y =
      youngRep _ Y.val g (f ∘ addLastCorner Z hz Y)) (Perm.mclosure_swap_castSucc_succ n) g
    · simp
    · rintro _ ⟨i,rfl⟩ p ih f
      simp only [map_mul,Module.End.mul_apply,permIncl_swap,youngRep_swap,generator_corner,ih]

end Gaetz

namespace Gaetz

open Equiv

def youngMurphy {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Perm (Fin (n+1))) V) : ℕ → Module.End ℂ V
  | 0 => 0
  | j+1 => ρ (adjacentPerm n j) * youngMurphy ρ j * ρ (adjacentPerm n j) + ρ (adjacentPerm n j)

theorem seminormal_murphy_step (x y : ℤ) (h : x ≠ y) (u v : ℂ) :
    seminormalPair x y (x * seminormalPair x y u v) (y * seminormalPair y x v u) +
      seminormalPair x y u v = y*u := by
  have he : ((y : ℂ)-x) * seminormalDiag x y = 1 :=
    mul_inv_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast h.symm))
  unfold seminormalPair
  rw [seminormalDiag_flip x y]
  linear_combination (y : ℂ) * u * seminormalOff_flip x y -
    (u * seminormalDiag x y + v * seminormalOff x y) * he

theorem contentWord_first {n : ℕ} {Y : YoungDiagram} (T : ShapeTableaux (n+1) Y) :
    contentWord T 0 = 0 := by
  have hb : T.val.box 0 = (0,0) := by
    by_contra he
    have hl : (0,0) < T.val.box 0 := lt_of_le_of_ne (by exact ⟨Nat.zero_le _,Nat.zero_le _⟩) (Ne.symm he)
    obtain ⟨j,hj,_⟩ := T.val.prior 0 _ hl
    exact (Fin.not_lt_zero j) hj
  simp [contentWord,hb,cellContent]

theorem youngMurphy_diagonal {n : ℕ} (Y : YoungDiagram) (k : Fin (n+1))
    (f : ShapeTableaux (n+1) Y → ℂ) (T : ShapeTableaux (n+1) Y) :
    youngMurphy (youngRep (n+1) Y) k.val f T = contentWord T k * f T := by
  induction k using Fin.induction generalizing f T with
  | zero => simp [youngMurphy,contentWord_first]
  | succ i ih =>
    classical
    let s := seminormalGenerator (Y := Y) i
    have hs : youngRep (n+1) Y (adjacentPerm n i) = s := by
      simp [s,adjacentPerm,i.isLt,youngRep_swap]
    change (youngRep (n+1) Y (adjacentPerm n i)
      (youngMurphy (youngRep (n+1) Y) i.val (youngRep (n+1) Y (adjacentPerm n i) f))) T +
      youngRep (n+1) Y (adjacentPerm n i) f T = _
    rw [hs]
    have hi : youngMurphy (youngRep (n+1) Y) i.val (s f) =
        fun U => (contentWord U i.castSucc : ℂ) * (s f) U := funext (fun U => ih (s f) U)
    rw [hi]
    obtain ⟨F,rfl⟩ := (contentWord_injective (n := n+1) (Y := Y)).surjective_comp_right (γ := ℂ) f
    dsimp only [s]
    rw [generator_content]
    let A (w : Fin (n+1) → ℤ) : ℂ := w i.castSucc * wordStep i.castSucc i.succ F w
    change seminormalGenerator i (A ∘ contentWord) T + _ = _
    rw [generator_content]
    let w := contentWord T
    have hsw : (w ∘ swap i.castSucc i.succ) ∘ swap i.castSucc i.succ = w := by funext a; simp
    have hn : w i.castSucc ≠ w i.succ := growth_nearby_content T.val Fin.castSucc_lt_succ (by simp)
    change wordStep i.castSucc i.succ A w + wordStep i.castSucc i.succ F w = _
    simp only [wordStep,A,Function.comp_apply,swap_apply_left,swap_apply_right,hsw]
    exact seminormal_murphy_step _ _ hn _ _

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : Type} [Group G] [Fintype G]

open scoped Classical in
theorem character_orthogonal_sum (χ ψ : IrreducibleCharacter G) :
    ∑ g, χ.val g * ψ.val g⁻¹ = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  obtain ⟨_,ρ,hρ,eρ⟩ := unpackIrrep χ
  obtain ⟨_,σ,hσ,eσ⟩ := unpackIrrep ψ
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have h := Representation.char_orthonormal (matrixRep ρ) (matrixRep σ)
  have he : Nonempty ((matrixRep σ).Equiv (matrixRep ρ)) ↔ χ = ψ := by
    rw [← irrep_chars_iff,← eρ,← eσ,eq_comm]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  rw [← eρ,← eσ,if_congr he rfl rfl,Nat.card_eq_fintype_card] at h
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := (inv_mul_eq_iff_eq_mul₀ hc).mp h
  split_ifs at hh ⊢ <;> simpa using hh

omit [Fintype G] in
theorem character_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (P Q : Subrepresentation ρ)
    (h : IsCompl P.toSubmodule Q.toSubmodule) (g : G) :
    ρ.character g = P.toRepresentation.character g + Q.toRepresentation.character g := by
  let e := Submodule.prodEquivOfIsCompl P.toSubmodule Q.toSubmodule h
  let f := (P.toRepresentation g).prodMap (Q.toRepresentation g)
  have he : e.conj f = ρ g := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    change e (f (e.symm (e (u,v)))) = _
    rw [e.symm_apply_apply]
    exact ((ρ g).map_add (u : V) (v : V)).symm
  unfold Representation.character
  rw [← he,LinearMap.trace_conj',LinearMap.trace_prodMap']

/-- Maschke decomposition at the level of characters, with repeated constituents. -/
theorem character_decomposition {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ (m : ℕ) (χ : Fin m → IrreducibleCharacter G), ∀ g, ρ.character g = ∑ i, (χ i).val g := by
  classical
  generalize he : Module.finrank ℂ V = a
  induction a using Nat.strong_induction_on generalizing V with
  | h a ih =>
    cases subsingleton_or_nontrivial V with
    | inl hs =>
      refine ⟨0,Fin.elim0,fun g => ?_⟩
      simp [Representation.character,Subsingleton.elim (ρ g) 0]
    | inr hn =>
      by_cases hir : ρ.IsIrreducible
      · exact ⟨1,fun _ => packIrrep ρ,fun _ => by simp [packIrrep]⟩
      let _ : Nontrivial (Subrepresentation ρ) := ⟨⊥,⊤,fun hh =>
        bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule hh)⟩
      obtain ⟨P,hP,hT⟩ : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
        by_contra! hh
        exact hir ⟨fun P => or_iff_not_imp_left.mpr (hh P)⟩
      let _ : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
      let _ := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
        (inferInstance : IsSemisimpleModule _ _)
      obtain ⟨Q,hQ⟩ := exists_isCompl P
      have hc : IsCompl P.toSubmodule Q.toSubmodule := ⟨disjoint_iff.mpr
        (congrArg Subrepresentation.toSubmodule hQ.inf_eq_bot),codisjoint_iff.mpr
        (congrArg Subrepresentation.toSubmodule hQ.sup_eq_top)⟩
      have hp := Submodule.finrank_lt (fun hh => hT (Subrepresentation.toSubmodule_injective hh))
      have hq := Submodule.finrank_lt (s := Q.toSubmodule) (fun hh =>
        hP (Subrepresentation.toSubmodule_injective (by change P.toSubmodule = ⊥; simpa [hh] using hc.inf_eq_bot)))
      obtain ⟨m,χ,hm⟩ := ih _ (hp.trans_eq he) P.toRepresentation rfl
      obtain ⟨l,ψ,hl⟩ := ih _ (hq.trans_eq he) Q.toRepresentation rfl
      refine ⟨m+l,Fin.addCases χ ψ,fun g => ?_⟩
      rw [character_split P Q hc,hm,hl,Fin.sum_univ_add]
      simp

open scoped Classical in
theorem regular_character_decomposition (G : Type) [Group G] [Fintype G] :
    ∃ (m : ℕ) (χ : Fin m → IrreducibleCharacter G), ∀ g : G,
      (if g = 1 then (Fintype.card G : ℂ) else 0) = ∑ i, (χ i).val g := by
  classical
  let π := MulAction.toPermHom G G
  let ρ : Representation ℂ G (G → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    ((Matrix.permMatrixHom (R := ℂ)).comp π)
  obtain ⟨m,χ,hχ⟩ := character_decomposition ρ
  refine ⟨m,χ,fun g => ?_⟩
  rw [← hχ]
  by_cases hg : g = 1
  · subst g
    simp
  rw [if_neg hg]
  change 0 = LinearMap.trace ℂ _ (Matrix.toLin' (((π g)⁻¹).permMatrix ℂ))
  rw [Matrix.trace_toLin'_eq,Matrix.trace_permutation]
  have hf : Function.fixedPoints (⇑(π g)⁻¹) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    change g⁻¹ * x = x at h
    exact hg (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul x).symm)))
  rw [hf,Set.ncard_empty,Nat.cast_zero]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

section
variable {H : Type} [Group H] {C : Type} {n : ℕ}
    (d : C → ℕ) (R : ∀ c, H →* Matrix.GeneralLinearGroup (Fin (d c)) ℂ)
    (col : Fin n → C)

abbrev ColorBasis := (j : Fin n) → Fin (d (col j))

/-- The basis permutation induced by a color-preserving permutation of positions. -/
def colorBasisPerm (g : colorStabilizer H col) : Equiv.Perm (ColorBasis d col) where
  toFun x j := Fin.cast (congrArg d ((g.property (g.val.right.symm j)).symm.trans
    (congrArg col (g.val.right.apply_symm_apply j))) ) (x (g.val.right.symm j))
  invFun x j := Fin.cast (congrArg d (g.property j)) (x (g.val.right j))
  left_inv x := by
    funext j
    exact Fin.ext (congrArg (fun k => (x k).val) (g.val.right.symm_apply_apply j))
  right_inv x := by
    funext j
    exact Fin.ext (congrArg (fun k => (x k).val) (g.val.right.apply_symm_apply j))

theorem colorBasisPerm_mul (a b : colorStabilizer H col) (x : ColorBasis d col) :
    colorBasisPerm d col (a*b) x = colorBasisPerm d col a (colorBasisPerm d col b x) := by
  funext j
  apply Fin.ext
  rfl

noncomputable def tensorEntry (h : Fin n → H) (x y : ColorBasis d col) : ℂ :=
  ∏ j, (↑(R (col j) (h j)) : Matrix _ _ ℂ) (x j) (y j)

theorem tensorEntry_one (x y : ColorBasis d col) :
    tensorEntry d R col 1 x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [tensorEntry]
  · have hn : ∃ j, x j ≠ y j := by simpa only [funext_iff,not_forall] using h
    obtain ⟨j,hj⟩ := hn
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem tensorEntry_mul (a b : Fin n → H) (x y : ColorBasis d col) :
    tensorEntry d R col (a*b) x y =
      ∑ z : ColorBasis d col, tensorEntry d R col a x z * tensorEntry d R col b z y := by
  classical
  simp only [tensorEntry,Pi.mul_apply,map_mul,Units.val_mul,Matrix.mul_apply,
    Fintype.prod_sum,Finset.prod_mul_distrib]

theorem tensorEntry_perm (g : colorStabilizer H col) (a : Fin n → H) (x y : ColorBasis d col) :
    tensorEntry d R col (wreathAction H n g.val.right a)
      (colorBasisPerm d col g x) (colorBasisPerm d col g y) = tensorEntry d R col a x y := by
  classical
  unfold tensorEntry
  rw [← Equiv.prod_comp g.val.right (fun j => (↑(R (col j) ((wreathAction H n g.val.right a) j)) :
    Matrix _ _ ℂ) (colorBasisPerm d col g x j) (colorBasisPerm d col g y j))]
  apply Finset.prod_congr rfl
  intro j _
  have aux {c e : C} (he : c = e) (h : H) (u v : Fin (d c)) :
      (↑(R e h) : Matrix _ _ ℂ) (Fin.cast (congrArg d he) u) (Fin.cast (congrArg d he) v) =
        (↑(R c h) : Matrix _ _ ℂ) u v := by subst e; rfl
  have hb (u : ColorBasis d col) : colorBasisPerm d col g u (g.val.right j) =
      Fin.cast (congrArg d (g.property j).symm) (u j) :=
    Fin.ext (congrArg (fun k => (u k).val) (g.val.right.symm_apply_apply j))
  change (↑(R (col (g.val.right j)) (a (g.val.right.symm (g.val.right j)))) :
    Matrix (Fin (d (col (g.val.right j)))) (Fin (d (col (g.val.right j)))) ℂ)
      (colorBasisPerm d col g x (g.val.right j)) (colorBasisPerm d col g y (g.val.right j)) = _
  rw [g.val.right.symm_apply_apply,hb,hb]
  exact aux (g.property j).symm (a j) (x j) (y j)

/-- Tensor-coordinate action extended to the full color stabilizer. -/
noncomputable def colorExtension : colorStabilizer H col →* Matrix (ColorBasis d col) (ColorBasis d col) ℂ where
  toFun g x y := tensorEntry d R col g.val.left x (colorBasisPerm d col g y)
  map_one' := by
    ext x y
    change tensorEntry d R col 1 x y = _
    rw [tensorEntry_one,Matrix.one_apply]
  map_mul' a b := by
    ext x y
    change tensorEntry d R col (a.val.left * wreathAction H n a.val.right b.val.left)
      x (colorBasisPerm d col (a*b) y) =
        ∑ z : ColorBasis d col, tensorEntry d R col a.val.left x (colorBasisPerm d col a z) *
          tensorEntry d R col b.val.left z (colorBasisPerm d col b y)
    rw [tensorEntry_mul,colorBasisPerm_mul]
    rw [← Equiv.sum_comp (colorBasisPerm d col a) (fun z => tensorEntry d R col a.val.left x z *
      tensorEntry d R col (wreathAction H n a.val.right b.val.left) z
        (colorBasisPerm d col a (colorBasisPerm d col b y)))]
    simp only [tensorEntry_perm]

def baseToColor : (Fin n → H) →* colorStabilizer H col :=
  SemidirectProduct.inl.codRestrict _ (fun _ _ => rfl)

noncomputable def tensorColorRep : Representation ℂ (Fin n → H) (ColorBasis d col → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    ((colorExtension d R col).comp (baseToColor col))

theorem tensorColor_character (h : Fin n → H) : (tensorColorRep d R col).character h =
    ∏ j, Matrix.trace (↑(R (col j) (h j)) : Matrix (Fin (d (col j))) (Fin (d (col j))) ℂ) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  change (∑ x : ColorBasis d col, ∏ j, (↑(R (col j) (h j)) : Matrix _ _ ℂ) (x j) (x j)) = _
  exact (Fintype.prod_sum (fun j (i : Fin (d (col j))) =>
    (↑(R (col j) (h j)) : Matrix _ _ ℂ) i i)).symm

end
end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

structure BlockChart (H X C : Type) (pr : X → C) (n : ℕ) (I : Set C) where
  names : Fin n ≃ I
  coords : Fin n × H ↪ X
  block : ∀ j a, pr (coords (j,a)) = (names j).val
  covers : ∀ x, pr x ∈ I → x ∈ Set.range coords

variable {H X C : Type} [Group H] {n : ℕ} {pr : X → C} {I J : Set C}

theorem extend_chart [DecidableEq C] (old : BlockChart H X C pr n I) (b : Fin n) (d : C)
    (hd : d ∉ I) (hJ : J = insert d I) (u : Equiv.Perm X)
    (hinv : ∀ x, u (u x) = x)
    (hu : ∀ x, pr (u x) = Equiv.swap (old.names b).val d (pr x))
    (hoff : ∀ x, pr x ≠ (old.names b).val → pr x ≠ d → u x = x) :
    ∃ E : BlockChart H X C pr (n+1) J,
      (∀ j a, E.coords (j.castSucc,a) = old.coords (j,a)) ∧ chartHom E.coords (lastSwap H b) = u := by
  classical
  let name (j : Fin (n+1)) : C := Fin.lastCases d (fun k => (old.names k).val) j
  have name_old (j : Fin n) : name j.castSucc = (old.names j).val := by simp [name]
  have name_last : name (Fin.last n) = d := by simp [name]
  have nm_inj : Function.Injective name := by
    intro x y
    refine Fin.lastCases ?_ (fun j => ?_) x <;> refine Fin.lastCases ?_ (fun k => ?_) y
    · exact fun _ => rfl
    · intro h
      rw [name_last,name_old] at h
      exact False.elim (hd (h ▸ (old.names _).property))
    · intro h
      rw [name_last,name_old] at h
      exact False.elim (hd (h ▸ (old.names _).property))
    · intro h
      exact congrArg Fin.castSucc (old.names.injective (Subtype.ext (by simpa only [name_old] using h)))
  have nr : Set.range name = J := by
    rw [hJ]
    ext c
    constructor
    · rintro ⟨j,rfl⟩
      exact Fin.lastCases (by simp [name]) (fun k => by simp [name,(old.names k).property]) j
    · rintro (rfl | hc)
      · exact ⟨Fin.last n,name_last⟩
      · obtain ⟨k,hk⟩ := old.names.surjective ⟨c,hc⟩
        exact ⟨k.castSucc,(name_old _).trans (congrArg Subtype.val hk)⟩
  let names := (Equiv.ofInjective name nm_inj).trans (Equiv.setCongr nr)
  let F (z : Fin (n+1) × H) : X := Fin.lastCases (u (old.coords (b,z.2))) (fun j => old.coords (j,z.2)) z.1
  have f_old (j : Fin n) (a : H) : F (j.castSucc,a) = old.coords (j,a) := by simp [F]
  have f_new (a : H) : F (Fin.last n,a) = u (old.coords (b,a)) := by simp [F]
  have block (j : Fin (n+1)) (a : H) : pr (F (j,a)) = name j :=
    Fin.lastCases (by rw [f_new,hu,old.block,Equiv.swap_apply_left,name_last])
      (fun k => by rw [f_old,old.block,name_old]) j
  have fi : Function.Injective F := by
    rintro ⟨j,a⟩ ⟨k,t⟩ h
    obtain rfl : j = k := nm_inj ((block j a).symm.trans ((congrArg pr h).trans (block k t)))
    apply congrArg (Prod.mk j)
    revert h
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hh
      rw [f_new,f_new] at hh
      exact congrArg Prod.snd (old.coords.injective (u.injective hh))
    · intro hh
      rw [f_old,f_old] at hh
      exact congrArg Prod.snd (old.coords.injective hh)
  have covers (x : X) (hx : pr x ∈ J) : x ∈ Set.range F := by
    rcases (hJ ▸ hx) with he | hi
    · have hux : pr (u x) = (old.names b).val := by rw [hu,he,Equiv.swap_apply_right]
      obtain ⟨⟨j,a⟩,hj⟩ := old.covers (u x) (hux ▸ (old.names b).property)
      obtain rfl : j = b := old.names.injective (Subtype.ext ((old.block j a).symm.trans ((congrArg pr hj).trans hux)))
      exact ⟨(Fin.last n,a),(f_new _).trans ((congrArg u hj).trans (hinv x))⟩
    · obtain ⟨⟨j,a⟩,hj⟩ := old.covers _ hi
      exact ⟨(j.castSucc,a),(f_old _ _).trans hj⟩
  let E : BlockChart H X C pr (n+1) J := ⟨names,⟨F,fi⟩,block,covers⟩
  refine ⟨E,f_old,Equiv.ext (fun x => ?_)⟩
  by_cases hx : x ∈ Set.range E.coords
  · obtain ⟨⟨j,a⟩,rfl⟩ := hx
    rw [chart_apply]
    change F (Equiv.swap b.castSucc (Fin.last n) j,1*a) = u (F (j,a))
    rw [one_mul]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Equiv.swap_apply_right,f_old,f_new,hinv]
    · by_cases he : k = b
      · subst k; rw [Equiv.swap_apply_left,f_new,f_old]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using he) (Fin.castSucc_ne_last _),f_old,hoff]
        · rw [old.block]; exact fun h => he (old.names.injective (Subtype.ext h))
        · rw [old.block]; exact fun h => hd (h ▸ (old.names k).property)
  · have hn : pr x ∉ J := fun h => hx (covers _ h)
    rw [chart_outside _ _ _ hx,hoff]
    · intro he; exact hn (hJ ▸ Set.mem_insert_of_mem _ (he ▸ (old.names b).property))
    · intro he; exact hn (hJ ▸ (he ▸ Set.mem_insert _ _))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Fintype K] [Finite C]
  [MulAction K X] [MulAction K C]

/-- Count the orbit of a distinguished block from conjugates of its regular subgroup.
The upper bound counts movers through a single point in the ambient tower. -/
theorem orbit_count (f : H →* K) (hf : Function.Injective f) (p : K → Prop)
    (hp : ∀ g, p g ↔ ∃ a : H, a ≠ 1 ∧ IsConj (f a) g)
    (pr : X → C) (hs : Function.Surjective pr) (he : ∀ (g : K) (x : X), pr (g • x) = g • pr x)
    (c₀ : C) (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c₀)
    (bound : ∀ x : X, Nat.card {g : {g // p g} // g.val • x ≠ x} ≤ Fintype.card H - 1) :
    Nat.card {g // p g} = Nat.card (MulAction.orbit K c₀) * (Fintype.card H - 1) := by
  classical
  let O := MulAction.orbit K c₀
  let E := {g : K // p g}
  have conj_moves (a : H) (ha : a ≠ 1) (u : K) (x : X) :
      (u * f a * u⁻¹) • x ≠ x ↔ pr x = u • c₀ := by
    have hh := home a ha (u⁻¹ • x)
    rw [he, inv_smul_eq_iff] at hh
    simpa [mul_smul, smul_eq_iff_eq_inv_smul] using hh
  have witnesses (g : E) : ∃ c : O, ∀ x : X, g.val • x ≠ x ↔ pr x = c.val := by
    obtain ⟨a,ha,hc⟩ := (hp g.val).mp g.property
    obtain ⟨u,hu⟩ := isConj_iff.mp hc
    exact ⟨⟨u • c₀, ⟨u,rfl⟩⟩, fun x => hu ▸ conj_moves a ha u x⟩
  let blk (g : E) := (witnesses g).choose
  have spec (g : E) (x : X) : g.val • x ≠ x ↔ pr x = (blk g).val := (witnesses g).choose_spec x
  have fibers (c : O) : Nat.card {g : E // blk g = c} = Fintype.card H - 1 := by
    obtain ⟨x,hx⟩ := hs c.val
    let into (z : {g : E // blk g = c}) : {g : E // g.val • x ≠ x} :=
      ⟨z.val, (spec _ _).mpr (hx.trans (congrArg Subtype.val z.property).symm)⟩
    have hupper := (Nat.card_le_card_of_injective into
      (fun a b he => Subtype.ext (congrArg (fun z : {g : E // g.val • x ≠ x} => z.val) he))).trans (bound x)
    apply le_antisymm hupper
    obtain ⟨u,hu⟩ := c.property
    let inj (a : {a : H // a ≠ 1}) : {g : E // blk g = c} := by
      let g : E := ⟨u*f a*u⁻¹, (hp _).mpr ⟨a,a.property,isConj_iff.mpr ⟨u,rfl⟩⟩⟩
      have hm : g.val • x ≠ x := (conj_moves a a.property u x).mpr (hx.trans hu.symm)
      exact ⟨g, Subtype.ext (((spec _ _).mp hm).symm.trans hx)⟩
    have hinj : Function.Injective inj := by
      intro a b hab
      apply Subtype.ext
      apply hf
      simpa [inj] using congrArg (fun z => z.val.val) hab
    simpa only [Nat.card_eq_fintype_card (α := {a : H // a ≠ 1}), Fintype.card_subtype_compl,
      Fintype.card_subtype_eq] using Nat.card_le_card_of_injective inj hinj
  let _ := Fintype.ofFinite O
  have h := (Nat.card_congr (Equiv.sigmaFiberEquiv blk)).symm
  rw [Nat.card_sigma] at h
  simpa only [fibers, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    ← Nat.card_eq_fintype_card] using h

omit [Fintype K] [Finite C] [MulAction K C] in
/-- A free action on a block of the same size as the group is regular. -/
theorem block_regular (f : H →* K) (pr : X → C) (c : C)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c)
    (hb : Nat.card {x : X // pr x = c} = Fintype.card H) [Finite X]
    (x₀ : X) (hx : pr x₀ = c) : ∀ y, pr y = c → ∃! a : H, f a • x₀ = y := by
  classical
  let F (a : H) : {x : X // pr x = c} := ⟨f a • x₀, by
    by_cases ha : a = 1
    · simpa [ha] using hx
    · apply (home a ha _).mp
      exact fun he => (home a ha x₀).mpr hx (MulAction.injective (f a) he)⟩
  have inj : Function.Injective F := by
    intro a b h
    by_contra hn
    have hne : b⁻¹*a ≠ 1 := by intro he; exact hn ((inv_mul_eq_one.mp he).symm)
    apply (home _ hne _).mpr hx
    have he := congrArg Subtype.val h
    change f a • x₀ = f b • x₀ at he
    simp [map_mul, mul_smul, he]
  let _ := Fintype.ofFinite {x : X // pr x = c}
  have hbij := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj, by simpa only [Nat.card_eq_fintype_card] using hb.symm⟩
  intro y hy
  obtain ⟨a,ha⟩ := hbij.surjective ⟨y,hy⟩
  exact ⟨a, congrArg Subtype.val ha, fun b h => inj ((Subtype.ext h).trans ha.symm)⟩

end Gaetz

namespace Gaetz

open Equiv
open scoped Classical

variable {n : ℕ}

theorem murphy_intertwine {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Perm (Fin (n+1))) V} {σ : Representation ℂ (Perm (Fin (n+1))) W}
    (L : ρ.IntertwiningMap σ) (k : ℕ) (v : V) :
    L (youngMurphy ρ k v) = youngMurphy σ k (L v) := by
  induction k generalizing v with
  | zero => simp [youngMurphy]
  | succ k ih =>
    change L (ρ _ (youngMurphy ρ k (ρ _ v)) + ρ _ v) = σ _ (youngMurphy σ k (σ _ (L v))) + σ _ (L v)
    rw [map_add,L.isIntertwining,ih,L.isIntertwining]

theorem tableau_coefficient {Y Z : YoungDiagram}
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Z))
    (T : ShapeTableaux (n+1) Y) (U : ShapeTableaux (n+1) Z)
    (h : L (Pi.single T 1) U ≠ 0) : T.val = U.val := by
  classical
  apply growth_content_injective
  funext k
  let e : ShapeTableaux (n+1) Y → ℂ := Pi.single T 1
  have he : youngMurphy (youngRep (n+1) Y) k.val e = (contentWord T k : ℂ) • e := by
    funext S
    rw [youngMurphy_diagonal]
    by_cases hs : S = T
    · subst S; rfl
    · simp [e,Pi.single_eq_of_ne hs]
  have hh := congrFun (murphy_intertwine L k.val e) U
  rw [he,map_smul,youngMurphy_diagonal,Pi.smul_apply,smul_eq_mul] at hh
  exact_mod_cast mul_right_cancel₀ h hh

theorem tableau_diagonal_form {Y : YoungDiagram}
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y))
    (f : ShapeTableaux (n+1) Y → ℂ) (U : ShapeTableaux (n+1) Y) :
    L f U = L (Pi.single U 1) U * f U := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  have he : f = ∑ T, f T • Pi.single T (1 : ℂ) := by
    funext S
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single U]
  · exact mul_comm _ _
  · intro T _ hT
    have hz : L (Pi.single T 1) U = 0 := by
      by_contra hn
      exact hT (Subtype.ext (tableau_coefficient L T U hn))
    rw [hz,mul_zero]
  · simp

theorem tableau_intertwiner_zero {Y Z : YoungDiagram} (h : Y ≠ Z)
    (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Z)) : L = 0 := by
  classical
  let _ := shapeTableaux_finite (n+1) Y
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Y)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext U
  change L f U = 0
  have he : f = ∑ T, f T • Pi.single T (1 : ℂ) := by
    funext S
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro T _
  have hz : L (Pi.single T 1) U = 0 := by
    by_contra hn
    exact h (T.property.symm.trans ((congrArg growthShape (tableau_coefficient L T U hn)).trans U.property))
  simp [hz]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem irreducible_card_le_classes {G I : Type} [Group G] [Fintype G] [Fintype I]
    (index : G → I) (hc : ∀ a b, index a = index b → IsConj a b) :
    Nat.card (IrreducibleCharacter G) ≤ Fintype.card I := by
  classical
  let _ := finite_characters G
  let _ := Fintype.ofFinite (IrreducibleCharacter G)
  let r (i : Set.range index) := i.property.choose
  let v (χ : IrreducibleCharacter G) (i : Set.range index) := χ.val (r i)
  have he (χ : IrreducibleCharacter G) (g : G) : v χ ⟨index g,g,rfl⟩ = χ.val g := by
    obtain ⟨c,hc⟩ := isConj_iff.mp
      (hc g (r ⟨index g,g,rfl⟩) (Exists.choose_spec (show ∃ a, index a = index g from ⟨g,rfl⟩)).symm)
    obtain ⟨_,ρ,_,hχ⟩ := unpackIrrep χ
    change χ.val (r _) = _
    rw [← hc,hχ,Representation.char_conj]
  have lind : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha χ
    have hh (g : G) := congrFun ha (⟨index g,g,rfl⟩ : Set.range index)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,Pi.zero_apply] at hh
    have hz : (∑ g : G, (∑ ψ, a ψ * ψ.val g) * χ.val g⁻¹) = 0 := by simp [hh]
    simp_rw [Finset.sum_mul,mul_assoc] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.mul_sum,character_orthogonal_sum] at hz
    simpa [mul_ite] using hz
  have bound := lind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at bound
  rw [Nat.card_eq_fintype_card]
  exact bound.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

end Gaetz

namespace Gaetz

variable {N G V W : Type} [Group N] [Fintype N] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem coset_trace_sum (i : N →* G) (θ : Representation ℂ G V) (t : G)
    (ht : ∀ v, (∀ a, θ (i a) v = v) → θ t v = v) :
    ∑ a, θ.character (t * i a) = ∑ a, θ.character (i a) := by
  let S := ∑ a, θ (i a)
  have he (b : N) : θ (i b) * S = S := by
    change θ (i b) * (∑ a, θ (i a)) = _
    simp only [Finset.mul_sum,← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft b) (fun a => θ (i a))
  have hs : θ t * S = S := LinearMap.ext (fun v => ht (S v)
    (fun a => LinearMap.congr_fun (he a) v))
  simpa only [Representation.character,S,Finset.mul_sum,map_mul,map_sum] using congrArg (LinearMap.trace ℂ V) hs

omit [Fintype N] in
theorem scalar_end_fixed (i : N →* G) (ρ : Representation ℂ G V)
    [hir : Representation.IsIrreducible (ρ.comp i)] (t : G) (f : Module.End ℂ V)
    (hf : ∀ a, Representation.linHom ρ ρ (i a) f = f) : Representation.linHom ρ ρ t f = f := by
  let σ : Representation ℂ N V := ρ.comp i
  have hh : ∀ a, σ a ∘ₗ f ∘ₗ σ a⁻¹ = f := by
    intro a
    simpa only [Representation.linHom_apply,σ,MonoidHom.comp_apply,map_inv] using hf a
  let L : σ.IntertwiningMap σ := f.intertwiningMap_of_isIntertwiningMap σ σ
    ((Representation.mem_linHom_invariants_iff_isIntertwining f).mp hh).isIntertwining
  obtain ⟨z,hz⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective L
  have he : z • (1 : Module.End ℂ V) = f := congrArg Representation.IntertwiningMap.toLinearMap hz
  rw [← he,map_smul]
  congr 1
  change ρ t * 1 * ρ t⁻¹ = 1
  rw [mul_one,← map_mul,mul_inv_cancel,map_one]

theorem irreducible_coset_orthogonality (i : N →* G) (ρ : Representation ℂ G V)
    [hir : Representation.IsIrreducible (ρ.comp i)] (t : G) :
    ∑ a, ρ.character (t*i a)⁻¹ * ρ.character (t*i a) = (Fintype.card N : ℂ) := by
  let σ : Representation ℂ N V := ρ.comp i
  have he := coset_trace_sum i (Representation.linHom ρ ρ) t (scalar_end_fixed i ρ t)
  simp only [Representation.char_linHom] at he
  rw [he]
  let _ : Invertible (Nat.card N : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hh := Representation.char_orthonormal σ σ
  rw [if_pos ⟨Representation.Equiv.refl _⟩,Nat.card_eq_fintype_card] at hh
  have hc : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H := (inv_mul_eq_iff_eq_mul₀ hc).mp hh
  rw [mul_one] at H
  refine (Finset.sum_congr rfl (fun a _ => ?_)).trans H
  change ρ.character (i a)⁻¹ * ρ.character (i a) = ρ.character (i a) * ρ.character (i a⁻¹)
  rw [map_inv,mul_comm]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : Type} [Group G] [Fintype G]

noncomputable def charDegree (χ : IrreducibleCharacter G) : ℕ := (positive_degree χ).choose

theorem charDegree_pos (χ : IrreducibleCharacter G) : 0 < charDegree χ := (positive_degree χ).choose_spec.1

theorem charDegree_one (χ : IrreducibleCharacter G) : χ.val 1 = (charDegree χ : ℂ) :=
  (positive_degree χ).choose_spec.2

theorem sum_degree_squares [Fintype (IrreducibleCharacter G)] :
    ∑ χ : IrreducibleCharacter G, charDegree χ ^ 2 = Fintype.card G := by
  classical
  obtain ⟨m,L,hL⟩ := regular_character_decomposition G
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have count (χ : IrreducibleCharacter G) :
      (Finset.univ.filter (fun i => L i = χ)).card = charDegree χ := by
    have hh : (∑ i, if L i = χ then (Fintype.card G : ℂ) else 0) =
        (Fintype.card G : ℂ) * χ.val 1 := calc
      _ = ∑ i, ∑ g, (L i).val g * χ.val g⁻¹ := by simp_rw [character_orthogonal_sum]
      _ = ∑ g, (∑ i, (L i).val g) * χ.val g⁻¹ := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = _ := by simp_rw [← hL]; simp [ite_mul]
    rw [charDegree_one] at hh
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hh
    exact_mod_cast (mul_right_cancel₀ hc (hh.trans (mul_comm _ _)))
  have ht := hL 1
  simp only [charDegree_one] at ht
  have he : Fintype.card G = ∑ i, charDegree (L i) := by exact_mod_cast ht
  rw [he]
  calc
    _ = ∑ χ, ∑ i ∈ Finset.univ.filter (fun i => L i = χ), charDegree (L i) := by
      apply Finset.sum_congr rfl
      intro χ _
      calc
        _ = (Finset.univ.filter (fun i => L i = χ)).card * charDegree χ := by rw [count,pow_two]
        _ = ∑ i ∈ Finset.univ.filter (fun i => L i = χ), charDegree χ := by simp
        _ = _ := Finset.sum_congr rfl (fun i hi =>
          congrArg charDegree (Finset.mem_filter.mp hi).2.symm)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (L i)) _

/-- Distinct irreducibles whose squared degrees exhaust the group order give all labels. -/
theorem irreducibles_complete_of_degree_squares {I : Type} [Fintype I]
    (F : I → IrreducibleCharacter G) (hinj : Function.Injective F)
    (hs : ∑ i, charDegree (F i) ^ 2 = Fintype.card G) : Function.Surjective F := by
  classical
  let _ := finite_characters G
  let _ := Fintype.ofFinite (IrreducibleCharacter G)
  have he : (∑ χ ∈ Finset.univ.image F, charDegree χ ^ 2) =
      ∑ χ : IrreducibleCharacter G, charDegree χ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h),hs,sum_degree_squares]
  intro χ
  by_contra! hχ
  have hmem : χ ∉ Finset.univ.image F := by simpa using hχ
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert χ (Finset.univ.image F)))
    (f := fun x => charDegree x ^ 2) (fun x _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hmem,he] at hle
  have hp := pow_pos (charDegree_pos χ) 2
  omega

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

section
variable {G K X : Type} [Group G] [Group K] [MulAction G X] [Fintype X] {d : ℕ}
    (c : G → X → K) (h1 : ∀ x, c 1 x = 1)
    (hm : ∀ a b x, c (a*b) x = c a (b • x) * c b x)
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

noncomputable def actionBlock (g : G) : Matrix (X × Fin d) (X × Fin d) ℂ :=
  fun i j => if i.1 = g • j.1 then (↑(R (c g j.1)) : Matrix _ _ ℂ) i.2 j.2 else 0

include h1 hm in
noncomputable def actionBlockHom [DecidableEq X] : G →* Matrix (X × Fin d) (X × Fin d) ℂ := by
  classical
  refine ⟨⟨actionBlock c R,?_⟩,?_⟩
  · ext ⟨x,i⟩ ⟨y,j⟩
    simp [actionBlock,h1,Matrix.one_apply,Prod.mk.injEq,ite_and]
  · intro a b
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (b • y)]
    · simp [actionBlock,hm,mul_smul,Matrix.mul_apply,ite_mul,Finset.sum_ite_irrel]
    · intro z _ hz
      simp [actionBlock,hz]
    · simp

theorem actionBlock_trace (g : G) :
    Matrix.trace (actionBlock c R g) =
      ∑ x, if x = g • x then Matrix.trace (↑(R (c g x)) : Matrix (Fin d) (Fin d) ℂ) else 0 := by
  classical
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = g • x
  · simp only [Matrix.diag_apply,actionBlock,if_pos hx]
  · simp only [Matrix.diag_apply,actionBlock,if_neg hx,Finset.sum_const_zero]

end

variable {G : Type} [Group G] (K : Subgroup G)

noncomputable def cosetTransport (g : G) (x : G ⧸ K) : K :=
  ⟨(g • x).out⁻¹ * (g * x.out), QuotientGroup.eq.mp (by
    rw [QuotientGroup.out_eq',← smul_eq_mul,MulAction.Quotient.mk_smul_out])⟩

theorem cosetTransport_one (x : G ⧸ K) : cosetTransport K 1 x = 1 := by
  apply Subtype.ext
  change (1 • x).out⁻¹ * (1 * x.out) = 1
  simp

theorem cosetTransport_mul (a b : G) (x : G ⧸ K) :
    cosetTransport K (a*b) x = cosetTransport K a (b • x) * cosetTransport K b x := by
  apply Subtype.ext
  change ((a*b) • x).out⁻¹ * (a*b*x.out) = _ * (a * (b • x).out) * ((b • x).out⁻¹ * (b * x.out))
  rw [mul_smul]
  group

variable [Fintype (G ⧸ K)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

noncomputable def cosetIndRep : Representation ℂ G ((G ⧸ K) × Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    (actionBlockHom (cosetTransport K) (cosetTransport_one K) (cosetTransport_mul K) R)

theorem cosetInd_character (g : G) : (cosetIndRep K R).character g =
    ∑ x : G ⧸ K, if x = g • x then (matrixRep R).character (cosetTransport K g x) else 0 := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  change (actionBlock (cosetTransport K) R g).trace = _
  rw [actionBlock_trace]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp only [matrixRep_character]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] [Fintype H] {n : ℕ}

noncomputable def tensorCharacter (col : Fin n → IrreducibleCharacter H) :
    IrreducibleCharacter (Fin n → H) := by
  classical
  refine ⟨fun h => ∏ j, (col j).val (h j),?_,?_⟩
  · choose d R hR using fun c : IrreducibleCharacter H => c.property.1
    let ρ := tensorColorRep d R col
    refine ⟨_,basedMatrix ρ,fun h => ?_⟩
    rw [based_trace,tensorColor_character]
    exact Finset.prod_congr rfl (fun j _ => hR _ _)
  · simp only [map_prod]
    rw [← Fintype.prod_sum (fun j (a : H) => Complex.normSq ((col j).val a))]
    simp [fun j => (col j).property.2]

theorem tensorCharacter_injective :
    Function.Injective (tensorCharacter (H := H) (n := n)) := by
  classical
  intro c d h
  have prodInner :
      (∑ g : Fin n → H, (tensorCharacter c).val g * (tensorCharacter d).val g⁻¹) =
      ∏ j, (if c j = d j then (Fintype.card H : ℂ) else 0) := by
    change (∑ g : Fin n → H, (∏ j, (c j).val (g j)) * ∏ j, (d j).val (g j)⁻¹) = _
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j (a : H) => (c j).val a * (d j).val a⁻¹)]
    simp only [character_orthogonal_sum]
  rw [h,character_orthogonal_sum,if_pos rfl] at prodInner
  funext j
  by_contra hn
  have hz := Finset.prod_eq_zero (s := Finset.univ)
    (f := fun k => if c k = d k then (Fintype.card H : ℂ) else 0) (Finset.mem_univ j) (if_neg hn)
  rw [hz] at prodInner
  exact Fintype.card_ne_zero (α := Fin n → H) (by exact_mod_cast prodInner)

theorem tensorCharacter_permute (p : Equiv.Perm (Fin n)) (c : Fin n → IrreducibleCharacter H)
    (g : Fin n → H) :
    (tensorCharacter c).val (wreathAction H n p g) = (tensorCharacter (c ∘ p)).val g := by
  change (∏ j, (c j).val (g (p.symm j))) = ∏ j, (c (p j)).val (g j)
  rw [← Equiv.prod_comp p (fun j => (c j).val (g (p.symm j)))]
  simp

theorem tensorCharacter_inertia (c : Fin n → IrreducibleCharacter H) (a : Wreath H n) :
    (∀ g, (tensorCharacter c).val (wreathAction H n a.right g) = (tensorCharacter c).val g) ↔
      a ∈ colorStabilizer H c := by
  simp only [tensorCharacter_permute]
  constructor
  · intro h
    exact congrFun (tensorCharacter_injective (Subtype.ext (funext h)))
  · intro h g
    rw [show c ∘ a.right = c from funext h]

theorem tensorCharacter_surjective :
    Function.Surjective (tensorCharacter (H := H) (n := n)) := by
  classical
  obtain ⟨m,χ,hχ⟩ := regular_character_decomposition H
  have reg (h : Fin n → H) :
      (if h = 1 then (Fintype.card (Fin n → H) : ℂ) else 0) =
        ∑ t : Fin n → Fin m, (tensorCharacter (χ ∘ t)).val h := by
    change _ = ∑ t : Fin n → Fin m, ∏ j, (χ (t j)).val (h j)
    rw [← Fintype.prod_sum (fun j (i : Fin m) => (χ i).val (h j))]
    simp_rw [← hχ]
    simp [Finset.prod_ite_zero,funext_iff]
  intro ψ
  by_contra! hno
  have orth (t : Fin n → Fin m) :=
    character_orthogonal_sum (tensorCharacter (χ ∘ t)) ψ
  simp only [if_neg (hno _)] at orth
  have z : ∑ h : Fin n → H, (if h = 1 then (Fintype.card (Fin n → H) : ℂ) else 0) *
      ψ.val h⁻¹ = 0 := by
    simp_rw [reg,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [orth,Finset.sum_const_zero]
  obtain ⟨a,ha,he⟩ := positive_degree ψ
  simp [ite_mul,he] at z
  exact (Nat.ne_of_gt ha) (by exact_mod_cast z)

noncomputable def tensorCharacterEquiv :
    (Fin n → IrreducibleCharacter H) ≃ IrreducibleCharacter (Fin n → H) :=
  Equiv.ofBijective tensorCharacter ⟨tensorCharacter_injective,tensorCharacter_surjective⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {C : Type} {n : ℕ} (col : Fin n → C)

abbrev ColorPerms := (c : C) → Equiv.Perm {j : Fin n // col j = c}

def colorBlockPerm : colorStabilizer H col →* ColorPerms col where
  toFun g c := g.val.right.subtypePerm (p := fun j => col j = c) (fun j => by rw [g.property j])
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def joinColorPerm (p : ColorPerms col) : Equiv.Perm (Fin n) :=
  let e := (Equiv.sigmaFiberEquiv col).symm
  e.trans ((Equiv.sigmaCongrRight p).trans e.symm)

theorem joinColorPerm_apply (p : ColorPerms col) (j : Fin n) :
    joinColorPerm col p j = (p (col j) ⟨j,rfl⟩).val := rfl

theorem joinColorPerm_color (p : ColorPerms col) (j : Fin n) :
    col (joinColorPerm col p j) = col j := (p (col j) ⟨j,rfl⟩).property

theorem joinColorPerm_fiber (p : ColorPerms col) (c : C) (x : {j : Fin n // col j = c}) :
    joinColorPerm col p x.val = (p c x).val := by
  obtain ⟨j,rfl⟩ := x
  rfl

noncomputable def liftColorPerm : ColorPerms col →* colorStabilizer H col where
  toFun p := ⟨SemidirectProduct.inr (joinColorPerm col p),joinColorPerm_color col p⟩
  map_one' := rfl
  map_mul' p q := by
    apply Subtype.ext
    change SemidirectProduct.inr (joinColorPerm col (p*q)) =
      (SemidirectProduct.inr (joinColorPerm col p) : Wreath H n) * SemidirectProduct.inr (joinColorPerm col q)
    rw [← map_mul]
    apply congrArg
    apply Equiv.ext
    intro j
    exact (joinColorPerm_fiber col p (col j) (q (col j) ⟨j,rfl⟩)).symm

theorem colorBlockPerm_lift (p : ColorPerms col) : colorBlockPerm col (liftColorPerm (H := H) col p) = p := by
  funext c
  apply Equiv.ext
  intro j
  exact Subtype.ext (joinColorPerm_fiber col p c j)

theorem colorStabilizer_factor (g : colorStabilizer H col) :
    baseToColor col g.val.left * liftColorPerm col (colorBlockPerm col g) = g := by
  apply Subtype.ext
  exact SemidirectProduct.ext (mul_one _) rfl

theorem colorBlockPerm_ker :
    (colorBlockPerm (H := H) col).ker = (baseToColor (H := H) col).range := by
  ext g
  constructor
  · intro h
    change colorBlockPerm col g = 1 at h
    have hh := colorStabilizer_factor col g
    rw [h,map_one,mul_one] at hh
    exact ⟨_,hh⟩
  · rintro ⟨x,rfl⟩
    rfl

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Finite X]
  [MulAction K X]

theorem first_chart (f : H →* K) (pr : X → C) (c : C) (I : Set C) (hI : I = {c})
    (x₀ : X) (hx : pr x₀ = c) (hb : Nat.card {x : X // pr x = c} = Fintype.card H)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c) :
    ∃ E : BlockChart H X C pr 1 I, (chartHom E.coords).range ≤ ((MulAction.toPermHom K X).comp f).range := by
  classical
  subst I
  let names : Fin 1 ≃ ({c} : Set C) := Equiv.ofBijective (fun _ => ⟨c,Set.mem_singleton _⟩)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  let F (z : Fin 1 × H) : X := f z.2 • x₀
  have hblock (a : H) : pr (f a • x₀) = c := by
    by_cases h : a = 1
    · simpa [h] using hx
    apply (home a h _).mp
    exact (MulAction.injective _).ne ((home _ h _).mpr hx)
  have reg := block_regular f pr c home hb x₀ hx
  have hinj : Function.Injective F := by
    intro x y he
    apply Prod.ext (Subsingleton.elim _ _)
    obtain ⟨a,_,unique⟩ := reg (F y) (hblock y.2)
    exact (unique x.2 he).trans (unique y.2 rfl).symm
  let E : BlockChart H X C pr 1 {c} := ⟨names,⟨F,hinj⟩,fun j a => hblock a,by
    intro x hi
    obtain ⟨a,ha,_⟩ := reg x hi
    exact ⟨(0,a),ha⟩⟩
  refine ⟨E,?_⟩
  rintro _ ⟨w,rfl⟩
  refine ⟨w.left 0,Equiv.ext (fun x => ?_)⟩
  change f (w.left 0) • x = chartHom E.coords w x
  by_cases hh : x ∈ Set.range E.coords
  · obtain ⟨⟨j,a⟩,rfl⟩ := hh
    rw [chart_apply]
    change f (w.left 0) • (f a • x₀) = f (w.left (w.right j)*a) • x₀
    rw [Subsingleton.elim (w.right j) 0,map_mul,mul_smul]
  · rw [chart_outside _ _ _ hh]
    by_cases h : w.left 0 = 1
    · simp [h]
    · exact not_not.mp (fun hne => hh (E.covers _ ((home _ h _).mp hne)))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem embed_first {m n : ℕ} (h : m ≤ n) (a : G 1) :
    embed i (Nat.succ_le_succ h) (firstMap i m a) = firstMap i n a := by
  induction h with
  | refl => simp [embed, Nat.leRecOn_self]
  | step h ih =>
    rw [embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply]
    exact congrArg (i _) ih

omit [∀ n, Fintype (G n)] in
theorem firstMap_injective (hi : ∀ n, Function.Injective (i n)) (n : ℕ) :
    Function.Injective (firstMap i n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (hi _).comp ih

def onBlocks {A B : Type} [Group A] [Group B] (j : A →* B) (r : ℕ) :
    B →* Equiv.Perm (suppGraph j r).ConnectedComponent where
  toFun g := (graphPerm j r g).connectedComponentEquiv
  map_one' := by
    apply Equiv.ext
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact congrArg (suppGraph j r).connectedComponentMk (one_smul B v)
  map_mul' g h := by
    apply Equiv.ext
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact congrArg (suppGraph j r).connectedComponentMk (mul_smul g h v)

def blockOrbit {m N : ℕ} (i : ∀ n, G n →* G (n+1)) (h : m ≤ N) (r : ℕ)
    (c : (suppGraph (i N) r).ConnectedComponent) :=
  Set.range (fun g : G (m+1) => onBlocks (i N) r (embed i (Nat.succ_le_succ h) g) c)

theorem tower_orbit_count (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) {m n : ℕ} (hm : m ≤ n+1)
    (c : (suppGraph (i (n+1)) r).ConnectedComponent)
    (hc : ∀ a : G 1, a ≠ 1 → ∀ q : Cosets (i (n+1)), firstMap i (n+1) a • q ≠ q ↔ q ∈ c.supp) :
    Nat.card (blockOrbit i hm r c) = m+1 := by
  classical
  let S := suppGraph (i (n+1)) r
  let j := embed i (Nat.succ_le_succ hm)
  let _ : MulAction (G (m+1)) (Cosets (i (n+1))) := MulAction.compHom _ j
  let _ : MulAction (G (m+1)) S.ConnectedComponent :=
    MulAction.compHom _ ((onBlocks (i (n+1)) r).comp j)
  let p (g : G (m+1)) := moved (i m) g = r
  have hh (a : G 1) (ha : a ≠ 1) (x : Cosets (i (n+1))) :
      firstMap i m a • x ≠ x ↔ S.connectedComponentMk x = c := by
    change (embed i (Nat.succ_le_succ hm) (firstMap i m a)) • x ≠ x ↔ _
    rw [embed_first hm]
    exact hc a ha x
  have upper (x : Cosets (i (n+1))) :
      Nat.card {g : {g // p g} // g.val • x ≠ x} ≤ Fintype.card (G 1) - 1 := by
    let F (z : {g : {g // p g} // g.val • x ≠ x}) :
        {y : {y : G (n+2) // moved (i (n+1)) y = r} // y.val • x ≠ x} :=
      ⟨⟨j z.val.val, (embed_moved hi ht hm _).trans z.val.property⟩, z.property⟩
    have hj : Function.Injective F := by
      intro a b he
      apply Subtype.ext
      apply Subtype.ext
      exact embed_injective hi _ (congrArg (fun z => z.val.val) he)
    have h := Nat.card_le_card_of_injective F hj
    rw [movers_through h0 hi ht (by omega)] at h
    simpa [tower_order h0 hi ht] using h
  have h := orbit_count (firstMap i m) (firstMap_injective hi m) p
    (moved_iff_from_first h0 hi ht (by omega) m) S.connectedComponentMk
    (fun c => c.exists_rep) (fun _ _ => rfl) c hh upper
  change Nat.card {g : G (m+1) // moved (i m) g = r} =
    Nat.card (blockOrbit i hm r c) * (Fintype.card (G 1) - 1) at h
  rw [count_minimal h0 hi ht (by omega), tower_order h0 hi ht] at h
  simp only [pow_one, Nat.factorial_one, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r-1) h.symm

end Gaetz

namespace Gaetz

open scoped Classical
variable {n : ℕ} {Y : YoungDiagram}

theorem generator_switched (i : Fin n) (T : ShapeTableaux (n+1) Y) (h)
    (f : ShapeTableaux (n+1) Y → ℂ) :
    seminormalGenerator i f T = seminormalPair (contentWord T i.castSucc) (contentWord T i.succ)
      (f T) (f (switchedTableau i T h)) := by
  classical
  simp [seminormalGenerator,h]

theorem switch_coeff_ne_zero (i : Fin n) (T : ShapeTableaux (n+1) Y)
    (h : ¬ T.val.box i.castSucc < T.val.box i.succ) :
    seminormalOff (contentWord T i.castSucc) (contentWord T i.succ) ≠ 0 := by
  let x := contentWord T i.castSucc
  let y := contentWord T i.succ
  have hh : y-x ≤ -2 ∨ 2 ≤ y-x := axialDistance_incomparable T.val i h
  have hn : (y : ℂ)-x ≠ 0 := by exact_mod_cast (show y-x ≠ 0 by omega)
  change seminormalOff x y ≠ 0
  rw [seminormalOff,if_neg (show ¬(y-x=1 ∨ x-y=1) by omega)]
  unfold seminormalDiag
  intro he
  field_simp at he
  have he' : (y : ℂ)-x = -1 := by linear_combination he
  exact (show y-x ≠ -1 by omega) (by exact_mod_cast he')

theorem tableau_end_scalar (L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y))
    (T₀ : ShapeTableaux (n+1) Y) : ∃ c : ℂ, c • (1 : (youngRep (n+1) Y).IntertwiningMap _) = L := by
  classical
  let D (T : ShapeTableaux (n+1) Y) := L (Pi.single T 1) T
  have hs (i : Fin n) (T : ShapeTableaux (n+1) Y) (h) : D (switchedTableau i T h) = D T := by
    let U := switchedTableau i T h
    let e : ShapeTableaux (n+1) Y → ℂ := Pi.single U 1
    have hu : T ≠ U := by
      intro he
      have hh := congrArg (fun S : ShapeTableaux (n+1) Y => S.val.box i.castSucc) he
      change T.val.box i.castSucc = T.val.box (Equiv.swap i.castSucc i.succ i.castSucc) at hh
      rw [Equiv.swap_apply_left] at hh
      exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne (T.val.inj hh)
    have he := congrFun (L.isIntertwining (youngRep (n+1) Y) (youngRep (n+1) Y) (Equiv.swap i.castSucc i.succ) e) T
    rw [youngRep_swap,tableau_diagonal_form L _ T,generator_switched i T h,generator_switched i T h,
      tableau_diagonal_form L e T,tableau_diagonal_form L e U] at he
    have ht : e T = 0 := Pi.single_eq_of_ne hu _
    have hv : e U = 1 := Pi.single_eq_same _ _
    change D T * seminormalPair _ _ (e T) (e U) = seminormalPair _ _ (D T * e T) (D U * e U) at he
    simp only [seminormalPair,ht,hv,mul_zero,zero_add,mul_one] at he
    exact (mul_left_cancel₀ (switch_coeff_ne_zero i T h) (he.symm.trans (mul_comm _ _)))
  refine ⟨D T₀,?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext U
  change D T₀ * f U = L f U
  rw [tableau_diagonal_form]
  change D T₀ * f U = D U * f U
  rw [tableau_switch_connected D hs T₀ U]

theorem youngRep_irreducible (n : ℕ) (Y : YoungDiagram) (hy : Y.cells.card = n) :
    (youngRep n Y).IsIrreducible := by
  classical
  let _ := shapeTableaux_finite n Y
  let _ := Fintype.ofFinite (ShapeTableaux n Y)
  obtain ⟨T⟩ := tableau_nonempty Y hy
  let _ : Nonempty (ShapeTableaux n Y) := ⟨T⟩
  apply simple_of_end_one
  cases n with
  | zero =>
    let _ : Subsingleton (ShapeTableaux 0 Y) := ⟨fun _ _ => Subtype.ext (growth_ext (fun j => Fin.elim0 j))⟩
    apply (norm_iff_end_one _).mp
    have hc (g : Equiv.Perm (Fin 0)) : (youngRep 0 Y).character g = 1 := by
      rw [Subsingleton.elim g 1,Representation.char_one]
      simp [Fintype.card_eq_one_iff.mpr ⟨T,fun _ => Subsingleton.elim _ _⟩]
    simp [hc]
  | succ n =>
    have hn : (1 : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y)) ≠ 0 := by
      intro he
      exact one_ne_zero (α := ℂ) (congrArg (fun L : (youngRep (n+1) Y).IntertwiningMap (youngRep (n+1) Y) =>
        L (fun _ => 1) T) he)
    exact (finrank_eq_one_iff_of_nonzero' _ hn).mpr
      (fun L => tableau_end_scalar L T)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

variable {G : Type} [Group G] [Fintype G] (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)]
    {d : ℕ} (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem induced_character_formula (g : G) :
    (cosetIndRep K R).character g = induce K.subtype (matrixRep R).character g := by
  classical
  rw [cosetInd_character,induce]
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := K)
  let f (q : G ⧸ K) := if q = g • q then (matrixRep R).character (cosetTransport K g q) else 0
  have hh (t : G) : (∑ a : K, if t⁻¹*g*t = K.subtype a then (matrixRep R).character a else 0) =
      f (e t).1 := by
    let q : G ⧸ K := QuotientGroup.mk t
    change _ = f q
    have hfix : q = g • q ↔ t⁻¹*g*t ∈ K := by
      change QuotientGroup.mk t = (QuotientGroup.mk (g*t) : G ⧸ K) ↔ _
      rw [QuotientGroup.eq,mul_assoc]
    by_cases h : q = g • q
    · let a : K := ⟨t⁻¹*g*t,hfix.mp h⟩
      have ha (b : K) : t⁻¹*g*t = K.subtype b ↔ a = b := ⟨fun he => Subtype.ext he,congrArg Subtype.val⟩
      simp only [ha,Finset.sum_ite_eq,Finset.mem_univ,if_true,f,if_pos h]
      obtain ⟨s,hs⟩ := QuotientGroup.mk_out_eq_mul (s := K) t
      have he : cosetTransport K g q = s⁻¹ * a * s := by
        apply Subtype.ext
        change (g • q).out⁻¹ * (g*q.out) = (s.val)⁻¹ * (t⁻¹*g*t) * s.val
        rw [← h,show q.out = t * s.val from hs]
        group
      rw [he]
      simpa using (Representation.char_conj (matrixRep R) a s⁻¹).symm
    · have hne (a : K) : t⁻¹*g*t ≠ K.subtype a := fun hh => h (hfix.mpr (hh ▸ a.property))
      simp only [if_neg (hne _),Finset.sum_const_zero,f,if_neg h]
  simp_rw [hh]
  rw [e.sum_comp (fun p : (G ⧸ K) × K => f p.1),Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  change (∑ q, f q) = _
  field_simp

theorem induction_reciprocity {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (i : A →* B) (χ : A → ℂ) (ψ : B → ℂ) (hψ : IsClassFunction ψ) :
    (∑ g : B, induce i χ g * ψ g⁻¹) / Fintype.card B =
      (∑ a : A, χ a * ψ ((i a)⁻¹)) / Fintype.card A := by
  classical
  have hh (t : B) (a : A) :
      ∑ g : B, (if t⁻¹*g*t = i a then χ a else 0) * ψ g⁻¹ = χ a * ψ (i a)⁻¹ := by
    have he (g : B) : t⁻¹*g*t = i a ↔ g = t*i a*t⁻¹ := by
      constructor <;> intro h
      · rw [← h]; group
      · rw [h]; group
    simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      mul_inv_rev,inv_inv]
    congr 1
    simpa [mul_assoc] using hψ t⁻¹ (i a)⁻¹
  have hs : (∑ g : B, (∑ t : B, ∑ a : A, if t⁻¹*g*t = i a then χ a else 0) * ψ g⁻¹) =
      Fintype.card B * (∑ a : A, χ a * ψ (i a)⁻¹) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A)),hh]
    simp [Finset.mul_sum]
  simp only [induce,div_mul_eq_mul_div,← Finset.sum_div,hs]
  field_simp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

variable {G K X : Type} [Group G] [Group K] [MulAction G X]
    (c : G → X → K) (h1 : ∀ x, c 1 x = 1)
    (hm : ∀ a b x, c (a*b) x = c a (b • x) * c b x)

noncomputable def isotropyHom (x : X) : MulAction.stabilizer G x →* K where
  toFun g := c g.val x
  map_one' := h1 x
  map_mul' a b := (hm a b x).trans (by rw [show (b : G) • x = x from b.property])

include hm in
theorem cocycle_fixed_conjugate (x : X) (g : G) (q : G ⧸ MulAction.stabilizer G x)
    (hq : g • q = q) :
    c g (q.out • x) = c q.out x * c (cosetTransport (MulAction.stabilizer G x) g q).val x *
      (c q.out x)⁻¹ := by
  let r := cosetTransport (MulAction.stabilizer G x) g q
  have he : g*q.out = q.out*r.val := by
    change g*q.out = q.out * ((g • q).out⁻¹ * (g*q.out))
    rw [hq,mul_inv_cancel_left]
  have hr : r.val • x = x := r.property
  have hh := congrArg (fun z => c z x) he
  rw [hm,hm,hr] at hh
  exact eq_mul_inv_of_mul_eq hh

variable {d : ℕ} (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem orbit_ind_character (x : X) [Fintype (G ⧸ MulAction.stabilizer G x)] (g : G) :
    (cosetIndRep (MulAction.stabilizer G x) (R.comp (isotropyHom c h1 hm x))).character g =
      ∑ q : G ⧸ MulAction.stabilizer G x, if q.out • x = g • (q.out • x)
        then (matrixRep R).character (c g (q.out • x)) else 0 := by
  classical
  rw [cosetInd_character]
  apply Finset.sum_congr rfl
  intro q _
  have hx : MulAction.ofQuotientStabilizer G x q = q.out • x := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hiff : q = g • q ↔ q.out • x = g • (q.out • x) := by
    rw [← hx,← MulAction.ofQuotientStabilizer_smul]
    exact (MulAction.injective_ofQuotientStabilizer G x).eq_iff.symm
  by_cases h : q = g • q
  · rw [if_pos h,if_pos (hiff.mp h),cocycle_fixed_conjugate c hm x g q h.symm,
      Representation.char_conj]
    rfl
  · rw [if_neg h,if_neg (fun e => h (hiff.mpr e))]

/-- Splitting a block representation into orbits gives an induction formula on each orbit. -/
theorem orbit_induction_sum [Fintype X] [Fintype (Quotient (MulAction.orbitRel G X))]
    [∀ o : Quotient (MulAction.orbitRel G X), Fintype (G ⧸ MulAction.stabilizer G o.out)] (g : G) :
    Matrix.trace (actionBlock c R g) = ∑ o : Quotient (MulAction.orbitRel G X),
      (cosetIndRep (MulAction.stabilizer G o.out) (R.comp (isotropyHom c h1 hm o.out))).character g := by
  classical
  rw [actionBlock_trace]
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X
  have he (o : Quotient (MulAction.orbitRel G X)) (q : G ⧸ MulAction.stabilizer G o.out) :
      e.symm ⟨o,q⟩ = q.out • o.out := by
    change MulAction.ofQuotientStabilizer G o.out q = _
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [← e.symm.sum_comp (fun x => if x = g • x then
    Matrix.trace (↑(R (c g x)) : Matrix (Fin d) (Fin d) ℂ) else 0),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  rw [orbit_ind_character]
  simp only [he,matrixRep_character]

end Gaetz

namespace Gaetz

variable {D G : Type} [Group D] [Group G] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)

abbrev restrictedOrbit (g : G) : Quotient (MulAction.orbitRel D (G ⧸ K)) :=
  Quotient.mk _ (QuotientGroup.mk g)

include act in
theorem restrictedOrbit_eq (a b : G) :
    restrictedOrbit (D := D) K a = restrictedOrbit (D := D) K b ↔
      DoubleCoset.mk i.range K a = DoubleCoset.mk i.range K b := by
  rw [DoubleCoset.eq]
  change Quotient.mk _ (QuotientGroup.mk a : G ⧸ K) = Quotient.mk _ (QuotientGroup.mk b) ↔ _
  rw [eq_comm,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨d,hd⟩
    rw [act] at hd
    change (QuotientGroup.mk (i d*a) : G ⧸ K) = QuotientGroup.mk b at hd
    exact ⟨i d,⟨d,rfl⟩,_,QuotientGroup.eq.mp hd,(mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨_,⟨d,rfl⟩,k,hk,rfl⟩
    refine ⟨d,?_⟩
    rw [act]
    change (QuotientGroup.mk (i d*a) : G ⧸ K) = QuotientGroup.mk (i d*a*k)
    exact (QuotientGroup.mk_mul_of_mem _ hk).symm

noncomputable def doubleCosetOrbitEquiv :
    DoubleCoset.Quotient (G := G) i.range K ≃ Quotient (MulAction.orbitRel D (G ⧸ K)) := by
  let f : DoubleCoset.Quotient (G := G) i.range K → Quotient (MulAction.orbitRel D (G ⧸ K)) :=
    Quotient.lift (restrictedOrbit (D := D) K)
      (fun a b h => (restrictedOrbit_eq i K act a b).mpr (Quotient.sound h))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact (restrictedOrbit_eq i K act x y).mp
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      induction x using Quotient.inductionOn' with
      | _ g => exact ⟨DoubleCoset.mk _ _ g,rfl⟩

include act in
theorem coset_stabilizer_mem (q : G ⧸ K) (a : D) :
    a ∈ MulAction.stabilizer D q ↔ q.out⁻¹ * i a * q.out ∈ K := by
  change a • q = q ↔ _
  rw [act,eq_comm]
  conv_lhs => lhs; rw [← QuotientGroup.out_eq' q]
  conv_lhs => rhs; rw [← MulAction.Quotient.mk_smul_out K (i a) q]
  rw [QuotientGroup.eq,mul_assoc]
  rfl

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] [Fintype H] {n : ℕ}

theorem tensorCharacter_remove_last (c : Fin (n+1) → IrreducibleCharacter H) (h : Fin n → H) :
    (tensorCharacter c).val (baseIncl H n h) =
      (tensorCharacter (c ∘ Fin.castSucc)).val h * charDegree (c (Fin.last n)) := by
  change (∏ j, (c j).val ((baseIncl H n h) j)) = _
  rw [Fin.prod_univ_castSucc]
  simp [baseIncl,charDegree_one,tensorCharacter]

open scoped Classical in
theorem tensorCharacter_branching (c : Fin n → IrreducibleCharacter H)
    (t : Fin (n+1) → IrreducibleCharacter H) :
    branching (baseIncl H n) (tensorCharacter c) (tensorCharacter t) =
      if c = t ∘ Fin.castSucc then (charDegree (t (Fin.last n)) : ℂ) else 0 := by
  classical
  unfold branching
  simp_rw [tensorCharacter_remove_last,char_inverse]
  let A := tensorCharacter (t ∘ Fin.castSucc)
  let B := tensorCharacter c
  have he (h : Fin n → H) : B.val h⁻¹ * (A.val h * charDegree (t (Fin.last n))) =
      (A.val h * B.val h⁻¹) * charDegree (t (Fin.last n)) := by ring
  change (∑ h, B.val h⁻¹ * (A.val h * charDegree (t (Fin.last n)))) / _ = _
  simp_rw [he,← Finset.sum_mul,character_orthogonal_sum]
  have hc : (Fintype.card (Fin n → H) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : A = B ↔ c = t ∘ Fin.castSucc := tensorCharacter_injective.eq_iff.trans eq_comm
  by_cases h : c = t ∘ Fin.castSucc
  · rw [if_pos h,if_pos (hh.mpr h)]
    field_simp
  · rw [if_neg h,if_neg (fun e => h (hh.mp e))]
    simp

theorem tensorColor_irreducible (d : IrreducibleCharacter H → ℕ)
    (R : ∀ c, H →* Matrix.GeneralLinearGroup (Fin (d c)) ℂ)
    (hR : ∀ c g, c.val g = Matrix.trace (↑(R c g) : Matrix (Fin (d c)) (Fin (d c)) ℂ))
    (col : Fin n → IrreducibleCharacter H) : (tensorColorRep d R col).IsIrreducible := by
  classical
  have hd (c : IrreducibleCharacter H) : charDegree c = d c := by
    have hh := hR c 1
    rw [charDegree_one] at hh
    simpa using hh
  have non (j : Fin n) : NeZero (d (col j)) :=
    ⟨(hd (col j)) ▸ Nat.ne_of_gt (charDegree_pos (col j))⟩
  let _ : Nonempty (ColorBasis d col) := ⟨fun j => (0 : Fin (d (col j)))⟩
  apply simple_of_end_one
  apply (norm_iff_end_one _).mp
  have he (g : Fin n → H) : (tensorColorRep d R col).character g =
      (tensorCharacter col).val g := by
    rw [tensorColor_character]
    exact Finset.prod_congr rfl (fun j _ => (hR _ _).symm)
  simp_rw [he]
  exact (tensorCharacter col).property.2

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {C : Type} [Finite C]

/-- Every permutation preserving the orbit can be realized on that orbit. -/
def FullOn (K : Subgroup (Equiv.Perm C)) (S : Set C) : Prop :=
  ∀ p : Equiv.Perm C, (∀ x, p x ∈ S ↔ x ∈ S) → ∃ k ∈ K, ∀ x ∈ S, k x = p x

omit [Finite C] in
theorem extend_full {K L : Subgroup (Equiv.Perm C)} (hKL : K ≤ L)
    (S T : Set C) (y : C) (hy : y ∉ S) (hT : T = insert y S)
    (hK : ∀ k ∈ K, ∀ x, k x ∈ S ↔ x ∈ S)
    (hL : ∀ k ∈ L, ∀ x, k x ∈ T ↔ x ∈ T)
    (htrans : ∀ z ∈ T, ∃ l ∈ L, l y = z) (ih : FullOn K S) : FullOn L T := by
  intro p hp
  have hyT : y ∈ T := hT ▸ Set.mem_insert _ _
  obtain ⟨l,hl,hly⟩ := htrans (p y) ((hp y).mpr hyT)
  let a := l⁻¹ * p
  have hay : a y = y := by change l.symm (p y) = y; rw [← hly, l.symm_apply_apply]
  have hdiff (x : C) : x ∈ S ↔ x ∈ T ∧ x ≠ y := by
    rw [hT, Set.mem_insert_iff]; aesop
  have ha (x : C) : a x ∈ S ↔ x ∈ S := by
    rw [hdiff, hdiff x]
    have hne : a x ≠ y ↔ x ≠ y := by rw [← hay, a.injective.ne_iff, hay]
    exact and_congr ((hL _ (L.inv_mem hl) (p x)).trans (hp x)) hne
  obtain ⟨k,hk,hka⟩ := ih a ha
  have hky : k y = y := by
    have := (hL _ (hKL hk) y).mpr hyT
    have := (hK _ hk y).not.mpr hy
    rw [hT, Set.mem_insert_iff] at *
    tauto
  refine ⟨l*k,L.mul_mem hl (hKL hk),fun x hx => ?_⟩
  rcases hT ▸ hx with he | hs
  · simpa [he,hky] using hly
  · change l (k x) = p x
    rw [hka x hs]
    exact l.apply_symm_apply _

theorem one_more {S T : Set C} (h : S ⊆ T) (hc : T.ncard = S.ncard + 1) :
    ∃ y ∉ S, T = insert y S := by
  classical
  have hcard : (T \ S).ncard = 1 := by rw [Set.ncard_sdiff h, hc]; omega
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp hcard
  have H := Set.sdiff_union_of_subset h
  rw [hy, Set.singleton_union] at H
  exact ⟨y,(show y ∈ T \ S by simp [hy]).2,H.symm⟩

omit [Finite C] in
theorem range_orbit_mem (K : Subgroup (Equiv.Perm C)) (c : C) (k : Equiv.Perm C) (hk : k ∈ K) (x : C) :
    k x ∈ MulAction.orbit K c ↔ x ∈ MulAction.orbit K c := by
  change (⟨k,hk⟩ : K) • x ∈ MulAction.orbit K c ↔ _
  simp only [← MulAction.orbit_eq_iff, MulAction.orbit_smul]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def blockHom (i : ∀ n, G n →* G (n+1)) {m N : ℕ} (h : m ≤ N) (r : ℕ) :=
  (onBlocks (i N) r).comp (embed i (Nat.succ_le_succ h))

omit [∀ n, Fintype (G n)] in
theorem blockHom_next {m N : ℕ} (h : m+1 ≤ N) :
    (blockHom i h r).comp (i (m+1)) = blockHom i (Nat.le_of_succ_le h) r := by
  ext x : 1
  change onBlocks _ _ (embed i _ (i _ x)) = onBlocks _ _ (embed i _ x)
  congr 1
  have aux {a b : ℕ} (hab : a+1 ≤ b) (x : G a) :
      embed i hab (i a x) = embed i ((Nat.le_succ a).trans hab) x := by
    induction hab with
    | refl => simp [embed, Nat.leRecOn_self, Nat.leRecOn_succ']
    | step h ih =>
      rw [embed, Nat.leRecOn_succ h, MonoidHom.comp_apply, embed, Nat.leRecOn_succ ((Nat.le_succ _).trans h)]
      exact congrArg (i _) ih
  exact aux (Nat.succ_le_succ h) x

omit [∀ n, Fintype (G n)] in
theorem orbit_range_eq {m N : ℕ} (h : m ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    blockOrbit i h r c = MulAction.orbit (blockHom i h r).range c := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,⟨g,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨_,g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩

theorem tower_full_on {N : ℕ} (c : (suppGraph (i N) r).ConnectedComponent)
    (cards : ∀ m (h : m ≤ N), Nat.card (blockOrbit i h r c) = m+1)
    (m : ℕ) (h : m ≤ N) :
    FullOn (blockHom i h r).range (blockOrbit i h r c) := by
  classical
  induction m with
  | zero =>
    have hc : (blockOrbit i h r c).ncard = 1 := cards _ _
    obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp hc
    rw [hy]
    intro p hp
    refine ⟨1,one_mem _,fun x hx => ?_⟩
    have hpy := (hp y).mpr (Set.mem_singleton y)
    simpa [Set.mem_singleton_iff.mp hx] using hpy.symm
  | succ m ih =>
    let h' := Nat.le_of_succ_le h
    let K := (blockHom i h' r).range
    let L := (blockHom i h r).range
    let S := blockOrbit i h' r c
    let T := blockOrbit i h r c
    have hKL : K ≤ L := by
      rintro _ ⟨g,rfl⟩
      exact ⟨i _ g, DFunLike.congr_fun (blockHom_next (i := i) (r := r) h) g⟩
    have hs : S = MulAction.orbit K c := orbit_range_eq _ _
    have ht : T = MulAction.orbit L c := orbit_range_eq _ _
    have hin : S ⊆ T := by
      rw [hs,ht]
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨k.val,hKL k.property⟩,rfl⟩
    have hcard : T.ncard = S.ncard+1 := by
      change Nat.card (blockOrbit i h r c) = Nat.card (blockOrbit i h' r c) + 1
      rw [cards, cards]
    obtain ⟨y,hy,hins⟩ := one_more hin hcard
    apply extend_full hKL S T y hy hins
    · rw [hs]; exact range_orbit_mem _ _
    · rw [ht]; exact range_orbit_mem _ _
    · intro z hz
      have hyT : y ∈ T := hins ▸ Set.mem_insert _ _
      rw [ht] at hz hyT
      obtain ⟨a,ha⟩ := hyT
      obtain ⟨b,hb⟩ := hz
      exact ⟨(b*a⁻¹).val,(b*a⁻¹).property, by
        change (b*a⁻¹) • y = z
        rw [← ha, mul_smul, inv_smul_smul]
        exact hb⟩
    · exact ih h'

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {X C K : Type} [Group K] [MulAction K X] [MulAction K C]

def SupportedSwap (pr : X → C) (k : K) (c d : C) : Prop :=
  k • c = d ∧ k • d = c ∧ ∀ x, pr x ≠ c → pr x ≠ d → k • x = x

theorem swap_support_budget [Finite X] (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    {c d : C} (hcd : c ≠ d) (r : ℕ)
    (hc : Nat.card {x : X // pr x = c} = r) (hd : Nat.card {x : X // pr x = d} = r)
    (k : K) (h1 : k • c = d) (h2 : k • d = c) (hb : Nat.card {x : X // k • x ≠ x} ≤ 2*r) :
    SupportedSwap pr k c d := by
  let U := {x : X | pr x = c}
  let V := {x : X | pr x = d}
  let M := {x : X | k • x ≠ x}
  have dis : Disjoint U V := Set.disjoint_left.mpr (fun x hx hy => hcd (hx.symm.trans hy))
  have sub : U ∪ V ⊆ M := by
    intro x h hx
    have hh := he k x
    rw [hx] at hh
    rcases h with hu | hv
    · change pr x = c at hu
      exact hcd (by simpa [hu,h1] using hh)
    · change pr x = d at hv
      exact hcd.symm (by simpa [hv,h2] using hh)
  have heq : U ∪ V = M := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_union_eq dis]
    change Nat.card {x : X // k • x ≠ x} ≤ Nat.card {x : X // pr x = c} + Nat.card {x : X // pr x = d}
    rw [hc,hd]; omega)
  refine ⟨h1,h2,fun x hxc hxd => ?_⟩
  by_contra hm
  have hh : x ∈ U ∪ V := heq ▸ hm
  exact hh.elim hxc hxd

theorem conj_supported {pr : X → C} (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    {k : K} {c d : C} (h : SupportedSwap pr k c d) (u : K) :
    SupportedSwap pr (u*k*u⁻¹) (u • c) (u • d) := by
  refine ⟨by simp [mul_smul,h.1], by simp [mul_smul,h.2.1], fun x hxc hxd => ?_⟩
  have hh := h.2.2 (u⁻¹ • x)
  rw [he] at hh
  simp only [mul_smul]
  rw [hh (fun e => hxc (inv_smul_eq_iff.mp e)) (fun e => hxd (inv_smul_eq_iff.mp e)), smul_inv_smul]

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem top_swap_support (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {N : ℕ} (hN : 1 ≤ N)
    (cards : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    {c d : (suppGraph (i N) r).ConnectedComponent} (hcd : c ≠ d) (u : G 2)
    (h1 : onBlocks (i N) r (embed i (Nat.succ_le_succ hN) u) c = d)
    (h2 : onBlocks (i N) r (embed i (Nat.succ_le_succ hN) u) d = c) :
    ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
      (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ hN) u • x = x := by
  let _ := MulAction.compHom (suppGraph (i N) r).ConnectedComponent (onBlocks (i N) r)
  apply (swap_support_budget (suppGraph (i N) r).connectedComponentMk (fun _ _ => rfl)
    hcd r (cards c) (cards d) _ h1 h2 ?_).2.2
  rw [card_support, embed_moved hi ht hN]
  unfold moved
  rw [index_eq hi ht]
  omega

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

noncomputable def youngCharacter {n : ℕ} (Y : YoungShapes n) : IrreducibleCharacter (Equiv.Perm (Fin n)) := by
  let _ := shapeTableaux_finite n Y.val
  let _ := youngRep_irreducible n Y.val Y.property
  exact packIrrep (youngRep n Y.val)

theorem youngCharacter_injective (n : ℕ) : Function.Injective (youngCharacter (n := n)) := by
  classical
  intro Y Z he
  apply Subtype.ext
  cases n with
  | zero =>
    exact YoungDiagram.ext ((Finset.card_eq_zero.mp Y.property).trans (Finset.card_eq_zero.mp Z.property).symm)
  | succ n =>
    by_contra hn
    let _ := shapeTableaux_finite (n+1) Y.val
    let _ := shapeTableaux_finite (n+1) Z.val
    let _ := youngRep_irreducible (n+1) Y.val Y.property
    let _ := youngRep_irreducible (n+1) Z.val Z.property
    obtain ⟨e⟩ := (irrep_chars_iff (youngRep _ Y.val) (youngRep _ Z.val)).mp (congrArg Subtype.val he)
    have hz := tableau_intertwiner_zero hn e.toIntertwiningMap
    obtain ⟨T⟩ := tableau_nonempty Y.val Y.property
    have hh : e (fun _ => 1) = e 0 :=
      (congrArg (fun L : (youngRep _ Y.val).IntertwiningMap (youngRep _ Z.val) => L (fun _ => 1)) hz).trans
        (map_zero e.toLinearEquiv).symm
    exact one_ne_zero (α := ℂ) (congrFun (e.toLinearEquiv.injective hh) T)

theorem youngCharacter_surjective (n : ℕ) : Function.Surjective (youngCharacter (n := n)) := by
  classical
  let _ := finite_characters (Equiv.Perm (Fin n))
  let _ := Fintype.ofFinite (IrreducibleCharacter (Equiv.Perm (Fin n)))
  let _ := Finite.of_injective _ (youngCharacter_injective n)
  let _ := Fintype.ofFinite (YoungShapes n)
  let I := (Fintype.card (Fin n)).Partition
  let index (g : Equiv.Perm (Fin n)) : I := g.partition
  have hc := irreducible_card_le_classes index (fun _ _ => Equiv.Perm.partition_eq_of_isConj.mpr)
  rw [Nat.card_eq_fintype_card] at hc
  have bound : Fintype.card (IrreducibleCharacter (Equiv.Perm (Fin n))) ≤ Fintype.card n.Partition := by
    simpa [I] using hc
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨youngCharacter_injective n,?_⟩).surjective
  exact le_antisymm (Fintype.card_le_of_injective _ (youngCharacter_injective n))
    (bound.trans (Fintype.card_le_of_injective _ partitionShape_injective))

noncomputable def youngCharacterEquiv (n : ℕ) :
    YoungShapes n ≃ IrreducibleCharacter (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective youngCharacter ⟨youngCharacter_injective n,youngCharacter_surjective n⟩

end Gaetz

namespace Gaetz

open scoped Classical

variable {D G : Type} [Group D] [Group G] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)

noncomputable def restrictionCoset (o : DoubleCoset.Quotient (G := G) i.range K) : G ⧸ K :=
  (doubleCosetOrbitEquiv i K act o).out

noncomputable def restrictionIsotropy (x : G ⧸ K) : MulAction.stabilizer D x →* K where
  toFun a := cosetTransport K (i a) x
  map_one' := by simp [cosetTransport_one]
  map_mul' a b := by
    change cosetTransport K (i (a*b)) x = _
    rw [map_mul,cosetTransport_mul,← act,show (b : D) • x = x from b.property]

theorem restrictionCoset_rep (o : DoubleCoset.Quotient (G := G) i.range K) :
    DoubleCoset.mk i.range K (restrictionCoset i K act o).out = o := by
  apply (doubleCosetOrbitEquiv i K act).injective
  change Quotient.mk _ (QuotientGroup.mk (restrictionCoset i K act o).out : G ⧸ K) = _
  rw [QuotientGroup.out_eq']
  exact Quotient.out_eq _

theorem restrictionIsotropy_apply (x : G ⧸ K) (a : MulAction.stabilizer D x) :
    (restrictionIsotropy i K act x a).val = x.out⁻¹ * i a * x.out := by
  change (i a • x).out⁻¹ * (i a * x.out) = _
  rw [← act,show (a : D) • x = x from a.property,mul_assoc]

/-- Character form of the Mackey restriction formula, for any homomorphism into the ambient group. -/
theorem mackey_restriction_character [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) i.range K)]
    [∀ x : G ⧸ K, Fintype (D ⧸ MulAction.stabilizer D x)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (a : D) :
    (cosetIndRep K R).character (i a) =
      ∑ o : DoubleCoset.Quotient (G := G) i.range K,
        (cosetIndRep (MulAction.stabilizer D (restrictionCoset i K act o))
          (R.comp (restrictionIsotropy i K act (restrictionCoset i K act o)))).character a := by
  classical
  let c (b : D) (x : G ⧸ K) := cosetTransport K (i b) x
  have h1 (x : G ⧸ K) : c 1 x = 1 := by simp [c,cosetTransport_one]
  have hm (b b' : D) (x : G ⧸ K) : c (b*b') x = c b (b' • x) * c b' x := by
    simp only [c,map_mul,cosetTransport_mul,act]
  let e := doubleCosetOrbitEquiv i K act
  let _ := Fintype.ofEquiv _ e
  have hh := orbit_induction_sum c h1 hm R a
  rw [actionBlock_trace] at hh
  rw [cosetInd_character]
  simp only [act,c, matrixRep_character] at hh ⊢
  refine hh.trans ?_
  exact (e.sum_comp (fun o => (cosetIndRep (MulAction.stabilizer D o.out)
    (R.comp (isotropyHom c h1 hm o.out))).character a)).symm

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {C : Type}

theorem swap_preserves [DecidableEq C] {S : Set C} {a b : C} (ha : a ∈ S) (hb : b ∈ S)
    (x : C) : Equiv.swap a b x ∈ S ↔ x ∈ S := by
  by_cases h : x = a
  · simp [h,ha,hb]
  by_cases h' : x = b
  · simp [h',ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem move_two {S : Set C} {a b c d : C} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm C, (∀ x, p x ∈ S ↔ x ∈ S) ∧ p a = c ∧ p b = d := by
  classical
  let l := Equiv.swap a c
  have hp (x : C) : l x ∈ S ↔ x ∈ S := swap_preserves ha hc x
  have hla : l a = c := Equiv.swap_apply_left a c
  have hne : c ≠ l b := hla ▸ l.injective.ne hab
  exact ⟨Equiv.swap (l b) d * l,fun x => (swap_preserves ((hp b).mpr hb) hd _).trans (hp x),
    by simp [Equiv.Perm.mul_apply,hla,Equiv.swap_apply_of_ne_of_ne hne hcd],Equiv.swap_apply_left _ _⟩

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem embed_comp {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (g : G a) :
      embed i hbN (embed i hab g) = embed i (hab.trans hbN) g := by
  induction hbN with
  | refl => simp [embed, Nat.leRecOn_self]
  | step hh ih =>
      simp only [embed, Nat.leRecOn_succ hh, Nat.leRecOn_succ (hab.trans hh), MonoidHom.comp_apply]
      exact congrArg (i _) ih

omit [∀ n, Fintype (G n)] in
theorem blockHom_comp_between {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (blockHom i hbN r).comp (embed i (Nat.succ_le_succ hab)) = blockHom i (hab.trans hbN) r := by
  induction hab with
  | refl => ext g : 1; simp [embed, Nat.leRecOn_self]
  | step h ih =>
    ext g : 1
    rw [MonoidHom.comp_apply, embed, Nat.leRecOn_succ (Nat.succ_le_succ h), MonoidHom.comp_apply]
    exact (DFunLike.congr_fun (blockHom_next (i := i) (r := r) hbN) _).trans
      (DFunLike.congr_fun (ih (Nat.le_of_succ_le hbN)) g)

omit [∀ n, Fintype (G n)] in
theorem orbit_mono {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    blockOrbit i (hab.trans hbN) r c ⊆ blockOrbit i hbN r c := by
  rintro z ⟨g,rfl⟩
  exact ⟨embed i (Nat.succ_le_succ hab) g,
    Equiv.congr_fun (DFunLike.congr_fun (blockHom_comp_between (i := i) (r := r) hab hbN) g) c⟩

/-- At every rank above the first, any two active blocks admit a lift fixing
the complement pointwise in the common top-rank action. -/
theorem lifts_all_pairs (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i r)
    {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N)
    (hc : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    (c₀ : (suppGraph (i N) r).ConnectedComponent)
    (cards : ∀ a (ha : a ≤ N), Nat.card (blockOrbit i ha r c₀) = a+1)
    {c d : (suppGraph (i N) r).ConnectedComponent}
    (hcin : c ∈ blockOrbit i h r c₀) (hdin : d ∈ blockOrbit i h r c₀) (hcd : c ≠ d) :
    ∃ g : G (m+1), blockHom i h r g c = d ∧ blockHom i h r g d = c ∧
      ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
        (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ h) g • x = x := by
  classical
  let S := suppGraph (i N) r
  let I := blockOrbit i h r c₀
  let J := blockOrbit i (hm.trans h) r c₀
  have hJ : J.ncard = 2 := cards 1 _
  obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp hJ
  have ha : a ∈ J := he ▸ Set.mem_insert _ _
  have hb : b ∈ J := he ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := tower_full_on c₀ cards 1 (hm.trans h) (Equiv.swap a b) (swap_preserves ha hb)
  have hu1 : blockHom i (hm.trans h) r u a = b := (hu a ha).trans (Equiv.swap_apply_left _ _)
  have hu2 : blockHom i (hm.trans h) r u b = a := (hu b hb).trans (Equiv.swap_apply_right _ _)
  let _ := MulAction.compHom S.ConnectedComponent (onBlocks (i N) r)
  have hs : SupportedSwap S.connectedComponentMk (embed i (Nat.succ_le_succ (hm.trans h)) u) a b :=
    ⟨hu1,hu2,top_swap_support hi ht (hm.trans h) hc hab u hu1 hu2⟩
  have sub : J ⊆ I := orbit_mono hm h c₀
  obtain ⟨p,hp,hpa,hpb⟩ := move_two (sub ha) (sub hb) hcin hdin hab hcd
  obtain ⟨_,⟨t,rfl⟩,ht'⟩ := tower_full_on c₀ cards m h p hp
  let j := embed i (Nat.succ_le_succ h)
  let v := embed i (Nat.succ_le_succ hm) u
  have hja : (j t) • a = c := (ht' a (sub ha)).trans hpa
  have hjb : (j t) • b = d := (ht' b (sub hb)).trans hpb
  have hsv := conj_supported (pr := S.connectedComponentMk) (fun _ _ => rfl) hs (j t)
  rw [hja,hjb] at hsv
  have hh : j (t*v*t⁻¹) = j t * embed i (Nat.succ_le_succ (hm.trans h)) u * (j t)⁻¹ := by
    simp only [map_mul,map_inv,j,v,embed_comp]
  refine ⟨t*v*t⁻¹,?_⟩
  change SupportedSwap S.connectedComponentMk (j _) c d
  rwa [hh]

end Gaetz

namespace Gaetz

variable {H K X C : Type} [Group H] [Group K] [Fintype H] [Fintype K]
  [MulAction K X] [MulAction K C]

/-- At the second rank the two disjoint copies of the first group occupy
the entire block kernel. A supported interchange can therefore be corrected
on one side to have square acting trivially. -/
theorem straighten_swap (pr : X → C) (he : ∀ (k : K) x, pr (k • x) = k • pr x)
    (f : H →* K) {c d : C} (hcd : c ≠ d) (x₀ : X) (hx : pr x₀ = c)
    (home : ∀ a : H, a ≠ 1 → ∀ x : X, f a • x ≠ x ↔ pr x = c)
    (hf : ∀ a : H, ∀ b : C, f a • b = b)
    (u : K) (hu : SupportedSwap pr u c d) (hsize : Fintype.card K = 2 * Fintype.card H ^ 2) :
    ∃ k : K, SupportedSwap pr k c d ∧ ∀ x : X, k • (k • x) = x := by
  classical
  have off (a : H) (x : X) (h : pr x ≠ c) : f a • x = x := by
    by_cases h1 : a = 1
    · simp [h1]
    exact not_not.mp (fun h2 => h ((home a h1 x).mp h2))
  have free : Function.Injective (fun a : H => f a • x₀) := by
    intro a b hab
    by_contra hn
    have hne : b⁻¹*a ≠ 1 := fun h => hn (inv_mul_eq_one.mp h).symm
    apply (home _ hne _).mpr hx
    simp [map_mul,mul_smul,hab]
  let g (b : H) := u * f b * u⁻¹
  have gc (b : H) (z : C) : g b • z = z := by simp [g,mul_smul,hf]
  have gon (b : H) (x : X) (h : pr x ≠ d) : g b • x = x := by
    have hh : pr (u⁻¹ • x) ≠ c := by rw [he]; exact fun e => h ((inv_smul_eq_iff.mp e).trans hu.1)
    simp [g,mul_smul,off b _ hh]
  let v (a b : H) := f a * g b
  have vc (a b : H) (z : C) : v a b • z = z := by simp [v,mul_smul,hf,gc]
  have v1 (a b : H) : v a b • x₀ = f a • x₀ := by simp [v,mul_smul,gon b x₀ (hx ▸ hcd)]
  have v2 (a b : H) : v a b • (u • x₀) = u • (f b • x₀) := by
    have hh : pr (u • (f b • x₀)) ≠ c := by simp [he,hx,hf,hu.1,hcd.symm]
    simp [v,g,mul_smul,off a _ hh]
  have vinj {a b a' b' : H} (h : v a b = v a' b') : a = a' ∧ b = b' := by
    exact ⟨free (by simpa only [v1] using congrArg (fun z : K => z • x₀) h),
      free (MulAction.injective u (by simpa only [v2] using congrArg (fun z : K => z • (u • x₀)) h))⟩
  let code (t : Bool × H × H) : K := (if t.1 then u else 1) * v t.2.1 t.2.2
  have sep (a b a' b' : H) : v a b ≠ u*v a' b' := by
    intro hh
    exact hcd (by simpa only [mul_smul,vc,hu.1] using congrArg (fun k : K => k • c) hh)
  have hinj : Function.Injective code := by
    rintro ⟨s,a,b⟩ ⟨t,a',b'⟩ h
    cases s <;> cases t <;> simp only [code, Bool.false_eq_true, if_false, if_true, one_mul,
      mul_right_inj] at h
    · obtain ⟨rfl,rfl⟩ := vinj h; rfl
    · exact False.elim (sep _ _ _ _ h)
    · exact False.elim (sep _ _ _ _ h.symm)
    · obtain ⟨rfl,rfl⟩ := vinj h; rfl
  have surj := ((Fintype.bijective_iff_injective_and_card code).mpr
    ⟨hinj,by simp [Fintype.card_prod,hsize,pow_two]⟩).surjective
  obtain ⟨⟨t,a,b⟩,hab⟩ := surj (u*u)
  have hv : v a b = u*u := by
    cases t
    · simpa [code] using hab
    · have h := congrArg (fun k : K => k • c) hab
      simp only [code,if_true,mul_smul,vc,hu.1,hu.2.1] at h
      exact False.elim (hcd h.symm)
  have square (z : X) (hz : pr z = c) : u • (u • z) = f a • z := by
    rw [← mul_smul,← hv]
    simp [v,mul_smul,gon b z (hz ▸ hcd)]
  let k := u * f a⁻¹
  have kc : k • c = d := by simp only [k,mul_smul,hf,hu.1]
  have kd : k • d = c := by simp only [k,mul_smul,hf,hu.2.1]
  have ko (z : X) (hc : pr z ≠ c) (hd : pr z ≠ d) : k • z = z := by
    exact (mul_smul u (f a⁻¹) z).trans (by rw [off _ _ hc,hu.2.2 _ hc hd])
  have sqc (z : X) (hz : pr z = c) : k • (k • z) = z := by
    have h1 : pr (f a⁻¹ • z) = c := by rw [he,hf,hz]
    have h2 : pr (u • (f a⁻¹ • z)) ≠ c := by rw [he,h1,hu.1]; exact hcd.symm
    simp only [k,mul_smul]
    rw [off _ _ h2,square _ h1,map_inv,smul_inv_smul]
  refine ⟨k,⟨kc,kd,ko⟩,fun z => ?_⟩
  by_cases hc : pr z = c
  · exact sqc z hc
  by_cases hd : pr z = d
  · exact MulAction.injective k (sqc (k • z) (by rw [he,hd,kd]))
  · rw [ko z hc hd,ko z hc hd]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped TensorProduct

variable {k n : ℕ}

noncomputable def diagramSlots (Y : DiagramsAt k n) : (Σ j, Fin (Y.val j).cells.card) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using Y.property)

noncomputable def slotColor (Y : DiagramsAt k n) (i : Fin n) : Fin k := ((diagramSlots Y).symm i).1

noncomputable def fiberSlots (Y : DiagramsAt k n) (j : Fin k) :
    Fin (Y.val j).cells.card ≃ {i : Fin n // slotColor Y i = j} where
  toFun p := ⟨diagramSlots Y ⟨j,p⟩,by simp [slotColor]⟩
  invFun i := Fin.cast (congrArg (fun c => (Y.val c).cells.card) i.property) ((diagramSlots Y).symm i.val).2
  left_inv p := Fin.ext (congrArg (fun z : Σ j, Fin (Y.val j).cells.card => z.2.val) ((diagramSlots Y).symm_apply_apply ⟨j,p⟩))
  right_inv i := by
    apply Subtype.ext
    apply (diagramSlots Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Sigma.ext i.property.symm
    exact (Fin.heq_ext_iff (congrArg (fun c => (Y.val c).cells.card) i.property.symm)).mpr rfl

variable (H : Type) [Group H]

noncomputable def blockYoungAction (Y : DiagramsAt k n) (j : Fin k) :
    Representation ℂ (colorStabilizer H (slotColor Y)) (ShapeTableaux (Y.val j).cells.card (Y.val j) → ℂ) :=
  (youngRep _ _).comp ((fiberSlots Y j).symm.permCongrHom.toMonoidHom.comp
    ((Pi.evalMonoidHom _ j).comp (colorBlockPerm (slotColor Y))))

noncomputable def blockDegree (Y : DiagramsAt k n) (j : Fin k) : ℕ :=
  Module.finrank ℂ (ShapeTableaux (Y.val j).cells.card (Y.val j) → ℂ)

noncomputable def blockMatrices (Y : DiagramsAt k n) (j : Fin k) :
    colorStabilizer H (slotColor Y) →* Matrix.GeneralLinearGroup (Fin (blockDegree Y j)) ℂ := by
  let _ := shapeTableaux_finite (Y.val j).cells.card (Y.val j)
  exact basedMatrix (blockYoungAction H Y j)

noncomputable def allBlocksAction (Y : DiagramsAt k n) : Representation ℂ (colorStabilizer H (slotColor Y))
    (ColorBasis (blockDegree Y) id → ℂ) :=
  (tensorColorRep (blockDegree Y) (blockMatrices H Y) id).comp
    (MonoidHom.pi (fun _ => MonoidHom.id _))

variable (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)

noncomputable def stabilizerYoungModel (Y : DiagramsAt k n) : Representation ℂ (colorStabilizer H (slotColor Y))
    ((ColorBasis d (slotColor Y) → ℂ) ⊗[ℂ] (ColorBasis (blockDegree Y) id → ℂ)) :=
  Representation.tprod (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp
    (colorExtension d R (slotColor Y))) (allBlocksAction H Y)

variable [Fintype H]

noncomputable def wreathModelSpace (Y : DiagramsAt k n) :=
  ((Wreath H n ⧸ colorStabilizer H (slotColor Y)) ×
    Fin (Module.finrank ℂ ((ColorBasis d (slotColor Y) → ℂ) ⊗[ℂ] (ColorBasis (blockDegree Y) id → ℂ))))

noncomputable def wreathYoungRep (Y : DiagramsAt k n) :
    Representation ℂ (Wreath H n) (wreathModelSpace H d Y → ℂ) := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H (slotColor Y)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  exact cosetIndRep K (basedMatrix (stabilizerYoungModel H d R Y))

noncomputable def wreathYoungDegree (Y : DiagramsAt k n) : ℕ :=
  Module.finrank ℂ (wreathModelSpace H d Y → ℂ)

noncomputable def wreathYoungMatrix (Y : DiagramsAt k n) :
    Wreath H n →* Matrix.GeneralLinearGroup (Fin (wreathYoungDegree H d Y)) ℂ := by
  classical
  let _ := wreathFintype H n
  let _ : Finite (wreathModelSpace H d Y) := by unfold wreathModelSpace; infer_instance
  exact basedMatrix (wreathYoungRep H d R Y)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

noncomputable def characterPair {G : Type} [Group G] [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (∑ g, χ g * ψ g⁻¹) / Fintype.card G

theorem characterPair_comm {G : Type} [Group G] [Fintype G] (χ ψ : G → ℂ) :
    characterPair χ ψ = characterPair ψ χ := by
  unfold characterPair
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => χ g * ψ g⁻¹)]
  simp [mul_comm]

theorem characterPair_sum {G I : Type} [Group G] [Fintype G] [Fintype I] (χ : I → G → ℂ) (ψ : G → ℂ) :
    characterPair (fun g => ∑ i, χ i g) ψ = ∑ i, characterPair (χ i) ψ := by
  simp only [characterPair,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem hom_characterPair {G V W : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) = characterPair σ.character ρ.character := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  simpa only [characterPair,div_eq_inv_mul,Nat.card_eq_fintype_card] using
    (Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ).symm

theorem induced_characterPair {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (ρ : Representation ℂ G V) :
    characterPair (cosetIndRep K R).character ρ.character =
      characterPair (matrixRep R).character (Representation.character (ρ.comp K.subtype)) := by
  rw [show (cosetIndRep K R).character = induce K.subtype (matrixRep R).character from
    funext (induced_character_formula K R)]
  exact induction_reciprocity K.subtype (matrixRep R).character ρ.character
    (fun g x => by simpa using ρ.char_conj x g⁻¹)

theorem mackey_restriction_finrank {D G V : Type} [Group D] [Fintype D] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (i : D →* G) (K : Subgroup G)
    [MulAction D (G ⧸ K)] (act : ∀ a : D, ∀ x : G ⧸ K, a • x = i a • x)
    [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) i.range K)]
    [∀ x : G ⧸ K, Fintype (D ⧸ MulAction.stabilizer D x)]
    [∀ x : G ⧸ K, Fintype (MulAction.stabilizer D x)] {d : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (ρ : Representation ℂ D V) :
    Module.finrank ℂ (ρ.IntertwiningMap ((cosetIndRep K R).comp i)) =
      ∑ o : DoubleCoset.Quotient (G := G) i.range K,
        Module.finrank ℂ (Representation.IntertwiningMap (ρ.comp (MulAction.stabilizer D (restrictionCoset i K act o)).subtype)
          (matrixRep (R.comp (restrictionIsotropy i K act (restrictionCoset i K act o))))) := by
  classical
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,hom_characterPair]
  have he := funext (mackey_restriction_character i K act R)
  change characterPair (fun g => (cosetIndRep K R).character (i g)) _ = _
  rw [he,characterPair_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [hom_characterPair,induced_characterPair]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem finite_path {N : ℕ} (X : Fin (N+1) → Type)
    (R : ∀ j : Fin N, X j.castSucc → X j.succ → Prop)
    (x₀ : X 0) (next : ∀ j x, ∃ y, R j x y) :
    ∃ f : (j : Fin (N+1)) → X j, ∀ j, R j (f j.castSucc) (f j.succ) := by
  classical
  let f : ∀ j, X j := Fin.induction (motive := X) x₀ (fun j x => (next j x).choose)
  exact ⟨f,fun j => by simpa [f,Fin.induction_succ] using (next j (f j.castSucc)).choose_spec⟩

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

def ambientHom (i : ∀ n, G n →* G (n+1)) {m N : ℕ} (h : m ≤ N+1) :=
  (MulAction.toPermHom (G (N+1)) (Cosets (i N))).comp (embed i h)

theorem ambient_dimension (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (h : m ≤ N+1)
    (E : Fin m × G 1 ↪ Cosets (i N)) (hin : (chartHom E).range ≤ (ambientHom i h).range) :
    ∃ e : G m ≃* Wreath (G 1) m, ∀ x, chartHom E (e x) = ambientHom i h x := by
  let _ := wreathFintype (G 1) m
  have hh : Nat.card (Wreath (G 1) m) = Nat.card (G m) := by
    rw [wreath_card,Nat.card_eq_fintype_card (α := G m),tower_order h0 hi ht,tower_order h0 hi ht]
    simp
  obtain ⟨e,he⟩ := equal_ranges (chartHom E) (ambientHom i h) (chart_injective E)
    ((coset_faithful h0 hi ht N).comp (embed_injective hi h)) hin hh
  exact ⟨e.symm,fun x => (he (e.symm x)).symm.trans (congrArg (ambientHom i h) (e.apply_symm_apply x))⟩

omit [∀ n, Fintype (G n)] in
theorem ambient_next {m N : ℕ} (h : m+1 ≤ N+1) (x : G m) :
    ambientHom i h (i m x) = ambientHom i ((Nat.le_succ m).trans h) x := by
  apply congrArg (MulAction.toPermHom (G (N+1)) (Cosets (i N)))
  have hh := embed_comp (i := i) (Nat.le_succ m) h x
  simpa only [embed,Nat.leRecOn_succ',MonoidHom.comp_apply,MonoidHom.id_apply] using hh

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

omit [∀ n, Fintype (G n)] in
theorem in_blockOrbit {a N : ℕ} (h : a ≤ N) (c : (suppGraph (i N) r).ConnectedComponent) :
    c ∈ blockOrbit i h r c := by
  refine ⟨1,?_⟩
  change blockHom i h r 1 c = c
  simp

theorem pure_lifts (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N)
    (hc : ∀ c : (suppGraph (i N) r).ConnectedComponent, Nat.card c.supp = r)
    (c₀ : (suppGraph (i N) r).ConnectedComponent)
    (home : ∀ a : G 1, a ≠ 1 → ∀ x : Cosets (i N), firstMap i N a • x ≠ x ↔ x ∈ c₀.supp)
    (cards : ∀ a (ha : a ≤ N), Nat.card (blockOrbit i ha r c₀) = a+1)
    {c d : (suppGraph (i N) r).ConnectedComponent}
    (hcin : c ∈ blockOrbit i h r c₀) (hdin : d ∈ blockOrbit i h r c₀) (hcd : c ≠ d) :
    ∃ g : G (m+1), g*g = 1 ∧ blockHom i h r g c = d ∧ blockHom i h r g d = c ∧
      ∀ x : Cosets (i N), (suppGraph (i N) r).connectedComponentMk x ≠ c →
        (suppGraph (i N) r).connectedComponentMk x ≠ d → embed i (Nat.succ_le_succ h) g • x = x := by
  classical
  let S := suppGraph (i N) r
  let j := embed i (Nat.succ_le_succ (hm.trans h))
  let J := blockOrbit i (hm.trans h) r c₀
  have ha : c₀ ∈ J := in_blockOrbit _ _
  have hJ : J.ncard = 2 := cards 1 _
  obtain ⟨b,hb,hbne⟩ : ∃ b ∈ J, b ≠ c₀ := by
    by_contra! hh
    have eq : J = {c₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨ha,hh⟩
    simp [eq] at hJ
  obtain ⟨u,huc,hub,huoff⟩ := lifts_all_pairs hi ht (by decide : 1 ≤ 1) (hm.trans h)
    hc c₀ cards ha hb hbne.symm
  let _ : MulAction (G 2) (Cosets (i N)) := MulAction.compHom _ j
  let _ : MulAction (G 2) S.ConnectedComponent := MulAction.compHom _ (blockHom i (hm.trans h) r)
  have he (k : G 2) (x : Cosets (i N)) : S.connectedComponentMk (k • x) = k • S.connectedComponentMk x := rfl
  have hf (a : G 1) (ha : a ≠ 1) (x : Cosets (i N)) :
      firstMap i 1 a • x ≠ x ↔ S.connectedComponentMk x = c₀ := by
    change embed i (Nat.succ_le_succ (hm.trans h)) (firstMap i 1 a) • x ≠ x ↔ _
    rw [embed_first (hm.trans h)]
    exact home _ ha _
  have hall (a : G 1) (z : S.ConnectedComponent) : firstMap i 1 a • z = z := by
    obtain ⟨x,hx⟩ := z.exists_rep
    change S.connectedComponentMk x = z at hx
    rw [← hx,← he]
    by_cases hfix : firstMap i 1 a • x = x
    · rw [hfix]
    have hne : a ≠ 1 := fun hh => hfix (by simp [hh])
    have hmove : firstMap i 1 a • (firstMap i 1 a • x) ≠ firstMap i 1 a • x :=
      (MulAction.injective _).ne hfix
    exact ((hf _ hne _).mp hmove).trans ((hf _ hne _).mp hfix).symm
  obtain ⟨x₀,hx₀⟩ := c₀.exists_rep
  obtain ⟨v,hv,hsquare⟩ := straighten_swap S.connectedComponentMk he (firstMap i 1)
    hbne.symm x₀ hx₀ hf hall u ⟨huc,hub,huoff⟩ (by simp [tower_order h0 hi ht]; ring)
  have hvv : v*v = 1 := by
    apply embed_injective hi (Nat.succ_le_succ (hm.trans h))
    apply coset_faithful h0 hi ht N
    apply Equiv.ext
    intro x
    simp only [map_mul,map_one,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    exact hsquare x
  let I := blockOrbit i h r c₀
  have sub : J ⊆ I := orbit_mono hm h c₀
  obtain ⟨p,hp,hpa,hpb⟩ := move_two (sub ha) (sub hb) hcin hdin hbne.symm hcd
  obtain ⟨_,⟨t,rfl⟩,ht'⟩ := tower_full_on c₀ cards m h p hp
  let k := embed i (Nat.succ_le_succ h)
  let w := embed i (Nat.succ_le_succ hm) v
  let _ : MulAction (G (N+1)) S.ConnectedComponent := MulAction.compHom _ (onBlocks (i N) r)
  have hs : SupportedSwap S.connectedComponentMk (j v) c₀ b := ⟨hv.1,hv.2.1,hv.2.2⟩
  have H := conj_supported (pr := S.connectedComponentMk) (fun _ _ => rfl) hs (k t)
  have hkc : k t • c₀ = c := (ht' _ (sub ha)).trans hpa
  have hkd : k t • b = d := (ht' _ (sub hb)).trans hpb
  rw [hkc,hkd] at H
  have hw : w*w = 1 := by simp only [w,← map_mul,hvv,map_one]
  have hsq : (t*w*t⁻¹)*(t*w*t⁻¹) = 1 := calc
    _ = t*(w*w)*t⁻¹ := by group
    _ = 1 := by simp [hw]
  refine ⟨t*w*t⁻¹,hsq,?_⟩
  change SupportedSwap S.connectedComponentMk (k _) c d
  simpa only [map_mul,map_inv,k,w,embed_comp,j] using H

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

theorem finite_youngShapes (n : ℕ) : Finite (YoungShapes n) := by
  let _ := finite_characters (Equiv.Perm (Fin n))
  exact Finite.of_injective _ (youngCharacter_injective n)

theorem finite_previousShapes (n : ℕ) (Z : YoungDiagram) : Finite (PreviousShape n Z) := by
  let _ := finite_youngShapes n
  let f (Y : PreviousShape n Z) : YoungShapes n := ⟨Y.val,Y.property.2⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : YoungShapes n => z.val) h))

theorem trace_on_functions {I : Type} [Fintype I] [DecidableEq I] (L : Module.End ℂ (I → ℂ)) :
    LinearMap.trace ℂ _ L = ∑ t : I, L (Pi.single t 1) t := by
  classical
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ I)]
  simp [Matrix.trace]

theorem young_character_restrict {n : ℕ} (Z : YoungShapes (n+1)) [Fintype (PreviousShape n Z.val)]
    (g : Equiv.Perm (Fin n)) :
    (youngCharacter Z).val (permIncl n g) =
      ∑ Y : PreviousShape n Z.val, (youngCharacter (⟨Y.val,Y.property.2⟩ : YoungShapes n)).val g := by
  classical
  let _ := shapeTableaux_finite (n+1) Z.val
  let _ := Fintype.ofFinite (ShapeTableaux (n+1) Z.val)
  let _ (Y : PreviousShape n Z.val) := shapeTableaux_finite n Y.val
  let _ (Y : PreviousShape n Z.val) := Fintype.ofFinite (ShapeTableaux n Y.val)
  let e := cornerBranchEquiv Z.val Z.property
  have he (Y : PreviousShape n Z.val) (T : ShapeTableaux n Y.val) :
      Pi.single (e.symm ⟨Y,T⟩) (1 : ℂ) ∘ addLastCorner Z.val Z.property Y = Pi.single T 1 := by
    funext U
    have hh : e.symm ⟨Y,U⟩ = e.symm ⟨Y,T⟩ ↔ U = T := by simp
    by_cases h : U = T
    · subst U; simp [addLastCorner,e]
    · change (Pi.single (e.symm ⟨Y,T⟩) 1 : ShapeTableaux (n+1) Z.val → ℂ) (e.symm ⟨Y,U⟩) =
        (Pi.single T 1 : ShapeTableaux n Y.val → ℂ) U
      rw [Pi.single_eq_of_ne (fun he => h (hh.mp he)),Pi.single_eq_of_ne h]
  change LinearMap.trace ℂ _ _ = ∑ Y : PreviousShape n Z.val, LinearMap.trace ℂ _ _
  rw [trace_on_functions]
  let F (t : ShapeTableaux (n+1) Z.val) := youngRep _ Z.val (permIncl n g) (Pi.single t 1) t
  change (∑ t, F t) = _
  refine (Equiv.sum_comp e.symm F).symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro Y _
  rw [trace_on_functions]
  apply Finset.sum_congr rfl
  intro T _
  have hh := congrFun (youngRep_corner Z.val Z.property Y g (Pi.single (e.symm ⟨Y,T⟩) 1)) T
  rw [he] at hh
  exact hh

/-- Young's branching rule for the natural inclusions of the symmetric groups. -/
theorem symmetric_branching {n : ℕ} (Y : YoungShapes n) (Z : YoungShapes (n+1)) :
    branching (permIncl n) (youngCharacter Y) (youngCharacter Z) =
      if Y.val ≤ Z.val then 1 else 0 := by
  classical
  let _ := finite_previousShapes n Z.val
  let _ := Fintype.ofFinite (PreviousShape n Z.val)
  unfold branching
  simp_rw [char_inverse,young_character_restrict,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (A : PreviousShape n Z.val) :
      (∑ g, (youngCharacter Y).val g⁻¹ *
        (youngCharacter (⟨A.val,A.property.2⟩ : YoungShapes n)).val g) =
      if A.val = Y.val then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
    let χ := youngCharacter (⟨A.val,A.property.2⟩ : YoungShapes n)
    calc
      _ = ∑ g, χ.val g * (youngCharacter Y).val g⁻¹ := Finset.sum_congr rfl (fun g _ => mul_comm _ _)
      _ = _ := ?_
    rw [character_orthogonal_sum]
    congr 1
    exact propext ((youngCharacter_injective n).eq_iff.trans Subtype.ext_iff)
  simp_rw [hi]
  by_cases h : Y.val ≤ Z.val
  · let A : PreviousShape n Z.val := ⟨Y.val,h,Y.property⟩
    rw [Finset.sum_eq_single A,if_pos rfl,if_pos h,div_self (by exact_mod_cast Fintype.card_ne_zero)]
    · intro B _ hn
      exact if_neg (fun he => hn (Subtype.ext he))
    · simp
  · have hn (A : PreviousShape n Z.val) : A.val ≠ Y.val := fun he => h (he ▸ A.property.1)
    simp [hn,h]

end Gaetz

namespace Gaetz

variable {N G Q V : Type} [Group N] [Fintype N] [Group G] [Fintype G] [Group Q] [Fintype Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (i : N →* G) (π : G →* Q) (t : Q → G) (e : Q × N ≃ G)
    (he : ∀ q a, e (q,a) = t q * i a) (hq : ∀ q a, π (e (q,a)) = q)
    (ρ : Representation ℂ G V) [Representation.IsIrreducible (ρ.comp i)]

include he hq in
/-- Tensoring quotient characters by an extension of a kernel irreducible preserves the pairing. -/
theorem tensor_inflate_pair (f g : Q → ℂ) :
    characterPair (fun a => ρ.character a * f (π a)) (fun a => ρ.character a * g (π a)) =
      characterPair f g := by
  classical
  have hc : Fintype.card G = Fintype.card Q * Fintype.card N :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
  let val (a : G) := (ρ.character a * f (π a)) * (ρ.character a⁻¹ * g (π a⁻¹))
  have hs (q : Q) : ∑ a, val (e (q,a)) = (Fintype.card N : ℂ) * (f q * g q⁻¹) := by
    calc
      _ = ∑ a : N, (ρ.character (t q * i a)⁻¹ * ρ.character (t q * i a)) * (f q * g q⁻¹) := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [val]
        rw [map_inv,hq,he]
        ring
      _ = _ := by rw [← Finset.sum_mul,irreducible_coset_orthogonality]
  change (∑ a, val a) / _ = _
  rw [← Equiv.sum_comp e val,Fintype.sum_prod_type,hc,Nat.cast_mul]
  simp only [hs,← Finset.mul_sum,characterPair]
  field_simp

include he hq in
theorem tensor_inflate_hom {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (σ : Representation ℂ Q W) (τ : Representation ℂ Q U) :
    Module.finrank ℂ ((ρ.tprod (σ.comp π)).IntertwiningMap (ρ.tprod (τ.comp π))) =
      Module.finrank ℂ (σ.IntertwiningMap τ) := by
  apply Nat.cast_injective (R := ℂ)
  rw [hom_characterPair,hom_characterPair,Representation.char_tensor,Representation.char_tensor]
  exact tensor_inflate_pair i π t e he hq ρ τ.character σ.character

end Gaetz

namespace Gaetz

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

noncomputable def cosetIntersection (L K : Subgroup G) (x : G ⧸ K) :=
  MulAction.stabilizer L x

noncomputable def intersectionToRight (L K : Subgroup G) (x : G ⧸ K) :
    cosetIntersection L K x →* K :=
  restrictionIsotropy L.subtype K (fun _ _ => rfl) x

omit [Fintype G] in
theorem intersectionToRight_val (L K : Subgroup G) (x : G ⧸ K) (a : cosetIntersection L K x) :
    (intersectionToRight L K x a).val = x.out⁻¹ * a.val.val * x.out :=
  restrictionIsotropy_apply _ _ _ _ _

noncomputable def cosetSummand (L K : Subgroup G) [Fintype L] [Fintype K]
    {l k : ℕ} (R : L →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) :=
  Module.finrank ℂ (Representation.IntertwiningMap ((matrixRep R).comp (cosetIntersection L K x).subtype)
    (matrixRep (S.comp (intersectionToRight L K x))))

theorem induced_pair_mackey (L K : Subgroup G) [Fintype L] [Fintype K]
    [Fintype (G ⧸ L)] [Fintype (G ⧸ K)] [Fintype (DoubleCoset.Quotient (G := G) L.subtype.range K)]
    {l k : ℕ} (R : L →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) :
    characterPair (cosetIndRep L R).character (cosetIndRep K S).character =
      (∑ o, cosetSummand L K R S (restrictionCoset L.subtype K (fun _ _ => rfl) o) : ℕ) := by
  classical
  let _ (x : G ⧸ K) := Fintype.ofFinite (L ⧸ MulAction.stabilizer L x)
  let _ (x : G ⧸ K) := Fintype.ofFinite (MulAction.stabilizer L x)
  rw [induced_characterPair,characterPair_comm,← hom_characterPair,
    mackey_restriction_finrank L.subtype K (fun _ _ => rfl)]
  rfl

theorem cosetSummand_identity (K : Subgroup G) [Fintype K] {l k : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) (hx : x.out ∈ K) :
    cosetSummand K K R S x = Module.finrank ℂ ((matrixRep R).IntertwiningMap (matrixRep S)) := by
  classical
  let J := cosetIntersection K K x
  let _ := Fintype.ofFinite J
  have hall (a : K) : a ∈ J := (coset_stabilizer_mem K.subtype K (fun _ _ => rfl) x a).mpr
    (K.mul_mem (K.mul_mem (K.inv_mem hx) a.property) hx)
  let e : J ≃ K := ⟨Subtype.val,fun a => ⟨a,hall a⟩,fun _ => rfl,fun _ => rfl⟩
  let s : K := ⟨x.out,hx⟩
  have he (a : J) : intersectionToRight K K x a = s⁻¹ * (e a) * s :=
    Subtype.ext (intersectionToRight_val _ _ _ _)
  apply Nat.cast_injective (R := ℂ)
  unfold cosetSummand
  rw [hom_characterPair,hom_characterPair]
  unfold characterPair
  rw [Fintype.card_congr e,← e.sum_comp (fun a => (matrixRep S).character a * (matrixRep R).character a⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (matrixRep S).character (intersectionToRight K K x a) * (matrixRep R).character (e a)⁻¹ = _
  rw [he]
  simpa only [inv_inv] using congrArg (fun z => z * (matrixRep R).character (e a)⁻¹)
    ((matrixRep S).char_conj (e a) s⁻¹)

theorem induced_pair_same (K : Subgroup G) [Fintype K] [Fintype (G ⧸ K)] {l k : ℕ}
    (R : K →* Matrix.GeneralLinearGroup (Fin l) ℂ) (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ)
    (hoff : ∀ x : G ⧸ K, x.out ∉ K → cosetSummand K K R S x = 0) :
    characterPair (cosetIndRep K R).character (cosetIndRep K S).character =
      characterPair (matrixRep R).character (matrixRep S).character := by
  classical
  let _ : Fintype (DoubleCoset.Quotient (G := G) K.subtype.range K) := Fintype.ofFinite (Quotient _)
  let o₀ := DoubleCoset.mk K.subtype.range K 1
  let q := restrictionCoset K.subtype K (fun _ _ => rfl)
  have he (o) : (q o).out ∈ K ↔ o₀ = o := by
    conv_rhs => rhs; rw [← restrictionCoset_rep K.subtype K (fun _ _ => rfl) o]
    change _ ↔ DoubleCoset.mk _ _ 1 = DoubleCoset.mk _ _ _
    rw [DoubleCoset.eq]
    constructor
    · intro h
      exact ⟨1,K.subtype.range.one_mem,_,h,by simp [q]⟩
    · rintro ⟨_,⟨a,rfl⟩,b,hb,h⟩
      rw [h]
      simpa using K.mul_mem a.property hb
  rw [induced_pair_mackey,Finset.sum_eq_single o₀,cosetSummand_identity K R S _ ((he o₀).mpr rfl),
    hom_characterPair,characterPair_comm]
  · intro o _ ho
    exact hoff _ (fun h => ho ((he o).mp h).symm)
  · exact fun h => False.elim (h (Finset.mem_univ _))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem finite_from_positive (h0 : Fintype.card (G 0) = 1) {m N : ℕ} (hm : m ≤ N)
    (E : (j : Fin (N+1)) → G (j.val+1) ≃* Wreath (G 1) (j.val+1))
    (he : ∀ (j : Fin N) x, E j.succ (i (j.val+1) x) = stdIncl (G 1) (j.val+1) (E j.castSucc x)) :
    ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) x, f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x) := by
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h0
  let _ : Subsingleton (G 0) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  let _ : Subsingleton (Wreath (G 1) 0) := ⟨fun a b => SemidirectProduct.ext
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let e₀ : G 0 ≃* Wreath (G 1) 0 := MulEquiv.ofBijective (1 : G 0 →* Wreath (G 1) 0)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  let f : (j : Fin (m+1)) → G j ≃* Wreath (G 1) j :=
    Fin.cases e₀ (fun j => E ⟨j.val, by omega⟩)
  refine ⟨f,fun j => ?_⟩
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x
      obtain rfl : x = 1 := (hz x).trans (hz 1).symm
      exact ((congrArg (f _) ((i 0).map_one)).trans (f _).map_one).trans
        (((congrArg (stdIncl (G 1) 0) (f _).map_one).trans (stdIncl _ 0).map_one).symm)
    · intro x
      exact he ⟨k.val, by omega⟩ x

theorem finite_from_positive_charts (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) {m N : ℕ} (hm : m ≤ N)
    (E : (j : Fin (N+1)) → Fin (j.val+1) × G 1 ↪ Cosets (i N))
    (hin : ∀ j, (chartHom (E j)).range ≤ (ambientHom i (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))).range)
    (he : ∀ (j : Fin N) (k : Fin (j.val+1)) a, E j.succ (k.castSucc,a) = E j.castSucc (k,a)) :
    ∃ f : (n : Fin (m+1)) → G n ≃* Wreath (G 1) n,
      ∀ (n : Fin m) x, f n.succ (i n x) = stdIncl (G 1) n (f n.castSucc x) := by
  choose f hf using fun j => ambient_dimension h0 hi ht _ (E j) (hin j)
  apply finite_from_positive h0 hm f
  intro j x
  apply chart_injective (E j.succ)
  exact (hf j.succ _).trans ((ambient_next _ x).trans ((hf j.castSucc x).symm.trans
    (chart_extends (E j.castSucc) (E j.succ) (he j) _).symm))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open Equiv

theorem swap_growth {X : Type} [Fintype X] [DecidableEq X] (p : Perm X) {a b : X} (hab : a ≠ b)
    (ha : p a = a) : p.support.card < (swap a b * p).support.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    rw [Perm.mem_support] at hx ⊢
    change swap a b (p x) ≠ x
    have hxa : x ≠ a := fun e => hx (e ▸ ha)
    have hpa : p x ≠ a := fun e => hxa (p.injective (e.trans ha.symm))
    by_cases hpb : p x = b
    · simpa only [hpb,swap_apply_right] using hxa.symm
    · simpa only [swap_apply_of_ne_of_ne hpa hpb] using hx
  · intro h
    have hin : a ∈ (swap a b * p).support := by simp [Perm.mem_support,Perm.mul_apply,ha,hab.symm]
    exact (Perm.notMem_support.mpr ha) (h ▸ hin)

/-- An action of a symmetric group preserving numbers of moved points has a
single active set of the natural size whenever there are at least two letters. -/
theorem symmetric_active {A X : Type} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
    (ρ : Perm A →* Perm X) (hc : ∀ p, (ρ p).support.card = p.support.card)
    (hA : 2 ≤ Fintype.card A) :
    Nat.card {x : X // ∃ g, ρ g x ≠ x} = Fintype.card A := by
  classical
  let e := Fintype.equivFin A
  let s := e.symm.permCongr (finRotate (Fintype.card A))
  have hs : s.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply Perm.mem_support.mpr
    intro hh
    have hn : e x ∈ (finRotate (Fintype.card A)).support := by
      rw [support_finRotate_of_le hA]; exact Finset.mem_univ _
    apply (Perm.mem_support.mp hn)
    simpa [s] using congrArg e hh
  let D := (ρ s).support
  have hd : D.card = Fintype.card A := (hc s).trans (by rw [hs,Finset.card_univ])
  have swapfix (a b : A) (hab : a ≠ b) (x : X) (hx : x ∉ D) : ρ (swap a b) x = x := by
    have h2 := (hc (swap a b)).trans (Perm.card_support_swap hab)
    obtain ⟨y,z,hyz,hy⟩ := Perm.card_support_eq_two.mp h2
    have bound : (ρ (swap a b) * ρ s).support.card ≤ D.card := by
      rw [← map_mul,hc,hd]; exact Finset.card_le_univ _
    have hnot (u v : X) (hne : u ≠ v) (hp : ρ (swap a b) = swap u v) : u ∈ D := by
      by_contra hu
      exact (not_lt_of_ge bound) (hp ▸ swap_growth (ρ s) hne (Perm.notMem_support.mp hu))
    rw [hy,swap_apply_of_ne_of_ne]
    · exact fun he => hx (he ▸ hnot _ _ hyz hy)
    · exact fun he => hx (he ▸ hnot _ _ hyz.symm (hy.trans (swap_comm _ _)))
  have hfix (g : Perm A) (x : X) (hx : x ∉ D) : ρ g x = x := by
    induction g using Perm.swap_induction_on with
    | one => simp
    | swap_mul p a b hab ih => rw [map_mul,Perm.mul_apply,ih,swapfix _ _ hab _ hx]
  have hset : {x : X | ∃ g, ρ g x ≠ x} = (D : Set X) := by
    ext x
    exact ⟨fun ⟨g,hg⟩ => by by_contra hn; exact hg (hfix _ _ hn),
      fun hx => ⟨s,Perm.mem_support.mp hx⟩⟩
  change Nat.card ({x : X | ∃ g, ρ g x ≠ x} : Set X) = _
  rw [hset]
  exact (Set.ncard_coe_finset D).trans hd

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)}

def active {N a : ℕ} (i : ∀ n, G n →* G (n+1)) (h : a ≤ N+1) : Set (Cosets (i N)) :=
  {x | ∃ g : G a, ambientHom i h g x ≠ x}

theorem count_active (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) {m N : ℕ} (hle : m ≤ N) (hm : 1 ≤ m) :
    Nat.card (active i (Nat.succ_le_succ hle)) = m+1 := by
  classical
  let A := Cosets (i m)
  let X := Cosets (i N)
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card A = m+1 := by simpa [A,Nat.card_eq_fintype_card] using index_eq hi ht m
  let p := MulAction.toPermHom (G (m+1)) A
  have hbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨coset_faithful h0 hi ht m,by simp [tower_order h0 hi ht,Fintype.card_perm,hcard]⟩
  let e := MulEquiv.ofBijective p hbij
  let j := ambientHom i (Nat.succ_le_succ hle)
  let ρ := j.comp e.symm.toMonoidHom
  have hs {P : Type} [Fintype P] [DecidableEq P] (σ : Perm P) :
      σ.support.card = Nat.card {x : P // σ x ≠ x} := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Perm.support]
  have hc (g : Perm A) : (ρ g).support.card = g.support.card := by
    rw [hs,hs]
    change Nat.card {x : X // embed i (Nat.succ_le_succ hle) (e.symm g) • x ≠ x} = _
    rw [card_support,embed_moved hi ht hle,← card_support]
    have he : p (e.symm g) = g := e.apply_symm_apply _
    change Nat.card {x : A // p (e.symm g) x ≠ x} = Nat.card {x : A // g x ≠ x}
    rw [he]
  have h := symmetric_active ρ hc (by omega)
  have heq : {x : X | ∃ g, ρ g x ≠ x} = active i (Nat.succ_le_succ hle) := by
    ext x
    exact ⟨fun ⟨g,hg⟩ => ⟨e.symm g,hg⟩,fun ⟨g,hg⟩ => ⟨e g,by simpa [ρ,j] using hg⟩⟩
  change Nat.card ({x : X | ∃ g, ρ g x ≠ x} : Set X) = _ at h
  rw [heq,hcard] at h
  exact h

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem finite_diagramsAt (k n : ℕ) : Finite (DiagramsAt k n) := by
  let _ (m : Fin (n+1)) := finite_youngShapes m.val
  let f (Y : DiagramsAt k n) (j : Fin k) : Σ m : Fin (n+1), YoungShapes m.val :=
    ⟨⟨(Y.val j).cells.card,by
      have hh := Finset.single_le_sum (f := fun l => (Y.val l).cells.card) (fun l _ => Nat.zero_le _)
        (Finset.mem_univ j)
      rw [Y.property] at hh
      omega⟩,Y.val j,rfl⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun j =>
    congrArg (fun z : Σ m : Fin (n+1), YoungShapes m.val => z.2.val) (congrFun h j)))

theorem enumerate_base_models (H : Type) [Group H] [Fintype H] :
    ∃ (k : ℕ) (χ : Fin k ≃ IrreducibleCharacter H) (d : Fin k → ℕ)
      (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ), (∀ j, 0 < d j) ∧
      (∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) ∧
      ∑ j, (d j)^2 = Fintype.card H := by
  classical
  let _ := finite_characters H
  let _ := Fintype.ofFinite (IrreducibleCharacter H)
  let χ := (Fintype.equivFin (IrreducibleCharacter H)).symm
  choose d R hR using fun j => (χ j).property.1
  have hd (j) : d j = charDegree (χ j) := by
    have hh := hR j 1
    rw [charDegree_one] at hh
    simpa using hh.symm
  refine ⟨_,χ,d,R,fun j => (hd j).symm ▸ charDegree_pos _,hR,?_⟩
  simp only [hd]
  exact (χ.sum_comp (fun c => charDegree c ^ 2)).trans sum_degree_squares

theorem models_complete_of_square_sum {G I : Type} [Group G] [Fintype G] [Fintype I] (b : I → ℕ)
    (R : ∀ j, G →* Matrix.GeneralLinearGroup (Fin (b j)) ℂ)
    (hir : ∀ j, (matrixRep (R j)).IsIrreducible)
    (hsep : ∀ j l, Nonempty ((matrixRep (R j)).Equiv (matrixRep (R l))) → j = l)
    (hs : ∑ j, b j ^ 2 = Fintype.card G)
    {a : ℕ} (σ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (hσ : (matrixRep σ).IsIrreducible) :
    ∃ j, Nonempty ((matrixRep (R j)).Equiv (matrixRep σ)) := by
  classical
  let F (j : I) := @packIrrep _ _ _ _ _ _ _ (matrixRep (R j)) (hir j)
  have he (j) : charDegree (F j) = b j := by
    have hh := charDegree_one (F j)
    change (matrixRep (R j)).character 1 = _ at hh
    simpa using hh.symm
  have hi : Function.Injective F := by
    intro j l h
    let _ := hir j
    let _ := hir l
    exact hsep _ _ ((irrep_chars_iff _ _).mp (congrArg Subtype.val h))
  obtain ⟨j,hj⟩ := irreducibles_complete_of_degree_squares F hi (by simpa only [he] using hs) (packIrrep (matrixRep σ))
  let _ := hir j
  exact ⟨j,(irrep_chars_iff _ _).mp (congrArg Subtype.val hj)⟩

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {C : Type} {n : ℕ}

noncomputable def colorGroupFactors (col : Fin n → C) :
    ColorPerms col × (Fin n → H) ≃ colorStabilizer H col := by
  let f (z : ColorPerms col × (Fin n → H)) := liftColorPerm col z.1 * baseToColor col z.2
  have hp (z) : colorBlockPerm col (f z) = z.1 := by
    change colorBlockPerm col (liftColorPerm col _ * baseToColor col _) = _
    rw [map_mul,colorBlockPerm_lift,show colorBlockPerm col (baseToColor col z.2) = 1 from rfl,mul_one]
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have eq := (hp a).symm.trans ((congrArg (colorBlockPerm col) he).trans (hp b))
    refine Prod.ext eq ?_
    change liftColorPerm col a.1 * baseToColor col a.2 = liftColorPerm col b.1 * baseToColor col b.2 at he
    rw [eq] at he
    exact congrArg (fun z : colorStabilizer H col => z.val.left) (mul_left_cancel he)
  · intro g
    let l : colorStabilizer H col := liftColorPerm col (colorBlockPerm col g)
    have hker : l⁻¹ * g ∈ (colorBlockPerm col).ker := by
      change colorBlockPerm col (l⁻¹ * g) = 1
      rw [map_mul,map_inv,colorBlockPerm_lift,inv_mul_cancel]
    rw [colorBlockPerm_ker] at hker
    obtain ⟨a,ha⟩ := hker
    exact ⟨(colorBlockPerm col g,a),by change l * baseToColor col a = g; rw [ha,mul_inv_cancel_left]⟩

theorem allBlocks_character {k : ℕ} (Y : DiagramsAt k n) (g : colorStabilizer H (slotColor Y)) :
    (allBlocksAction H Y).character g =
      ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val
        ((fiberSlots Y j).symm.permCongrHom (colorBlockPerm (slotColor Y) g j)) := by
  change (tensorColorRep _ _ _).character (fun _ => g) = _
  rw [tensorColor_character]
  apply Finset.prod_congr rfl
  intro j _
  let _ := shapeTableaux_finite (Y.val j).cells.card (Y.val j)
  exact based_trace (blockYoungAction H Y j) g

variable [Fintype H] {k : ℕ} (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
  (χ : Fin k → IrreducibleCharacter H)
  (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))

include hR in
theorem baseColor_simple (col : Fin n → Fin k) : (tensorColorRep d R col).IsIrreducible := by
  classical
  have hd (j : Fin k) : (charDegree (χ j) : ℂ) = d j := by simpa [← charDegree_one] using hR j 1
  have hn (j : Fin k) : NeZero (d j) := by
    have h : charDegree (χ j) = d j := by exact_mod_cast hd j
    exact ⟨h ▸ (charDegree_pos _).ne'⟩
  let _ : Nonempty (ColorBasis d col) := ⟨fun _ => 0⟩
  apply simple_of_end_one
  apply (norm_iff_end_one _).mp
  have he (g : Fin n → H) : (tensorColorRep d R col).character g = (tensorCharacter (χ ∘ col)).val g :=
    (tensorColor_character d R col g).trans (Finset.prod_congr rfl (fun j _ => (hR _ _).symm))
  simp_rw [he]
  exact (tensorCharacter (χ ∘ col)).property.2

end Gaetz

namespace Gaetz

open scoped Classical

variable {A G : Type} [Group A] [Group G] (i : A →* G) (K : Subgroup G)

noncomputable abbrev restrictionAction : MulAction A (G ⧸ K) := MulAction.compHom _ i

noncomputable def pullIntersection (x : G ⧸ K) : Subgroup A :=
  let _ := restrictionAction i K
  MulAction.stabilizer A x

theorem mem_pullIntersection (x : G ⧸ K) (a : A) :
    a ∈ pullIntersection i K x ↔ x.out⁻¹ * i a * x.out ∈ K := by
  let _ := restrictionAction i K
  exact coset_stabilizer_mem i K (fun _ _ => rfl) x a

noncomputable def pullRight (x : G ⧸ K) : pullIntersection i K x →* K :=
  let _ := restrictionAction i K
  restrictionIsotropy i K (fun _ _ => rfl) x

theorem pullRight_val (x : G ⧸ K) (a : pullIntersection i K x) :
    (pullRight i K x a).val = x.out⁻¹ * i a.val * x.out := by
  let _ := restrictionAction i K
  exact restrictionIsotropy_apply i K (fun _ _ => rfl) x a

noncomputable def pullSummand {l k : ℕ} (R : A →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (S : K →* Matrix.GeneralLinearGroup (Fin k) ℂ) (x : G ⧸ K) :=
  Module.finrank ℂ (Representation.IntertwiningMap ((matrixRep R).comp (pullIntersection i K x).subtype)
    (matrixRep (S.comp (pullRight i K x))))

noncomputable def pullCoset (o : DoubleCoset.Quotient (G := G) i.range K) : G ⧸ K :=
  let _ := restrictionAction i K
  restrictionCoset i K (fun _ _ => rfl) o

theorem pullCoset_rep (o : DoubleCoset.Quotient (G := G) i.range K) :
    DoubleCoset.mk i.range K (pullCoset i K o).out = o := by
  let _ := restrictionAction i K
  exact restrictionCoset_rep i K (fun _ _ => rfl) o

theorem restricted_induced_pair {D : Type} [Group D] [Fintype D] [Fintype G]
    (j : D →* G) (L : Subgroup D) [Fintype L] [Fintype (D ⧸ L)] [Fintype (G ⧸ K)]
    [Fintype (DoubleCoset.Quotient (G := G) (j.comp L.subtype).range K)] {a b : ℕ}
    (P : L →* Matrix.GeneralLinearGroup (Fin a) ℂ) (Q : K →* Matrix.GeneralLinearGroup (Fin b) ℂ) :
    characterPair (cosetIndRep L P).character (Representation.character ((cosetIndRep K Q).comp j)) =
      (∑ o, pullSummand (j.comp L.subtype) K P Q (pullCoset (j.comp L.subtype) K o) : ℕ) := by
  classical
  let f := j.comp L.subtype
  let _ := restrictionAction f K
  let _ (x : G ⧸ K) := Fintype.ofFinite (L ⧸ MulAction.stabilizer L x)
  let _ (x : G ⧸ K) := Fintype.ofFinite (MulAction.stabilizer L x)
  rw [induced_characterPair,characterPair_comm,← hom_characterPair]
  exact congrArg Nat.cast (mackey_restriction_finrank f K (fun _ _ => rfl) Q (matrixRep P))

theorem pullSummand_fixed [Fintype A] {a b : ℕ}
    (P : A →* Matrix.GeneralLinearGroup (Fin a) ℂ) (Q : K →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (x : G ⧸ K) (t : G) (ht : QuotientGroup.mk t = x)
    (f : A →* K) (hf : ∀ a, (f a).val = t⁻¹ * i a * t) :
    (pullSummand i K P Q x : ℂ) = characterPair ((matrixRep Q).character ∘ f) (matrixRep P).character := by
  classical
  let s : K := ⟨t⁻¹ * x.out,QuotientGroup.eq.mp (ht.trans (QuotientGroup.out_eq' x).symm)⟩
  have he : x.out = t * s.val := (mul_inv_cancel_left _ _).symm
  have hj (a : A) : x.out⁻¹ * i a * x.out = (s⁻¹ * f a * s).val := by
    change _ = s.val⁻¹ * (f a).val * s.val
    rw [he,hf]
    group
  let J := pullIntersection i K x
  let _ := Fintype.ofFinite J
  let e : J ≃ A := ⟨Subtype.val,fun a => ⟨a,(mem_pullIntersection i K x a).mpr
    ((hj a).symm ▸ (s⁻¹ * f a * s).property)⟩,fun _ => rfl,fun _ => rfl⟩
  unfold pullSummand
  rw [hom_characterPair]
  unfold characterPair
  rw [Fintype.card_congr e,← e.sum_comp (fun a => ((matrixRep Q).character ∘ f) a * (matrixRep P).character a⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (matrixRep Q).character (pullRight i K x a) * (matrixRep P).character (e a)⁻¹ = _
  rw [show pullRight i K x a = s⁻¹ * f (e a) * s from Subtype.ext ((pullRight_val _ _ _ _).trans (hj _))]
  simpa only [inv_inv,Function.comp_apply] using congrArg (fun z => z * (matrixRep P).character (e a)⁻¹)
    ((matrixRep Q).char_conj (f (e a)) s⁻¹)

theorem pullCoset_eq_of_fixed (t : G) (f : A →* K) (hf : ∀ a, (f a).val = t⁻¹ * i a * t) :
    pullCoset i K (DoubleCoset.mk i.range K t) = QuotientGroup.mk t := by
  let o := DoubleCoset.mk i.range K t
  let x := pullCoset i K o
  have hh : DoubleCoset.mk i.range K t = DoubleCoset.mk i.range K x.out := (pullCoset_rep i K o).symm
  rw [DoubleCoset.eq] at hh
  obtain ⟨_,⟨a,rfl⟩,b,hb,hx⟩ := hh
  change x = QuotientGroup.mk t
  rw [← QuotientGroup.out_eq' x,eq_comm,QuotientGroup.eq,hx]
  rw [← mul_assoc,← mul_assoc,← hf]
  exact K.mul_mem (f a).property hb

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem standard_of_two_le (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i r) (hr : 2 ≤ r) : StandardInitialSegments i := by
  classical
  intro m
  obtain ⟨n,hn,hc⟩ := high_components h0 hi ht hr (m+1)
  let N := n+1
  let S := suppGraph (i N) r
  let pr := S.connectedComponentMk
  obtain ⟨c₀,home'⟩ := first_block h0 hi ht hr hc
  have home (a : G 1) (ha : a ≠ 1) (x : Cosets (i N)) :
      firstMap i N a • x ≠ x ↔ x ∈ c₀.supp := by
    have hh := home' a ha x
    have he := embed_first (i := i) (Nat.zero_le N) a
    change embed i _ a = firstMap i N a at he
    rwa [he] at hh
  have cards := fun a (ha : a ≤ N) => tower_orbit_count h0 hi ht hr ha c₀ home
  let I (j : Fin (N+1)) := blockOrbit i (Nat.le_of_lt_succ j.isLt) r c₀
  let ρ (j : Fin (N+1)) := ambientHom i (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
  let T (j : Fin (N+1)) := {E : BlockChart (G 1) (Cosets (i N)) S.ConnectedComponent pr (j.val+1) (I j) //
    (chartHom E.coords).range ≤ (ρ j).range}
  have start : Nonempty (T 0) := by
    have hI : I 0 = {c₀} := by
      obtain ⟨c,hh⟩ := Set.ncard_eq_one.mp (cards 0 (Nat.zero_le N))
      have hin : c₀ ∈ I 0 := in_blockOrbit _ _
      change I 0 = {c} at hh
      rw [hh,Set.mem_singleton_iff] at hin
      rwa [hin]
    obtain ⟨x₀,hx⟩ := c₀.exists_rep
    obtain ⟨E,hE⟩ := first_chart (firstMap i N) pr c₀ (I 0) hI x₀ hx
      ((hc c₀).trans (by simpa using (tower_order h0 hi ht 1).symm)) home
    refine ⟨⟨E, fun z hz => ?_⟩⟩
    obtain ⟨a,ha⟩ := hE hz
    refine ⟨a,?_⟩
    change (MulAction.toPermHom _ _) (embed i _ a) = z
    have he := embed_first (i := i) (Nat.zero_le N) a
    exact (congrArg (MulAction.toPermHom (G (N+1)) (Cosets (i N))) he).trans ha
  have step (j : Fin N) (t : T j.castSucc) : ∃ t' : T j.succ,
      ∀ k a, t'.val.coords (k.castSucc,a) = t.val.coords (k,a) := by
    let b : Fin (j.val+1) := 0
    let c := (t.val.names b).val
    have sub : I j.castSucc ⊆ I j.succ := orbit_mono (Nat.le_succ j.val) j.isLt c₀
    have hcard : (I j.succ).ncard = (I j.castSucc).ncard + 1 := by
      change Nat.card (blockOrbit i _ r c₀) = Nat.card (blockOrbit i _ r c₀) + 1
      rw [cards,cards]; rfl
    obtain ⟨d,hd,hJ⟩ := one_more sub hcard
    have hcold : c ∈ I j.castSucc := (t.val.names b).property
    have hcd : c ≠ d := fun he => hd (he ▸ hcold)
    have hdin : d ∈ I j.succ := hJ ▸ Set.mem_insert _ _
    obtain ⟨g,hgg,hgc,hgd,hgo⟩ := pure_lifts h0 hi ht (by omega : 1 ≤ j.val+1) j.isLt
      hc c₀ home cards (sub hcold) hdin hcd
    let u := ρ j.succ g
    have hu (x : Cosets (i N)) : u (u x) = x := by
      change (ρ j.succ g * ρ j.succ g) x = x
      rw [← map_mul,hgg,map_one]; rfl
    have hupr (x : Cosets (i N)) : pr (u x) = Equiv.swap c d (pr x) := by
      by_cases h : pr x = c
      · change blockHom i j.isLt r g (pr x) = _
        rw [h,hgc,Equiv.swap_apply_left]
      by_cases h' : pr x = d
      · change blockHom i j.isLt r g (pr x) = _
        rw [h',hgd,Equiv.swap_apply_right]
      exact (congrArg pr (hgo x h h')).trans (Equiv.swap_apply_of_ne_of_ne h h').symm
    obtain ⟨E,he,hg⟩ := extend_chart t.val b d hd hJ u hu hupr hgo
    refine ⟨⟨E,chart_step (ρ j.succ) _ _ b he ?_ ⟨g,hg.symm⟩⟩,he⟩
    intro w hw
    obtain ⟨a,ha⟩ := t.property hw
    exact ⟨i _ a,(ambient_next _ a).trans ha⟩
  obtain ⟨p,hp⟩ := finite_path T (fun j t t' => ∀ k a, t'.val.coords (k.castSucc,a) = t.val.coords (k,a))
    start.some step
  exact finite_from_positive_charts h0 hi ht (by dsimp [N]; omega : m ≤ N)
    (fun j => (p j).val.coords) (fun j => (p j).property) hp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open Equiv

theorem on_subset_full {K X : Type} [Group K] [Finite K] [Finite X] (ρ : K →* Perm X)
    (hi : Function.Injective ρ) (U : Set X) (hc : Nat.card K = (Nat.card U).factorial)
    (hm : ∀ g x, ρ g x ≠ x → x ∈ U) (p : Perm X) (hp : ∀ x, p x ≠ x → x ∈ U) :
    p ∈ ρ.range := by
  classical
  let l := Perm.ofSubtype (p := fun x => x ∈ U)
  have extend (q : Perm X) (h : ∀ x, q x ≠ x → x ∈ U) : q ∈ l.range := by
    have mem (x : X) : q x ∈ U ↔ x ∈ U := by
      by_cases he : q x = x
      · rw [he]
      exact iff_of_true (h (q x) (q.injective.ne he)) (h _ he)
    exact ⟨q.subtypePerm mem,Perm.ofSubtype_subtypePerm mem h⟩
  have sub : ρ.range ≤ l.range := by rintro _ ⟨g,rfl⟩; exact extend _ (hm g)
  let _ := Fintype.ofFinite U
  have hc' : Nat.card ρ.range = Nat.card l.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,hc,
      ← Nat.card_congr (MonoidHom.ofInjective (f := l) Perm.ofSubtype_injective).toEquiv]
    simp [Fintype.card_perm,Nat.card_eq_fintype_card]
  rw [Subgroup.eq_of_le_of_card_ge sub hc'.ge]
  exact extend _ hp

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)}

theorem one_chart_range (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) {m N : ℕ} (h : m ≤ N+1) (U : Set (Cosets (i N)))
    (hU : Nat.card U = m) (hsub : active i h ⊆ U)
    (E : BlockChart (G 1) (Cosets (i N)) (Cosets (i N)) id m U) :
    (chartHom E.coords).range ≤ (ambientHom i h).range := by
  rintro _ ⟨w,rfl⟩
  apply on_subset_full (ambientHom i h)
    ((coset_faithful h0 hi ht N).comp (embed_injective hi h)) U
    (by simp [tower_order h0 hi ht, hU])
    (fun g x hx => hsub ⟨g,hx⟩)
  intro x hx
  by_contra hn
  apply hx
  apply chart_outside
  rintro ⟨⟨j,a⟩,rfl⟩
  apply hn
  change id (E.coords (j,a)) ∈ U
  rw [E.block]
  exact (E.names j).property

theorem standard_of_one (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (ht : IsDualTower i 1) : StandardInitialSegments i := by
  classical
  intro m
  let N := m+1
  let X := Cosets (i N)
  let hle (j : Fin (N+1)) := Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)
  let A (j : Fin (N+1)) := active i (hle j)
  let one : Fin (N+1) := ⟨1,by dsimp [N]; omega⟩
  have hA (j : Fin (N+1)) (h : 1 ≤ j.val) : Nat.card (A j) = j.val+1 :=
    count_active h0 hi ht (Nat.le_of_lt_succ j.isLt) h
  have hp := hA one (by rfl)
  obtain ⟨⟨x₀,hx₀⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (A one) by rw [hp]; omega)).1
  let I (j : Fin (N+1)) : Set X := if j.val = 0 then {x₀} else A j
  have cards (j : Fin (N+1)) : (I j).ncard = j.val+1 := by
    by_cases h : j.val = 0
    · simp only [I,if_pos h,Set.ncard_singleton,h]
    · simp only [I,if_neg h]
      exact hA j (by omega)
  have h1 : Fintype.card (G 1) = 1 := by simpa using tower_order h0 hi ht 1
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h1
  let _ : Subsingleton (G 1) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  have sub (j : Fin (N+1)) : A j ⊆ I j := by
    by_cases h : j.val = 0
    · obtain rfl : j = 0 := Fin.ext h
      rintro x ⟨g,hg⟩
      have hh : g = 1 := (hz g).trans (hz 1).symm
      exact False.elim (hg (hh ▸ Equiv.congr_fun (ambientHom i (hle 0)).map_one x))
    · simp only [I,if_neg h,Set.Subset.rfl]
  have nest (j : Fin N) : I j.castSucc ⊆ I j.succ := by
    by_cases h : j.val = 0
    · have h' : j.castSucc.val = 0 := h
      have h'' : j.succ = one := Fin.ext (by simp [one,h])
      rw [show I j.castSucc = {x₀} by simp only [I,if_pos h'],h'']
      change {x₀} ⊆ if (1 : ℕ) = 0 then {x₀} else A one
      rw [if_neg (by decide)]
      exact (Set.singleton_subset_iff.mpr hx₀ : ({x₀} : Set X) ⊆ A one)
    · have h' : j.castSucc.val ≠ 0 := h
      simp only [I,h',if_false,Fin.val_succ,Nat.succ_ne_zero]
      rintro x ⟨g,hg⟩
      exact ⟨i _ g, by rwa [ambient_next]⟩
  let T (j : Fin (N+1)) := BlockChart (G 1) X X id (j.val+1) (I j)
  have start : Nonempty (T 0) := by
    let e : Fin 1 ≃ I 0 := (Fintype.equivFinOfCardEq (show Fintype.card (I 0) = 1 by rw [← Nat.card_eq_fintype_card]; exact cards 0)).symm
    let E : Fin 1 × G 1 ↪ X := ⟨fun p => (e p.1).val,by
      intro a b h
      exact Prod.ext (e.injective (Subtype.ext h)) (Subsingleton.elim _ _)⟩
    exact ⟨⟨e,E,fun _ _ => rfl,fun x hx => ⟨(e.symm ⟨x,hx⟩,1),congrArg Subtype.val (e.apply_symm_apply _)⟩⟩⟩
  have step (j : Fin N) (t : T j.castSucc) : ∃ t' : T j.succ,
      ∀ k a, t'.coords (k.castSucc,a) = t.coords (k,a) := by
    obtain ⟨d,hd,hJ⟩ := one_more (nest j) (by rw [cards,cards]; rfl)
    let b : Fin (j.val+1) := 0
    let c := (t.names b).val
    obtain ⟨E,he,_⟩ := extend_chart t b d hd hJ (swap c d) (fun x => swap_apply_self _ _ _)
      (fun _ => rfl) (fun _ hc hd => swap_apply_of_ne_of_ne hc hd)
    exact ⟨E,he⟩
  obtain ⟨p,hp⟩ := finite_path T (fun j t t' => ∀ k a, t'.coords (k.castSucc,a) = t.coords (k,a)) start.some step
  exact finite_from_positive_charts h0 hi ht (Nat.le_succ m) (fun j => (p j).coords)
    (fun j => one_chart_range h0 hi ht (hle j) _ (cards j) (sub j) (p j)) hp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical TensorProduct

noncomputable def blockProductChar {k n : ℕ} (Y : DiagramsAt k n) (p : ColorPerms (slotColor Y)) : ℂ :=
  ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val
    ((fiberSlots Y j).symm.permCongrHom (p j))

theorem blockProductChar_pair {k n : ℕ} (Y : DiagramsAt k n) :
    characterPair (blockProductChar Y) (blockProductChar Y) = 1 := by
  classical
  let c (j : Fin k) : YoungShapes (Y.val j).cells.card := ⟨Y.val j,rfl⟩
  let E (j : Fin k) := (fiberSlots Y j).symm.permCongrHom
  have hh (j : Fin k) : (∑ p : Equiv.Perm {l // slotColor Y l = j},
      (youngCharacter (c j)).val (E j p) * (youngCharacter (c j)).val (E j p)⁻¹) =
      (Fintype.card (Equiv.Perm {l // slotColor Y l = j}) : ℂ) := by
    refine (Equiv.sum_comp (E j).toEquiv (fun q => (youngCharacter (c j)).val q * (youngCharacter (c j)).val q⁻¹)).trans ?_
    rw [character_orthogonal_sum,if_pos rfl,Fintype.card_congr (E j).symm.toEquiv]
  unfold characterPair
  apply (div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero)).mpr
  change (∑ p : ColorPerms (slotColor Y), (∏ j, (youngCharacter (c j)).val (E j (p j))) *
    ∏ j, (youngCharacter (c j)).val (E j (p j)⁻¹)) = _
  simp only [← Finset.prod_mul_distrib,map_inv]
  rw [← Fintype.prod_sum (fun j (a : Equiv.Perm {l // slotColor Y l = j}) =>
    (youngCharacter (c j)).val (E j a) * (youngCharacter (c j)).val (E j a)⁻¹)]
  simp only [hh,← Nat.cast_prod]
  congr 1
  exact Fintype.card_pi.symm

theorem stabilizerYoung_irreducible {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k → IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) : (stabilizerYoungModel H d R Y).IsIrreducible := by
  classical
  let col := slotColor Y
  let S := colorStabilizer H col
  let Q := ColorPerms col
  let _ := wreathFintype H n
  let _ := Fintype.ofFinite S
  let E : Representation ℂ S (ColorBasis d col → ℂ) :=
    Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp (colorExtension d R col)
  let i : (Fin n → H) →* S := baseToColor col
  let π : S →* Q := colorBlockPerm col
  let t : Q →* S := liftColorPerm col
  let e := colorGroupFactors (H := H) col
  let _ : Representation.IsIrreducible (E.comp i) := baseColor_simple d R χ hR col
  have he (q : Q) (a : Fin n → H) : e (q,a) = t q * i a := rfl
  have hq (q : Q) (a : Fin n → H) : π (e (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let M := stabilizerYoungModel H d R Y
  have hchar : M.character = fun g => E.character g * blockProductChar Y (π g) := by
    funext g
    change (E.tprod (allBlocksAction H Y)).character g = _
    rw [Representation.char_tensor,Pi.mul_apply,allBlocks_character]
    rfl
  have hf : Module.finrank ℂ (M.IntertwiningMap M) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,hchar,tensor_inflate_pair i π t e he hq E,blockProductChar_pair,Nat.cast_one]
  cases subsingleton_or_nontrivial ((ColorBasis d col → ℂ) ⊗[ℂ] (ColorBasis (blockDegree Y) id → ℂ)) with
  | inl hs =>
    have hzero : Subsingleton (M.IntertwiningMap M) :=
      ⟨fun _ _ => Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton] at hf
    contradiction
  | inr hn => exact simple_of_end_one M hf

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
variable {i : ∀ n, G n →* G (n+1)} {r : ℕ}

theorem standard_tower (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) : StandardInitialSegments i := by
  by_cases hh : r = 1
  · subst r; exact standard_of_one h0 hi ht
  · exact standard_of_two_le h0 hi ht (by omega)

theorem tower_classification (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) :
    Fintype.card (G 1) = r ∧ ∃ e : (n : ℕ) → G n ≃* Wreath (G 1) n,
      ∀ n x, e (n+1) (i n x) = stdIncl (G 1) n (e n x) :=
  ⟨by simpa using tower_order h0 hi ht 1,glue_wreath i (standard_tower h0 hi hr ht)⟩

theorem of_standard_branching (h0 : Fintype.card (G 0) = 1) (hi : ∀ n, Function.Injective (i n))
    (hr : 0 < r) (ht : IsDualTower i r) (hb : WreathBranching (G 1)) :
    HasYoungBranching i ∧ Fintype.card (G 1) = r ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) :=
  assemble h0 hi ht (standard_tower h0 hi hr ht) hb

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

variable {k n : ℕ}

noncomputable def diagramSizes (Y : DiagramsAt k n) (j : Fin k) := (Y.val j).cells.card

theorem colorIndex_eq_multinomial (H : Type) [Group H] [Fintype H] (Y : DiagramsAt k n) :
    Nat.card (Wreath H n ⧸ colorStabilizer H (slotColor Y)) =
      Nat.multinomial Finset.univ (diagramSizes Y) := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H (slotColor Y)
  let m := diagramSizes Y
  have hc (j : Fin k) : Fintype.card {i // slotColor Y i = j} = m j := by
    simpa [m,diagramSizes] using (Fintype.card_congr (fiberSlots Y j).symm)
  have hk : Nat.card K = (∏ j, (m j).factorial) * (Fintype.card H)^n := by
    rw [← Nat.card_congr (colorGroupFactors (H := H) (slotColor Y))]
    simp [Nat.card_eq_fintype_card,ColorPerms,Fintype.card_pi,Fintype.card_perm,hc]
  have hw := K.card_eq_card_quotient_mul_card_subgroup
  rw [hk,wreath_card] at hw
  have hm := Nat.multinomial_spec Finset.univ m
  rw [show ∑ j, m j = n from Y.property] at hm
  have hpos : 0 < (∏ j, (m j).factorial) * (Fintype.card H)^n := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    _ = (Fintype.card H)^n * n.factorial := hw.symm
    _ = _ := by rw [← hm]; ac_rfl

theorem blockDegree_eq_charDegree (Y : DiagramsAt k n) (j : Fin k) :
    blockDegree Y j = charDegree (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (diagramSizes Y j))) := by
  let _ := shapeTableaux_finite (diagramSizes Y j) (Y.val j)
  have h := charDegree_one (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (diagramSizes Y j)))
  change (youngRep _ _).character 1 = _ at h
  rw [Representation.char_one] at h
  exact_mod_cast h

theorem wreathYoungDegree_formula (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (Y : DiagramsAt k n) :
    wreathYoungDegree H d Y = Nat.multinomial Finset.univ (diagramSizes Y) *
      (∏ j, d j ^ diagramSizes Y j) * ∏ j, blockDegree Y j := by
  classical
  let _ := wreathFintype H n
  let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H (slotColor Y))
  have hd : (∏ i, d (slotColor Y i)) = ∏ j, d j ^ diagramSizes Y j := by
    rw [← (diagramSlots Y).prod_comp (fun i => d (slotColor Y i)),Fintype.prod_sigma]
    simp [slotColor,diagramSizes]
  unfold wreathYoungDegree wreathModelSpace
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,colorIndex_eq_multinomial,Module.finrank_tensorProduct]
  simp [Module.finrank_fintype_fun_eq_card,ColorBasis,Fintype.card_pi,hd,mul_assoc]

noncomputable def diagramsBySizes (k n : ℕ) :
    DiagramsAt k n ≃ Σ m : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin k)) n),
      (j : Fin k) → YoungShapes (m.val j) where
  toFun Y := ⟨⟨diagramSizes Y,Finset.mem_piAntidiag.mpr ⟨Y.property,fun _ _ => Finset.mem_univ _⟩⟩,fun j => ⟨Y.val j,rfl⟩⟩
  invFun z := ⟨fun j => (z.2 j).val,by
    simp only [(z.2 _).property]
    exact (Finset.mem_piAntidiag.mp z.1.property).1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m,hm⟩,t⟩
    apply Sigma.ext
    · exact Subtype.ext (funext fun j => (t j).property)
    · apply Function.hfunext rfl
      intro j l he
      obtain rfl : j = l := eq_of_heq he
      exact Subtype.heq_iff_coe_eq (by intro x; change (x.cells.card = (t j).val.cells.card) ↔ x.cells.card = m j; rw [(t j).property]) |>.mpr rfl

theorem youngDegree_square_sum (m : ℕ) [Fintype (YoungShapes m)] :
    ∑ t : YoungShapes m, charDegree (youngCharacter t) ^ 2 = m.factorial := by
  classical
  let _ := finite_characters (Equiv.Perm (Fin m))
  let _ := Fintype.ofFinite (IrreducibleCharacter (Equiv.Perm (Fin m)))
  change (∑ t, charDegree (youngCharacterEquiv m t) ^ 2) = _
  rw [(youngCharacterEquiv m).sum_comp (fun c => charDegree c ^ 2),sum_degree_squares,
    Fintype.card_perm,Fintype.card_fin]

theorem wreathYoungDegree_square_sum (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (hs : ∑ j, d j ^ 2 = Fintype.card H) (n : ℕ) [Fintype (DiagramsAt k n)] :
    ∑ Y : DiagramsAt k n, wreathYoungDegree H d Y ^ 2 = Nat.card (Wreath H n) := by
  classical
  let _ (m : ℕ) := finite_youngShapes m
  let _ (m : ℕ) := Fintype.ofFinite (YoungShapes m)
  let A := Finset.piAntidiag (Finset.univ : Finset (Fin k)) n
  let M (m : Fin k → ℕ) := Nat.multinomial Finset.univ m
  let D (m : Fin k → ℕ) := ∏ j, d j ^ m j
  let f (z : Σ m : ↥A, (j : Fin k) → YoungShapes (m.val j)) :=
    (M z.1.val * D z.1.val * ∏ j, charDegree (youngCharacter (z.2 j))) ^ 2
  have he (Y : DiagramsAt k n) : wreathYoungDegree H d Y ^ 2 = f (diagramsBySizes k n Y) := by
    rw [wreathYoungDegree_formula]
    simp only [blockDegree_eq_charDegree]
    rfl
  simp_rw [he]
  rw [(diagramsBySizes k n).sum_comp f,Fintype.sum_sigma,wreath_card,← hs,
    Finset.sum_pow_eq_sum_piAntidiag,Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro m _
  have hm := Nat.multinomial_spec Finset.univ m.val
  rw [(Finset.mem_piAntidiag.mp m.property).1] at hm
  have hD : D m.val ^ 2 = ∏ j, (d j ^ 2) ^ m.val j := by
    unfold D
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul,← pow_mul,mul_comm]
  change (∑ t : (j : Fin k) → YoungShapes (m.val j),
    (M m.val * D m.val * ∏ j, charDegree (youngCharacter (t j))) ^ 2) = _
  simp only [mul_pow,← Finset.prod_pow,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j (t : YoungShapes (m.val j)) => charDegree (youngCharacter t) ^ 2)]
  simp only [youngDegree_square_sum,hD,Nat.cast_id]
  rw [← hm]
  unfold M
  ring

theorem wreathYoungModels_complete (H : Type) [Group H] [Fintype H] (d : Fin k → ℕ)
    (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (hs : ∑ j, d j ^ 2 = Fintype.card H) (n : ℕ)
    (hir : ∀ Y : DiagramsAt k n, (matrixRep (wreathYoungMatrix H d R Y)).IsIrreducible)
    (hsep : ∀ Y Z : DiagramsAt k n, Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv
      (matrixRep (wreathYoungMatrix H d R Z))) → Y = Z)
    {a : ℕ} (σ : Wreath H n →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (hσ : (matrixRep σ).IsIrreducible) :
    ∃ Y : DiagramsAt k n, Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv (matrixRep σ)) := by
  classical
  let _ := wreathFintype H n
  let _ := finite_diagramsAt k n
  let _ := Fintype.ofFinite (DiagramsAt k n)
  exact models_complete_of_square_sum _ _ hir hsep ((wreathYoungDegree_square_sum H d hs n).trans
    Nat.card_eq_fintype_card) σ hσ

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

theorem relabeledYoung_congr {F : Type} {m : ℕ} (T : YoungShapes m) (a b : Fin m ≃ F)
    (p : Equiv.Perm F) : (youngCharacter T).val (a.symm.permCongr p) =
      (youngCharacter T).val (b.symm.permCongr p) := by
  let s := b.trans a.symm
  have he : a.symm.permCongr p = s * (b.symm.permCongr p) * s⁻¹ := by
    ext x
    simp [Equiv.permCongr_apply,Equiv.Perm.mul_apply,s]
  rw [he]
  obtain ⟨_,σ,_,hσ⟩ := unpackIrrep (youngCharacter T)
  rw [hσ]
  exact (matrixRep σ).char_conj _ _

theorem relabeledYoung_orthogonal {F : Type} [Fintype (Equiv.Perm F)] {m n : ℕ}
    (T : YoungShapes m) (U : YoungShapes n) (a : Fin m ≃ F) (b : Fin n ≃ F)
    (hne : T.val ≠ U.val) :
    ∑ p : Equiv.Perm F, (youngCharacter T).val (a.symm.permCongr p) *
      (youngCharacter U).val (b.symm.permCongr p⁻¹) = 0 := by
  obtain rfl : m = n := by simpa using Fintype.card_congr (a.trans b.symm)
  simp_rw [relabeledYoung_congr T a b]
  let e := b.symm.permCongrHom
  change (∑ p, (youngCharacter T).val (e p) * (youngCharacter U).val (e p⁻¹)) = _
  simp only [map_inv]
  refine (e.toEquiv.sum_comp (fun p => (youngCharacter T).val p * (youngCharacter U).val p⁻¹)).trans ?_
  rw [character_orthogonal_sum,if_neg (fun h => hne (congrArg Subtype.val (youngCharacter_injective _ h)))]

noncomputable def fiberProductChar {k n : ℕ} (Y : DiagramsAt k n) (c : Fin n → Fin k)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j}) (p : ColorPerms c) : ℂ :=
  ∏ j, (youngCharacter (⟨Y.val j,rfl⟩ : YoungShapes (Y.val j).cells.card)).val ((a j).symm.permCongr (p j))

theorem product_pair_zero {I : Type} [Fintype I] {F : I → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)] [t : Fintype ((i : I) → F i)]
    (a b : (i : I) → F i → ℂ) (j : I) (h : ∑ p, a j p * b j p⁻¹ = 0) :
    characterPair (fun x : (i : I) → F i => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) = 0 := by
  classical
  let t' : Fintype ((i : I) → F i) := Pi.instFintype
  obtain rfl : t = t' := Subsingleton.elim _ _
  unfold characterPair
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  simp only [← Finset.prod_mul_distrib,Pi.inv_apply]
  exact (Fintype.prod_sum (fun i p => a i p * b i p⁻¹)).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ j) h)

theorem fiberProductChar_orthogonal {k n : ℕ} (Y Z : DiagramsAt k n) (c : Fin n → Fin k)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j})
    (b : ∀ j, Fin (Z.val j).cells.card ≃ {i // c i = j})
    (hne : Y ≠ Z) : characterPair (fiberProductChar Y c a) (fiberProductChar Z c b) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, Y.val j ≠ Z.val j := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  let T (j : Fin k) : YoungShapes (Y.val j).cells.card := ⟨Y.val j,rfl⟩
  let U (j : Fin k) : YoungShapes (Z.val j).cells.card := ⟨Z.val j,rfl⟩
  let A (j : Fin k) (p : Equiv.Perm {l // c l = j}) := (youngCharacter (T j)).val ((a j).symm.permCongr p)
  let B (j : Fin k) (p : Equiv.Perm {l // c l = j}) := (youngCharacter (U j)).val ((b j).symm.permCongr p)
  exact product_pair_zero A B j (relabeledYoung_orthogonal (T j) (U j) (a j) (b j) hj)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem hom_zero_of_base_chars {N G V W : Type} [Group N] [Fintype N] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (i : N →* G) (P : Representation ℂ G V) (Q : Representation ℂ G W)
    (u v : IrreducibleCharacter N) (a b : ℂ)
    (hP : ∀ g, P.character (i g) = a * u.val g) (hQ : ∀ g, Q.character (i g) = b * v.val g)
    (hne : v ≠ u) : Module.finrank ℂ (P.IntertwiningMap Q) = 0 := by
  classical
  let A : Representation ℂ N V := P.comp i
  let B : Representation ℂ N W := Q.comp i
  have hh : Module.finrank ℂ (A.IntertwiningMap B) = 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,Nat.cast_zero,characterPair]
    change (∑ g, Q.character (i g) * P.character (i g⁻¹)) / _ = 0
    simp_rw [hQ,hP,show ∀ x y : ℂ, b*x*(a*y) = (a*b)*(x*y) by intros; ring,
      ← Finset.mul_sum,character_orthogonal_sum,if_neg hne]
    simp
  let _ := Module.finrank_zero_iff.mp hh
  let F (f : P.IntertwiningMap Q) : A.IntertwiningMap B :=
    ⟨f.toLinearMap,fun g => f.isIntertwining' (i g)⟩
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => Representation.IntertwiningMap.ext
    (congrArg (fun z : A.IntertwiningMap B => z.toLinearMap) (Subsingleton.elim (F f) (F g)))⟩

variable {H : Type} [Group H] {n k : ℕ}

theorem wreath_conjugate_base (s : Wreath H n) (a : Fin n → H) :
    s⁻¹ * SemidirectProduct.inl a * s =
      SemidirectProduct.inl ((wreathAction H n s.right⁻¹) (s.left⁻¹ * a * s.left)) := by
  rw [SemidirectProduct.inl_aut]
  conv_lhs => congr; congr; arg 1; rw [← SemidirectProduct.inl_left_mul_inr_right s]
  conv_lhs => rhs; rw [← SemidirectProduct.inl_left_mul_inr_right s]
  simp only [map_mul,map_inv]
  group

variable (c e : Fin n → Fin k)

noncomputable def baseToIntersection (x : Wreath H n ⧸ colorStabilizer H e) :
    (Fin n → H) →* cosetIntersection (colorStabilizer H c) (colorStabilizer H e) x :=
  (baseToColor c).codRestrict _ (fun a =>
    (coset_stabilizer_mem _ _ (fun _ _ => rfl) x _).mpr (by
      change x.out⁻¹ * SemidirectProduct.inl a * x.out ∈ _
      rw [wreath_conjugate_base]
      exact fun _ => rfl))

variable [Fintype H]

theorem color_pair_off (χ : Fin k ≃ IrreducibleCharacter H) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (u v : ℂ) (hP : ∀ a, (matrixRep P).character (baseToColor c a) = u * (tensorCharacter (χ ∘ c)).val a)
    (hQ : ∀ a, (matrixRep Q).character (baseToColor e a) = v * (tensorCharacter (χ ∘ e)).val a)
    (x : Wreath H n ⧸ colorStabilizer H e)
    (hne : e ∘ x.out.right.symm ≠ c) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (colorStabilizer H c)
    let _ := Fintype.ofFinite (colorStabilizer H e)
    cosetSummand (colorStabilizer H c) (colorStabilizer H e) P Q x = 0 := by
  classical
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let i := baseToIntersection c e x
  let s := x.out
  let χ' := tensorCharacter ((χ ∘ e) ∘ s.right.symm)
  apply hom_zero_of_base_chars i _ _ (tensorCharacter (χ ∘ c)) χ' u v hP
  · intro a
    change (matrixRep Q).character (intersectionToRight L K x (i a)) = _
    have he : intersectionToRight L K x (i a) =
        baseToColor e ((wreathAction H n s.right⁻¹) (s.left⁻¹*a*s.left)) :=
      Subtype.ext ((intersectionToRight_val _ _ _ _).trans (wreath_conjugate_base _ _))
    rw [he,hQ,tensorCharacter_permute]
    obtain ⟨_,σ,_,hσ⟩ := unpackIrrep χ'
    congr 1
    change χ'.val (s.left⁻¹ * a * s.left) = χ'.val a
    rw [hσ]
    simpa using (matrixRep σ).char_conj a s.left⁻¹
  · intro h
    exact hne (funext fun j => χ.injective (congrFun (tensorCharacter_injective h) j))

theorem stabilizer_base_char (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k → IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (a : Fin n → H) :
    (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character (baseToColor (slotColor Y) a) =
      blockProductChar Y 1 * (tensorCharacter (χ ∘ slotColor Y)).val a := by
  classical
  rw [matrixRep_character,based_trace]
  unfold stabilizerYoungModel
  rw [Representation.char_tensor,Pi.mul_apply,allBlocks_character,mul_comm]
  congr 1
  change (tensorColorRep d R (slotColor Y)).character a = _
  rw [tensorColor_character]
  exact Finset.prod_congr rfl fun j _ => (hR _ _).symm

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

def oneColorEquiv (n : ℕ) : YoungShapes n ≃ DiagramsAt 1 n where
  toFun Y := ⟨fun _ => Y.val,by simpa using Y.property⟩
  invFun Y := ⟨Y.val 0,by simpa using Y.property⟩
  left_inv _ := rfl
  right_inv Y := Subtype.ext (funext fun j => congrArg Y.val (Subsingleton.elim 0 j))

open scoped Classical in
theorem oneColor_edges {n : ℕ} (Y : YoungShapes n) (Z : YoungShapes (n+1)) :
    diagramEdges (fun _ => 1) (oneColorEquiv _ Y) (oneColorEquiv _ Z) =
      if Y.val ≤ Z.val then 1 else 0 := by
  classical
  unfold diagramEdges
  rw [Fin.sum_univ_one]
  simp [oneColorEquiv,Y.property,Z.property]

def trivialWreathEquiv (H : Type) [Group H] [Subsingleton H] (n : ℕ) :
    Wreath H n ≃* Equiv.Perm (Fin n) where
  toFun := SemidirectProduct.right
  invFun := SemidirectProduct.inr
  left_inv _ := SemidirectProduct.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem standard_wreath_branching_one (H : Type) [Group H] [Fintype H] (hh : Fintype.card H = 1) :
    WreathBranching H := by
  obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp hh
  let _ : Subsingleton H := ⟨fun x y => (ha x).trans (ha y).symm⟩
  let _ := wreathFintype H
  let e := trivialWreathEquiv H
  let label (n : ℕ) := (charEquiv (e n)).trans ((youngCharacterEquiv n).symm.trans (oneColorEquiv n))
  refine ⟨1,fun _ => 1,label,fun _ => Nat.zero_lt_one,fun n χ ψ => ?_⟩
  let Y := (youngCharacterEquiv n).symm (charEquiv (e n) χ)
  let Z := (youngCharacterEquiv (n+1)).symm (charEquiv (e (n+1)) ψ)
  have hy : youngCharacter Y = charEquiv (e n) χ := (youngCharacterEquiv _).apply_symm_apply _
  have hz : youngCharacter Z = charEquiv (e (n+1)) ψ := (youngCharacterEquiv _).apply_symm_apply _
  rw [branching_transport _ (permIncl n) (e n) (e (n+1)) (fun _ => rfl),← hy,← hz,symmetric_branching]
  exact (oneColor_edges Y Z).symm

theorem dual_tower_parameter_one {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {i : ∀ n, G n →* G (n+1)} (h0 : Fintype.card (G 0) = 1)
    (hi : ∀ n, Function.Injective (i n)) (ht : IsDualTower i 1) :
    HasYoungBranching i ∧ Fintype.card (G 1) = 1 ∧ ∀ n, Nonempty (G n ≃* Wreath (G 1) n) :=
  of_standard_branching h0 hi Nat.zero_lt_one ht (standard_wreath_branching_one _ (by simpa using tower_order h0 hi ht 1))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k) (p : Equiv.Perm (Fin (n+1)))
    (h : ∀ i, e (p i.castSucc) = c i)

include h in
noncomputable def edgeFiberOther {l : Fin k} (hn : e (p (Fin.last n)) ≠ l) :
    {i // c i = l} ≃ {i // e i = l} := by
  let f (i : {i // c i = l}) : {i // e i = l} := ⟨p i.val.castSucc,(h i.val).trans i.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    exact Subtype.ext (Fin.castSucc_injective _ (p.injective (congrArg Subtype.val hab)))
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := p.surjective y
    cases z using Fin.lastCases with
    | last => exact False.elim (hn hy)
    | cast i => exact ⟨⟨i,(h i).symm.trans hy⟩,rfl⟩

noncomputable def edgeFiberLast {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) :
    Fin (m+1) ≃ {i // e i = e (p (Fin.last n))} := by
  let f : Fin (m+1) → {i // e i = e (p (Fin.last n))} :=
    Fin.lastCases ⟨p (Fin.last n),rfl⟩ (fun u => ⟨p (a u).val.castSucc,(h _).trans (a u).property⟩)
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    cases u using Fin.lastCases <;> cases v using Fin.lastCases
    · rfl
    · rename_i v
      exact False.elim (Fin.castSucc_ne_last (a v).val (p.injective (by simpa only [f,Fin.lastCases_castSucc,Fin.lastCases_last] using congrArg Subtype.val huv)).symm)
    · rename_i u
      exact False.elim (Fin.castSucc_ne_last (a u).val (p.injective (by simpa only [f,Fin.lastCases_castSucc,Fin.lastCases_last] using congrArg Subtype.val huv)))
    · rename_i u v
      exact congrArg Fin.castSucc (a.injective (Subtype.ext (Fin.castSucc_injective _
        (p.injective (by simpa [f] using congrArg Subtype.val huv)))))
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := p.surjective y
    cases z using Fin.lastCases with
    | last => exact ⟨Fin.last m,by simp [f]⟩
    | cast i =>
      let u : {i // c i = e (p (Fin.last n))} := ⟨i,(h _).symm.trans hy⟩
      exact ⟨(a.symm u).castSucc,Subtype.ext (by simp [f,u])⟩

theorem fiberLast_cast {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) (u : Fin m) :
    (edgeFiberLast c e p h a u.castSucc).val = p (a u).val.castSucc := by
  change (Fin.lastCases (motive := fun _ => {i // e i = e (p (Fin.last n))}) _ _ u.castSucc).val = _
  rw [Fin.lastCases_castSucc]

theorem fiberLast_last {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))}) :
    (edgeFiberLast c e p h a (Fin.last m)).val = p (Fin.last n) := by
  change (Fin.lastCases (motive := fun _ => {i // e i = e (p (Fin.last n))}) _ _ (Fin.last m)).val = _
  rw [Fin.lastCases_last]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {n k : ℕ} (d : Fin k → ℕ)
    (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)

noncomputable def extensionTrace (c : Fin n → Fin k) (v : colorStabilizer H c) : ℂ :=
  Matrix.trace (colorExtension d R c v)

theorem tensorEntry_cast {j l : Fin k} (hj : j = l) (a : H)
    (u v : Fin (d j)) (x y : Fin (d l)) (hu : u.val = x.val) (hv : v.val = y.val) :
    (↑(R j a) : Matrix _ _ ℂ) u v = (↑(R l a) : Matrix _ _ ℂ) x y := by
  subst l
  rw [Fin.ext hu,Fin.ext hv]

theorem extensionTrace_insert (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (v : colorStabilizer H c) (w : colorStabilizer H e) (p : Equiv.Perm (Fin (n+1)))
    (hc : ∀ i, e (p i.castSucc) = c i)
    (ha : ∀ i, w.val.left (p i.castSucc) = v.val.left i)
    (hl : w.val.left (p (Fin.last n)) = 1)
    (hp : ∀ i : Fin n, w.val.right.symm (p i.castSucc) = p (v.val.right.symm i).castSucc)
    (hq : w.val.right.symm (p (Fin.last n)) = p (Fin.last n)) :
    extensionTrace d R e w = d (e (p (Fin.last n))) * extensionTrace d R c v := by
  classical
  let X := ColorBasis d e
  let A (i : Fin (n+1)) := Fin (d (e (p i)))
  let E₁ : X ≃ ((i : Fin (n+1)) → A i) := (Equiv.piCongrLeft (fun j => Fin (d (e j))) p).symm
  let E₂ := (Fin.snocEquiv A).symm
  let E₃ : ((i : Fin n) → A i.castSucc) ≃ ColorBasis d c :=
    Equiv.piCongrRight fun i => finCongr (congrArg d (hc i))
  let E := E₁.trans (E₂.trans (Equiv.prodCongr (Equiv.refl _) E₃))
  have ev (x : X) (i : Fin n) : ((E x).2 i).val = (x (p i.castSucc)).val := by
    change ((Equiv.piCongrLeft (fun j => Fin (d (e j))) p).symm x i.castSucc).val = _
    rfl
  let F (c' : Fin n → Fin k) (z : colorStabilizer H c') (x : ColorBasis d c') :=
    tensorEntry d R c' z.val.left x (colorBasisPerm d c' z x)
  have he (x : X) :
      tensorEntry d R e w.val.left x (colorBasisPerm d e w x) = F c v (E x).2 := by
    unfold tensorEntry
    rw [← Equiv.prod_comp p (fun j => (↑(R (e j) (w.val.left j)) : Matrix _ _ ℂ)
      (x j) (colorBasisPerm d e w x j)),Fin.prod_univ_castSucc]
    have last : (↑(R (e (p (Fin.last n))) (w.val.left (p (Fin.last n)))) : Matrix _ _ ℂ)
        (x (p (Fin.last n))) (colorBasisPerm d e w x (p (Fin.last n))) = 1 := by
      have hh : colorBasisPerm d e w x (p (Fin.last n)) = x (p (Fin.last n)) := Fin.ext
        (show (x (w.val.right.symm (p (Fin.last n)))).val = _ by rw [hq])
      simp [hl,hh]
    rw [last,mul_one]
    apply Finset.prod_congr rfl
    intro i _
    rw [ha]
    apply tensorEntry_cast d R (hc i) _ _ _ _ _ (ev x i).symm
    change (x (w.val.right.symm (p i.castSucc))).val = ((E x).2 (v.val.right.symm i)).val
    rw [hp,ev]
  change (∑ x : X, tensorEntry d R e w.val.left x (colorBasisPerm d e w x)) = _ * ∑ x, F c v x
  simp_rw [he]
  rw [E.sum_comp (fun z => F c v z.2),Fintype.sum_prod_type]
  simp [A]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)

def colorStdIncl := (stdIncl H n).comp (colorStabilizer H c).subtype

theorem colorStdIncl_base (a : Fin n → H) :
    colorStdIncl (H := H) c (baseToColor c a) = SemidirectProduct.inl (baseIncl H n a) := by
  apply SemidirectProduct.ext
  · rfl
  · exact (permIncl n).map_one

noncomputable def edgeBaseIntersection (x : Wreath H (n+1) ⧸ colorStabilizer H e) :
    (Fin n → H) →* pullIntersection (colorStdIncl (H := H) c) (colorStabilizer H e) x :=
  (baseToColor c).codRestrict _ (fun a =>
    (mem_pullIntersection (colorStdIncl (H := H) c) (colorStabilizer H e) x _).mpr (by
      rw [colorStdIncl_base,wreath_conjugate_base]
      exact fun _ => rfl))

variable [Fintype H]

theorem edge_pair_off (χ : Fin k ≃ IrreducibleCharacter H) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (u v : ℂ) (hP : ∀ a, (matrixRep P).character (baseToColor c a) = u * (tensorCharacter (χ ∘ c)).val a)
    (hQ : ∀ a, (matrixRep Q).character (baseToColor e a) = v * (tensorCharacter (χ ∘ e)).val a)
    (x : Wreath H (n+1) ⧸ colorStabilizer H e)
    (hne : e ∘ x.out.right.symm ∘ Fin.castSucc ≠ c) :
    pullSummand (colorStdIncl (H := H) c) (colorStabilizer H e) P Q x = 0 := by
  classical
  let f := colorStdIncl (H := H) c
  let K := colorStabilizer H e
  let i := edgeBaseIntersection c e x
  let s := x.out
  let w := (χ ∘ e) ∘ s.right.symm
  let χ' := tensorCharacter w
  apply hom_zero_of_base_chars i _ _ (tensorCharacter (χ ∘ c)) (tensorCharacter (w ∘ Fin.castSucc))
    u (v * charDegree (w (Fin.last n))) hP
  · intro a
    change (matrixRep Q).character (pullRight f K x (i a)) = _
    let z := baseIncl H n a
    have he : pullRight f K x (i a) = baseToColor e ((wreathAction H _ s.right⁻¹) (s.left⁻¹*z*s.left)) :=
      by
        apply Subtype.ext
        rw [pullRight_val]
        change s⁻¹ * colorStdIncl c (baseToColor c a) * s = _
        rw [colorStdIncl_base]
        exact wreath_conjugate_base s z
    rw [he,hQ,tensorCharacter_permute]
    have hc : χ'.val (s.left⁻¹ * z * s.left) = χ'.val z := by
      obtain ⟨_,σ,_,hσ⟩ := unpackIrrep χ'
      rw [hσ]
      simpa using (matrixRep σ).char_conj z s.left⁻¹
    change v * χ'.val (s.left⁻¹*z*s.left) = _
    rw [hc,tensorCharacter_remove_last]
    ring
  · intro h
    exact hne (funext fun j => χ.injective (congrFun (tensorCharacter_injective h) j))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))

include hR in
theorem wreathYoung_irreducible (Y : DiagramsAt k n) :
    (matrixRep (wreathYoungMatrix H d R Y)).IsIrreducible := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  let _ : Finite (wreathModelSpace H d Y) := by unfold wreathModelSpace; infer_instance
  let M := stabilizerYoungModel H d R Y
  let P := basedMatrix M
  let B := matrixRep (wreathYoungMatrix H d R Y)
  let _ := stabilizerYoung_irreducible d R χ hR Y
  have hP : (matrixRep P).character = M.character :=
    funext fun a => (matrixRep_character _ _).trans (based_trace _ _)
  have hB : B.character = (cosetIndRep K P).character :=
    funext fun a => (matrixRep_character _ _).trans (based_trace (wreathYoungRep H d R Y) a)
  have hoff (x : Wreath H n ⧸ K) (hx : x.out ∉ K) : cosetSummand K K P P x = 0 := by
    apply color_pair_off c c χ P P _ _ (stabilizer_base_char d R χ hR Y)
      (stabilizer_base_char d R χ hR Y)
    intro he
    exact hx fun j => by simpa using (congrFun he (x.out.right j)).symm
  have hdim : Module.finrank ℂ (B.IntertwiningMap B) = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [hom_characterPair,hB,induced_pair_same K P P hoff,hP,← hom_characterPair]
    exact congrArg Nat.cast (Representation.IsIrreducible.finrank_intertwiningMap_self M)
  cases subsingleton_or_nontrivial (Fin (wreathYoungDegree H d Y) → ℂ) with
  | inl hs =>
    have : Subsingleton (B.IntertwiningMap B) :=
      ⟨fun _ _ => Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton] at hdim
    contradiction
  | inr _ => exact simple_of_end_one B hdim

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {k n : ℕ}

def addedCell (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (l : Fin k) :=
  (∀ i, i ≠ l → Y.val i = Z.val i) ∧ Y.val l ≤ Z.val l ∧
    (Z.val l).cells.card = (Y.val l).cells.card + 1

theorem fiber_profile {m : ℕ} (f : Fin m → Fin k) (l : Fin k) :
    Fintype.card {i // f i = l} = ∑ i, if f i = l then 1 else 0 := by
  classical
  simp [Fintype.card_subtype]

theorem match_profile (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (l : Fin k) : (Z.val l).cells.card = (Y.val l).cells.card + if slotColor Z (p (Fin.last n)) = l then 1 else 0 := by
  have hh (m : ℕ) (T : DiagramsAt k m) :
      (T.val l).cells.card = ∑ i, if slotColor T i = l then 1 else 0 := by
    rw [← fiber_profile,← Fintype.card_congr (fiberSlots T l),Fintype.card_fin]
  rw [hh _ Z,hh _ Y,← Equiv.sum_comp p (fun i => if slotColor Z i = l then (1:ℕ) else 0),
    Fin.sum_univ_castSucc]
  simp only [hc]

theorem match_of_addedCell (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hj : addedCell Y Z j) : ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, slotColor Z (p i.castSucc) = slotColor Y i := by
  classical
  let c := slotColor Y
  let e := slotColor Z
  let f : Fin (n+1) → Fin k := Fin.lastCases j c
  have hcard (l : Fin k) : Fintype.card {i // f i = l} = Fintype.card {i // e i = l} := by
    rw [← Fintype.card_congr (fiberSlots Z l),Fintype.card_fin,fiber_profile,Fin.sum_univ_castSucc]
    have hs : (∑ i, if c i = l then 1 else 0) = (Y.val l).cells.card := by
      rw [← fiber_profile,← Fintype.card_congr (fiberSlots Y l),Fintype.card_fin]
    simp only [f,Fin.lastCases_castSucc,Fin.lastCases_last,hs]
    by_cases h : j = l
    · subst l; simpa using hj.2.2.symm
    · simpa [h] using congrArg (fun T : YoungDiagram => T.cells.card) (hj.1 l (Ne.symm h))
  let a (l : Fin k) := Fintype.equivOfCardEq (hcard l)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv e))
  refine ⟨p,fun i => ?_⟩
  exact ((a _ ⟨i.castSucc,rfl⟩).property).trans (Fin.lastCases_castSucc i)

theorem match_last_unique (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p q : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (hq : ∀ i, slotColor Z (q i.castSucc) = slotColor Y i) :
    slotColor Z (p (Fin.last n)) = slotColor Z (q (Fin.last n)) := by
  by_contra hn
  have h := (match_profile Y Z p hp _).symm.trans (match_profile Y Z q hq (slotColor Z (p (Fin.last n))))
  simp [Ne.symm hn] at h

open scoped Classical in
theorem diagramEdges_match (d : Fin k → ℕ) (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1))
    (p : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i) :
    let j := slotColor Z (p (Fin.last n))
    diagramEdges d Y Z = if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j then (d j : ℂ) else 0 := by
  classical
  let j := slotColor Z (p (Fin.last n))
  unfold diagramEdges
  rw [Finset.sum_eq_single j]
  · have hh := match_profile Y Z p hp j
    simp [j] at hh
    simp [j,hh]
  · intro l _ hl
    have hh := match_profile Y Z p hp l
    change (Z.val l).cells.card = (Y.val l).cells.card + (if j = l then 1 else 0) at hh
    rw [if_neg (Ne.symm hl)] at hh
    have hn : (Z.val l).cells.card ≠ (Y.val l).cells.card + 1 := by omega
    simp [hn]
  · simp

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, e (p i.castSucc) = c i)

def edgeTransport : colorStabilizer H c →* colorStabilizer H e := by
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  let f := (MulAut.conj t⁻¹).toMonoidHom.comp (colorStdIncl (H := H) c)
  apply f.codRestrict
  intro v
  change t⁻¹ * stdIncl H n v.val * (t⁻¹)⁻¹ ∈ _
  rw [inv_inv,color_intersection]
  intro i
  change e (p (v.val.right i).castSucc) = e (p i.castSucc)
  rw [hc,hc,v.property]

theorem edgeTransport_right (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.right (p i) = p (extendPerm v.val.right i) := by
  change p.symm.symm (((extendPerm v.val.right) (p.symm.symm.symm (p i)))) = _
  simp

theorem edgeTransport_invRight (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.right.symm (p i) = p ((extendPerm v.val.right).symm i) := by
  apply (edgeTransport c e p hc v).val.right.injective
  rw [Equiv.apply_symm_apply,edgeTransport_right,Equiv.apply_symm_apply]

theorem edgeTransport_left (v : colorStabilizer H c) (i : Fin (n+1)) :
    (edgeTransport c e p hc v).val.left (p i) = baseIncl H n v.val.left i := by
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  change (t⁻¹ * stdIncl H n v.val * (t⁻¹)⁻¹).left (p i) = _
  rw [inv_inv,show t⁻¹ = SemidirectProduct.inr p by simp [t]]
  change (1 * (wreathAction H _ p (baseIncl H n v.val.left)) * (wreathAction H (n+1) (p * permIncl n v.val.right) 1) : Fin (n+1) → H) (p i) = _
  rw [map_one,mul_one,one_mul]
  change baseIncl H n v.val.left (p.symm (p i)) = _
  rw [p.symm_apply_apply]

theorem edgeTransport_trace (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (v : colorStabilizer H c) : extensionTrace d R e (edgeTransport c e p hc v) =
      d (e (p (Fin.last n))) * extensionTrace d R c v := by
  apply extensionTrace_insert d R c e v _ p hc
  · intro i
    rw [edgeTransport_left]
    simp [baseIncl]
  · rw [edgeTransport_left]
    simp [baseIncl]
  · intro i
    rw [edgeTransport_invRight]
    simp [extendPerm]
  · rw [edgeTransport_invRight]
    simp [extendPerm]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] [Fintype H] {k n : ℕ}

noncomputable def extensionRep (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (c : Fin n → Fin k) : Representation ℂ (colorStabilizer H c) (ColorBasis d c → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp (colorExtension d R c)

theorem colorInd_pair (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (c : Fin n → Fin k) {l m : ℕ}
    (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (f g : ColorPerms c → ℂ)
    (hP : ∀ a, (matrixRep P).character a = (extensionRep d R c).character a * f (colorBlockPerm c a))
    (hQ : ∀ a, (matrixRep Q).character a = (extensionRep d R c).character a * g (colorBlockPerm c a)) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H c)
    characterPair (cosetIndRep _ P).character (cosetIndRep _ Q).character = characterPair f g := by
  classical
  let _ := wreathFintype H n
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let E := extensionRep d R c
  let i := baseToColor (H := H) c
  let π := colorBlockPerm (H := H) c
  let t := liftColorPerm (H := H) c
  let e := colorGroupFactors (H := H) c
  have he (q : ColorPerms c) (a : Fin n → H) : e (q,a) = t q * i a := rfl
  have hq (q : ColorPerms c) (a : Fin n → H) : π (e (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let _ : Representation.IsIrreducible (E.comp i) := baseColor_simple d R χ hR c
  have hb (a : Fin n → H) : E.character (i a) = (tensorCharacter (χ ∘ c)).val a :=
    (tensorColor_character d R c a).trans (Finset.prod_congr rfl fun j _ => (hR _ _).symm)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  change characterPair (cosetIndRep K P).character (cosetIndRep K Q).character = _
  rw [induced_pair_same K P Q,funext hP,funext hQ]
  · exact tensor_inflate_pair i π t e he hq E f g
  · intro x hx
    apply color_pair_off c c χ P Q (f 1) (g 1)
    · intro a
      rw [hP]
      exact (congrArg (fun z => z * f 1) (hb a)).trans (mul_comm _ _)
    · intro a
      rw [hQ]
      exact (congrArg (fun z => z * g 1) (hb a)).trans (mul_comm _ _)
    · intro hh
      exact hx fun j => by simpa using (congrFun hh (x.out.right j)).symm

theorem colorInd_pair_zero_of_ne {c e : Fin n → Fin k} (Y Z : DiagramsAt k n)
    (a : ∀ j, Fin (Y.val j).cells.card ≃ {i // c i = j})
    (b : ∀ j, Fin (Z.val j).cells.card ≃ {i // e i = j})
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j h, (χ j).val h = Matrix.trace (↑(R j h) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    {l m : ℕ} (P : colorStabilizer H c →* Matrix.GeneralLinearGroup (Fin l) ℂ)
    (Q : colorStabilizer H e →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hP : ∀ v, (matrixRep P).character v = (extensionRep d R c).character v *
      fiberProductChar Y c a (colorBlockPerm c v))
    (hQ : ∀ v, (matrixRep Q).character v = (extensionRep d R e).character v *
      fiberProductChar Z e b (colorBlockPerm e v))
    (hc : c = e) (hne : Y ≠ Z) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H c)
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H e)
    characterPair (cosetIndRep _ P).character (cosetIndRep _ Q).character = 0 := by
  subst e
  exact (colorInd_pair d R χ hR c P Q _ _ hP hQ).trans (fiberProductChar_orthogonal Y Z c a b hne)

theorem slotColor_eq_of_orbit (Y Z : DiagramsAt k n) (p : Equiv.Perm (Fin n))
    (h : slotColor Z ∘ p = slotColor Y) : slotColor Y = slotColor Z := by
  classical
  have hm (j : Fin k) : (Y.val j).cells.card = (Z.val j).cells.card := by
    let e : {i // slotColor Y i = j} ≃ {i // slotColor Z i = j} :=
      p.subtypeEquiv (fun i => by rw [← congrFun h i]; rfl)
    simpa using Fintype.card_congr (((fiberSlots Y j).trans e).trans (fiberSlots Z j).symm)
  let C (m : Fin k → ℕ) (hn : ∑ j, m j = n) (i : Fin n) : Fin k :=
    ((Fintype.equivFinOfCardEq (α := Σ j, Fin (m j))
      (by simpa only [Fintype.card_sigma,Fintype.card_fin] using hn)).symm i).1
  change C _ Y.property = C _ Z.property
  congr 1
  · exact funext hm
  · exact Y.property

omit [Fintype H] in
theorem stabilizerYoung_char (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (Y : DiagramsAt k n) (g : colorStabilizer H (slotColor Y)) :
    (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character g =
      (extensionRep d R (slotColor Y)).character g *
      fiberProductChar Y (slotColor Y) (fiberSlots Y) (colorBlockPerm (slotColor Y) g) := by
  rw [matrixRep_character,based_trace]
  unfold stabilizerYoungModel
  rw [Representation.char_tensor,Pi.mul_apply,allBlocks_character]
  rfl

theorem wreathYoung_separated (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y Z : DiagramsAt k n)
    (h : Nonempty ((matrixRep (wreathYoungMatrix H d R Y)).Equiv (matrixRep (wreathYoungMatrix H d R Z)))) :
    Y = Z := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H n ⧸ K)
  let P := basedMatrix (stabilizerYoungModel H d R Y)
  let Q := basedMatrix (stabilizerYoungModel H d R Z)
  let B (T : DiagramsAt k n) := matrixRep (wreathYoungMatrix H d R T)
  have he (T : DiagramsAt k n) : (B T).character = (wreathYoungRep H d R T).character := by
    let _ : Finite (wreathModelSpace H d T) := by unfold wreathModelSpace; infer_instance
    exact funext fun v => (matrixRep_character _ _).trans (based_trace _ _)
  let _ : (B Y).IsIrreducible := wreathYoung_irreducible d R χ hR Y
  have hon : characterPair (cosetIndRep L P).character (cosetIndRep K Q).character = 1 := by
    change characterPair (wreathYoungRep H d R Y).character (wreathYoungRep H d R Z).character = _
    rw [← he,← he,← Representation.char_iso h.some,← hom_characterPair]
    exact_mod_cast Representation.IsIrreducible.finrank_intertwiningMap_self (B Y)
  by_contra hn
  apply one_ne_zero (α := ℂ)
  rw [← hon]
  by_cases hc : c = e
  · exact colorInd_pair_zero_of_ne Y Z (fiberSlots Y) (fiberSlots Z) d R χ hR P Q
      (stabilizerYoung_char d R Y) (stabilizerYoung_char d R Z) hc hn
  · let _ : Fintype (DoubleCoset.Quotient (G := Wreath H n) L.subtype.range K) := Fintype.ofFinite (Quotient _)
    rw [induced_pair_mackey]
    apply Nat.cast_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro o _
    apply color_pair_off c e χ P Q _ _ (stabilizer_base_char d R χ hR Y) (stabilizer_base_char d R χ hR Z)
    intro hm
    exact hc (slotColor_eq_of_orbit Y Z _ hm)

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

variable {k n : ℕ}

noncomputable def edgeYoungFactor (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0)
    (l : Fin k) (v : Equiv.Perm {i // slotColor Y i = l}) : ℂ :=
  let q := (fiberSlots Y l).symm.permCongr v
  if h : j = l then
    (youngCharacter (⟨Z.val l,by simpa [h] using hm l⟩ : YoungShapes ((Y.val l).cells.card + 1))).val
      (permIncl _ q)
  else
    (youngCharacter (⟨Z.val l,by simpa [h] using hm l⟩ : YoungShapes (Y.val l).cells.card)).val q

theorem pair_relabel {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (e : A ≃* B)
    (a b : B → ℂ) : characterPair (a ∘ e) (b ∘ e) = characterPair a b := by
  unfold characterPair
  simp only [Function.comp_apply,map_inv,Fintype.card_congr e.toEquiv]
  exact congrArg (fun z : ℂ => z / Fintype.card B) (e.toEquiv.sum_comp (fun g => a g * b g⁻¹))

theorem pair_irreducible {G : Type} [Group G] [Fintype G] (a b : IrreducibleCharacter G) :
    characterPair a.val b.val = if a = b then 1 else 0 := by
  unfold characterPair
  rw [character_orthogonal_sum]
  split_ifs <;> simp [Fintype.card_ne_zero]

theorem pair_restricted_young {m : ℕ} (T : YoungShapes m) (U : YoungShapes (m+1)) :
    characterPair ((youngCharacter U).val ∘ permIncl m) (youngCharacter T).val =
      if T.val ≤ U.val then 1 else 0 := by
  rw [← symmetric_branching T U]
  unfold characterPair branching
  simp only [Function.comp_apply,char_inverse,mul_comm]

theorem edgeYoungFactor_pair (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0) (l : Fin k) :
    characterPair (edgeYoungFactor Y Z j hm l) (fun v =>
      (youngCharacter (⟨Y.val l,rfl⟩ : YoungShapes (Y.val l).cells.card)).val ((fiberSlots Y l).symm.permCongr v))
      = if (if j = l then Y.val l ≤ Z.val l else Y.val l = Z.val l) then 1 else 0 := by
  let T : YoungShapes (Y.val l).cells.card := ⟨Y.val l,rfl⟩
  let e := (fiberSlots Y l).symm.permCongrHom
  by_cases h : j = l
  · let U : YoungShapes ((Y.val l).cells.card+1) := ⟨Z.val l,by simpa [h] using hm l⟩
    rw [show edgeYoungFactor Y Z j hm l = ((youngCharacter U).val ∘ permIncl _) ∘ e from
      funext fun v => by simp [edgeYoungFactor,h,U,e]]
    simp only [if_pos h]
    exact (pair_relabel e ((youngCharacter U).val ∘ permIncl _) (youngCharacter T).val).trans
      (pair_restricted_young T U)
  · let U : YoungShapes (Y.val l).cells.card := ⟨Z.val l,by simpa [h] using hm l⟩
    rw [show edgeYoungFactor Y Z j hm l = (youngCharacter U).val ∘ e from
      funext fun v => by simp [edgeYoungFactor,h,U,e]]
    simp only [if_neg h]
    refine (pair_relabel e (youngCharacter U).val (youngCharacter T).val).trans ((pair_irreducible _ _).trans ?_)
    congr 1
    exact propext ((youngCharacter_injective _).eq_iff.trans (Subtype.ext_iff.trans eq_comm))

theorem pair_product {I : Type} [Fintype I] {F : I → Type} [∀ i, Group (F i)]
    [∀ i, Fintype (F i)] [t : Fintype ((i : I) → F i)]
    (a b : (i : I) → F i → ℂ) :
    characterPair (fun x : (i : I) → F i => ∏ i, a i (x i)) (fun x => ∏ i, b i (x i)) =
      ∏ i, characterPair (a i) (b i) := by
  classical
  let t' : Fintype ((i : I) → F i) := Pi.instFintype
  obtain rfl : t = t' := Subsingleton.elim _ _
  unfold characterPair
  simp only [← Finset.prod_mul_distrib,Pi.inv_apply,Finset.prod_div_distrib,Fintype.card_pi,Nat.cast_prod]
  rw [Fintype.prod_sum]

theorem edgeYoungProduct_pair (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (j : Fin k)
    (hm : ∀ l, (Z.val l).cells.card = (Y.val l).cells.card + if j = l then 1 else 0) :
    characterPair (fun p : ColorPerms (slotColor Y) => ∏ l, edgeYoungFactor Y Z j hm l (p l))
      (blockProductChar Y) = if (∀ l, l ≠ j → Y.val l = Z.val l) ∧ Y.val j ≤ Z.val j then 1 else 0 := by
  let b (l : Fin k) (v : Equiv.Perm {i // slotColor Y i = l}) :=
    (youngCharacter (⟨Y.val l,rfl⟩ : YoungShapes (Y.val l).cells.card)).val ((fiberSlots Y l).symm.permCongr v)
  refine (pair_product (edgeYoungFactor Y Z j hm) b).trans ?_
  have h (l : Fin k) := edgeYoungFactor_pair Y Z j hm l
  change (∏ l, characterPair (edgeYoungFactor Y Z j hm l) (b l)) = _
  simp only [b,h,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro hh
    exact ⟨fun l hl => by simpa [Ne.symm hl] using hh l,by simpa using hh j⟩
  · rintro ⟨hh,hj⟩ l
    by_cases h' : j = l
    · subst l; simpa using hj
    · simpa [h'] using hh l (Ne.symm h')

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem relabeledYoung_resize {F : Type} {m n : ℕ} (T : YoungDiagram)
    (hm : T.cells.card = m) (hn : T.cells.card = n) (a : Fin m ≃ F) (b : Fin n ≃ F)
    (p : Equiv.Perm F) :
    (youngCharacter (⟨T,hm⟩ : YoungShapes m)).val (a.symm.permCongr p) =
      (youngCharacter (⟨T,hn⟩ : YoungShapes n)).val (b.symm.permCongr p) := by
  obtain rfl : m = n := hm.symm.trans hn
  exact relabeledYoung_congr _ _ _ _

variable {H : Type} [Group H] {n k : ℕ} (c : Fin n → Fin k) (e : Fin (n+1) → Fin k)
    (p : Equiv.Perm (Fin (n+1))) (hc : ∀ i, e (p i.castSucc) = c i)

theorem edgeFiberOther_action {m : ℕ} {l : Fin k} (hn : e (p (Fin.last n)) ≠ l)
    (a : Fin m ≃ {i // c i = l}) (v : colorStabilizer H c) :
    (a.trans (edgeFiberOther c e p hc hn)).symm.permCongr
      (colorBlockPerm e (edgeTransport c e p hc v) l) =
      a.symm.permCongr (colorBlockPerm c v l) := by
  let b := a.trans (edgeFiberOther c e p hc hn)
  apply Equiv.ext
  intro u
  apply b.injective
  change b (b.symm _) = _
  rw [b.apply_symm_apply]
  apply Subtype.ext
  change (edgeTransport c e p hc v).val.right (p (a u).val.castSucc) =
    p (a (a.symm ((colorBlockPerm c v l) (a u)))).val.castSucc
  rw [a.apply_symm_apply,edgeTransport_right]
  simp [extendPerm]
  rfl

theorem edgeFiberLast_action {m : ℕ} (a : Fin m ≃ {i // c i = e (p (Fin.last n))})
    (v : colorStabilizer H c) :
    (edgeFiberLast c e p hc a).symm.permCongr
      (colorBlockPerm e (edgeTransport c e p hc v) (e (p (Fin.last n)))) =
      permIncl m (a.symm.permCongr (colorBlockPerm c v (e (p (Fin.last n))))) := by
  let b := edgeFiberLast c e p hc a
  let q := colorBlockPerm c v (e (p (Fin.last n)))
  apply Equiv.ext
  intro u
  apply b.injective
  change b (b.symm _) = _
  rw [b.apply_symm_apply]
  apply Subtype.ext
  change (edgeTransport c e p hc v).val.right (b u).val = (b (extendPerm (a.symm.permCongr q) u)).val
  cases u using Fin.lastCases with
  | last =>
    rw [show extendPerm (a.symm.permCongr q) (Fin.last m) = Fin.last m by simp [extendPerm]]
    rw [show (b (Fin.last m)).val = _ from fiberLast_last c e p hc a,edgeTransport_right]
    simp [extendPerm]
  | cast u =>
    rw [show extendPerm (a.symm.permCongr q) u.castSucc = ((a.symm.permCongr q) u).castSucc by simp [extendPerm]]
    change (edgeTransport c e p hc v).val.right (edgeFiberLast c e p hc a u.castSucc).val = _
    rw [fiberLast_cast,edgeTransport_right]
    change p (extendPerm v.val.right (a u).val.castSucc) = (edgeFiberLast c e p hc a _).val
    rw [fiberLast_cast]
    simp [extendPerm,Equiv.permCongr_apply]
    rfl

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

variable {H : Type} [Group H] {k n : ℕ}

theorem coset_eq_of_word (e : Fin n → Fin k) (s t : Wreath H n)
    (h : ∀ i, e (s.right.symm i) = e (t.right.symm i)) :
    (QuotientGroup.mk s : Wreath H n ⧸ colorStabilizer H e) = QuotientGroup.mk t := by
  apply QuotientGroup.eq.mpr
  intro i
  exact (h (t.right i)).trans (congrArg e (t.right.symm_apply_apply i))

theorem doubleCoset_eq_of_coset {G : Type} [Group G] (L K : Subgroup G) {s t : G}
    (h : (QuotientGroup.mk s : G ⧸ K) = QuotientGroup.mk t) :
    DoubleCoset.mk L K s = DoubleCoset.mk L K t := by
  rw [DoubleCoset.eq]
  exact ⟨1,L.one_mem,_,QuotientGroup.eq.mp h,by simp⟩

variable [Fintype H]

theorem edgeMackey_single (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) {a b : ℕ}
    (P : colorStabilizer H (slotColor Y) →* Matrix.GeneralLinearGroup (Fin a) ℂ)
    (Q : colorStabilizer H (slotColor Z) →* Matrix.GeneralLinearGroup (Fin b) ℂ)
    (p : Equiv.Perm (Fin (n+1))) (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (hoff : ∀ x : Wreath H (n+1) ⧸ colorStabilizer H (slotColor Z),
      slotColor Z ∘ x.out.right.symm ∘ Fin.castSucc ≠ slotColor Y →
        pullSummand (colorStdIncl (H := H) (slotColor Y)) _ P Q x = 0) :
    let _ := wreathFintype H n
    let _ := wreathFintype H (n+1)
    let _ := Fintype.ofFinite (colorStabilizer H (slotColor Y))
    let _ := Fintype.ofFinite (Wreath H n ⧸ colorStabilizer H (slotColor Y))
    let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ colorStabilizer H (slotColor Z))
    characterPair (cosetIndRep _ P).character (Representation.character ((cosetIndRep _ Q).comp (stdIncl H n))) =
      characterPair ((matrixRep Q).character ∘ edgeTransport (slotColor Y) (slotColor Z) p hp) (matrixRep P).character := by
  classical
  let _ := wreathFintype H n
  let _ := wreathFintype H (n+1)
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ K)
  let i := (stdIncl H n).comp L.subtype
  let _ : Fintype (DoubleCoset.Quotient (G := Wreath H (n+1)) i.range K) := Fintype.ofFinite (Quotient _)
  let t : Wreath H (n+1) := SemidirectProduct.inr p⁻¹
  let f := edgeTransport (H := H) c e p hp
  have hf (a : L) : (f a).val = t⁻¹ * i a * t := by change t⁻¹ * i a * (t⁻¹)⁻¹ = _; rw [inv_inv]
  let o₀ := DoubleCoset.mk i.range K t
  change characterPair _ _ = characterPair ((matrixRep Q).character ∘ f) _
  rw [restricted_induced_pair K (stdIncl H n) L P Q]
  rw [Finset.sum_eq_single o₀]
  · exact pullSummand_fixed i K P Q _ t (pullCoset_eq_of_fixed i K t f hf).symm f hf
  · intro o _ ho
    let x := pullCoset i K o
    apply hoff
    intro he
    have hh : ∀ a, e (p a) = e (x.out.right.symm a) := Fin.lastCases
      (match_last_unique Y Z p x.out.right.symm hp (congrFun he))
      (fun z => (hp z).trans (congrFun he z).symm)
    have hq : (QuotientGroup.mk t : Wreath H (n+1) ⧸ K) = QuotientGroup.mk x.out :=
      coset_eq_of_word e t x.out hh
    exact ho ((doubleCoset_eq_of_coset i.range K hq).trans (pullCoset_rep i K o)).symm
  · exact fun h => False.elim (h (Finset.mem_univ _))

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

open scoped Classical

variable {H : Type} [Group H] {n k : ℕ}

theorem transported_block_char (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (p : Equiv.Perm (Fin (n+1)))
    (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i)
    (v : colorStabilizer H (slotColor Y)) :
    let j := slotColor Z (p (Fin.last n))
    let w := edgeTransport (slotColor Y) (slotColor Z) p hp v
    blockProductChar Z (colorBlockPerm (slotColor Z) w) =
      ∏ l, edgeYoungFactor Y Z j (match_profile Y Z p hp) l (colorBlockPerm (slotColor Y) v l) := by
  let c := slotColor Y
  let e := slotColor Z
  let j := e (p (Fin.last n))
  let w := edgeTransport c e p hp v
  let hm := match_profile Y Z p hp
  change (∏ l, _) = ∏ l, _
  apply Finset.prod_congr rfl
  intro l _
  let a := fiberSlots Y l
  let b := fiberSlots Z l
  let q := colorBlockPerm e w l
  by_cases h : j = l
  · subst l
    have hc : (Z.val j).cells.card = (Y.val j).cells.card + 1 := by simpa [j,e] using hm j
    let B := edgeFiberLast c e p hp a
    refine (relabeledYoung_resize (Z.val j) rfl hc b B q).trans ?_
    change _ = edgeYoungFactor Y Z j hm j _
    rw [edgeYoungFactor,dif_pos rfl]
    rw [show B.symm.permCongr q = _ from edgeFiberLast_action c e p hp a v]
  · have hc : (Z.val l).cells.card = (Y.val l).cells.card := by
      change slotColor Z (p (Fin.last n)) ≠ l at h
      simpa [h] using hm l
    let B := a.trans (edgeFiberOther c e p hp h)
    refine (relabeledYoung_resize (Z.val l) rfl hc b B q).trans ?_
    rw [edgeYoungFactor,dif_neg h]
    rw [show B.symm.permCongr q = _ from edgeFiberOther_action c e p hp h a v]

theorem extensionRep_char_trace (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (c : Fin n → Fin k) (v : colorStabilizer H c) :
    (extensionRep d R c).character v = extensionTrace d R c v := Matrix.trace_toLin'_eq _

variable [Fintype H]

theorem edgeModel_pair (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) (p : Equiv.Perm (Fin (n+1)))
    (hp : ∀ i, slotColor Z (p i.castSucc) = slotColor Y i) :
    let _ := wreathFintype H n
    let _ := Fintype.ofFinite (colorStabilizer H (slotColor Y))
    characterPair ((matrixRep (basedMatrix (stabilizerYoungModel H d R Z))).character ∘
      edgeTransport (slotColor Y) (slotColor Z) p hp)
      (matrixRep (basedMatrix (stabilizerYoungModel H d R Y))).character = diagramEdges d Y Z := by
  classical
  let _ := wreathFintype H n
  let c := slotColor Y
  let e := slotColor Z
  let K := colorStabilizer H c
  let _ := Fintype.ofFinite K
  let E := extensionRep d R c
  let i := baseToColor (H := H) c
  let π := colorBlockPerm (H := H) c
  let t := liftColorPerm (H := H) c
  let b := colorGroupFactors (H := H) c
  have he (q : ColorPerms c) (a : Fin n → H) : b (q,a) = t q * i a := rfl
  have hq (q : ColorPerms c) (a : Fin n → H) : π (b (q,a)) = q := by
    rw [he,map_mul,colorBlockPerm_lift,show π (i a) = 1 from rfl,mul_one]
  let _ : Representation.IsIrreducible (E.comp i) := baseColor_simple d R χ hR c
  let j := e (p (Fin.last n))
  let F (q : ColorPerms c) := ∏ l, edgeYoungFactor Y Z j (match_profile Y Z p hp) l (q l)
  let f := edgeTransport (H := H) c e p hp
  let P := matrixRep (basedMatrix (stabilizerYoungModel H d R Y))
  let Q := matrixRep (basedMatrix (stabilizerYoungModel H d R Z))
  have hP : P.character = fun v => E.character v * blockProductChar Y (π v) :=
    funext (stabilizerYoung_char d R Y)
  have hQ : Q.character ∘ f = fun v => E.character v * ((d j : ℂ) * F (π v)) := by
    funext v
    rw [Function.comp_apply,stabilizerYoung_char]
    change (extensionRep d R e).character (f v) * blockProductChar Z (colorBlockPerm e (f v)) = _
    rw [extensionRep_char_trace,edgeTransport_trace,transported_block_char]
    change (d j * extensionTrace d R c v) * F (π v) = E.character v * (d j * F (π v))
    rw [extensionRep_char_trace]
    ring
  change characterPair (Q.character ∘ f) P.character = _
  rw [hQ,hP,tensor_inflate_pair i π t b he hq E (fun q => (d j : ℂ) * F q) (blockProductChar Y)]
  have hs : characterPair (fun q => (d j : ℂ) * F q) (blockProductChar Y) =
      (d j : ℂ) * characterPair F (blockProductChar Y) := by
    simp only [characterPair,mul_assoc,← Finset.mul_sum,mul_div_assoc]
  rw [hs,show characterPair F (blockProductChar Y) = _ from edgeYoungProduct_pair Y Z j _,
    diagramEdges_match d Y Z p hp]
  split_ifs <;> simp_all [j,e]

end Gaetz

open OMA.S_arxiv_1803_11168

namespace Gaetz

theorem wreathYoung_edges {H : Type} [Group H] [Fintype H] {k n : ℕ}
    (d : Fin k → ℕ) (R : ∀ j, H →* Matrix.GeneralLinearGroup (Fin (d j)) ℂ)
    (χ : Fin k ≃ IrreducibleCharacter H)
    (hR : ∀ j g, (χ j).val g = Matrix.trace (↑(R j g) : Matrix (Fin (d j)) (Fin (d j)) ℂ))
    (Y : DiagramsAt k n) (Z : DiagramsAt k (n+1)) :
    (Module.finrank ℂ ((matrixRep (wreathYoungMatrix H d R Y)).IntertwiningMap
      ((matrixRep (wreathYoungMatrix H d R Z)).comp (stdIncl H n))) : ℂ) = diagramEdges d Y Z := by
  classical
  let _ := wreathFintype H n
  let _ := wreathFintype H (n+1)
  let c := slotColor Y
  let e := slotColor Z
  let L := colorStabilizer H c
  let K := colorStabilizer H e
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Wreath H n ⧸ L)
  let _ := Fintype.ofFinite (Wreath H (n+1) ⧸ K)
  let P := basedMatrix (stabilizerYoungModel H d R Y)
  let Q := basedMatrix (stabilizerYoungModel H d R Z)
  have he {m} (T : DiagramsAt k m) (g : Wreath H m) :
      (matrixRep (wreathYoungMatrix H d R T)).character g = (wreathYoungRep H d R T).character g := by
    let _ := wreathFintype H m
    let _ : Finite (wreathModelSpace H d T) := by unfold wreathModelSpace; infer_instance
    exact (matrixRep_character _ _).trans (based_trace _ _)
  rw [hom_characterPair,characterPair_comm]
  change characterPair _ (fun g => (matrixRep (wreathYoungMatrix H d R Z)).character (stdIncl H n g)) = _
  rw [funext (he Y)]
  simp_rw [he Z]
  change characterPair (cosetIndRep L P).character (Representation.character ((cosetIndRep K Q).comp (stdIncl H n))) = _
  have hoff (x : Wreath H (n+1) ⧸ K) (hn : e ∘ x.out.right.symm ∘ Fin.castSucc ≠ c) :
      pullSummand (colorStdIncl (H := H) c) K P Q x = 0 :=
    edge_pair_off c e χ P Q _ _ (stabilizer_base_char d R χ hR Y) (stabilizer_base_char d R χ hR Z) x hn
  by_cases hm : ∃ p : Equiv.Perm (Fin (n+1)), ∀ i, e (p i.castSucc) = c i
  · obtain ⟨p,hp⟩ := hm
    exact (edgeMackey_single Y Z P Q p hp hoff).trans (edgeModel_pair d R χ hR Y Z p hp)
  · let i := (stdIncl H n).comp L.subtype
    let _ : Fintype (DoubleCoset.Quotient (G := Wreath H (n+1)) i.range K) := Fintype.ofFinite (Quotient _)
    rw [restricted_induced_pair K (stdIncl H n) L P Q]
    have hz (x : Wreath H (n+1) ⧸ K) : pullSummand i K P Q x = 0 :=
      hoff x fun he => hm ⟨_,congrFun he⟩
    have hs : (∑ o, pullSummand i K P Q (pullCoset i K o)) = 0 := Finset.sum_eq_zero fun o _ => hz _
    rw [hs,Nat.cast_zero]
    symm
    unfold diagramEdges
    apply Finset.sum_eq_zero
    intro l _
    exact if_neg fun h => hm (match_of_addedCell Y Z l h)

theorem standard_wreath_branching (H : Type) [Group H] [Fintype H] : WreathBranching H := by
  obtain ⟨k,χ,d,R,hd,hR,hs⟩ := enumerate_base_models H
  apply wreath_branching_of_models H d (fun _ Y => wreathYoungDegree H d Y)
    (fun _ Y => wreathYoungMatrix H d R Y) hd
  · exact fun _ => wreathYoung_irreducible d R χ hR
  · exact fun _ => wreathYoung_separated d R χ hR
  · exact fun n _ σ hσ => wreathYoungModels_complete H d R hs n
      (wreathYoung_irreducible d R χ hR) (wreathYoung_separated d R χ hR) σ hσ
  · exact fun _ => wreathYoung_edges d R χ hR

end Gaetz

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_11168.main := by
  intro G _ _ i r h0 hi hr ht
  exact Gaetz.of_standard_branching h0 hi hr ht (Gaetz.standard_wreath_branching (G 1))
