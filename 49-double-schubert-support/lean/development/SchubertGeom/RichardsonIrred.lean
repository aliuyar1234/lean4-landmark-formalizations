import SchubertAlg.Chevalley
import SchubertGeom.SweepCore

namespace OMA.S_arxiv_2608_17378.RichardsonIrred

noncomputable section

open Matrix

variable {n : ℕ} {R : Type} [CommRing R]

/-- First k columns of F followed by the complementary columns of G.
The second frame is read from right to left. -/
def mixed (F G : Sweep.Sq n R) (k : ℕ) : Sweep.Sq n R :=
  fun i j => if j.val < k then F i j else G i j

def oppositeDelta (F G : Sweep.Sq n R) : R :=
  F.det * ∏ j : Fin n, (mixed F G j.val).det

theorem oppositeDelta_unit (F G : Sweep.Sq n R) :
    IsUnit (oppositeDelta F G) ↔ IsUnit F.det ∧ ∀ j : Fin n, IsUnit (mixed F G j.val).det := by
  simp [oppositeDelta, IsUnit.mul_iff]

/-- Coefficients of the jth column of F in the jth mixed frame. -/
def mixedCoeff (F G : Sweep.Sq n R) (i j : Fin n) : R :=
  ((mixed F G j.val)⁻¹ * F) i j

def upperChange (F G : Sweep.Sq n R) : Sweep.Sq n R :=
  1 - Matrix.of (fun i j => if i < j then mixedCoeff F G i j else 0)

def lowerChange (F G : Sweep.Sq n R) : Sweep.Sq n R :=
  fun i j => if i < j then 0 else mixedCoeff F G i j

def adaptedFrame (F G : Sweep.Sq n R) : Sweep.Sq n R := F * upperChange F G

theorem upperChange_shape (F G : Sweep.Sq n R) : Sweep.UnitUpper (upperChange F G) := by
  constructor
  · intro i
    simp [upperChange]
  · intro i j h
    simp [upperChange, h.asymm, h.ne']

theorem lowerChange_shape (F G : Sweep.Sq n R) : (lowerChange F G).IsLowerTriangular := by
  intro i j h
  exact if_pos (show i < j from h)

theorem upperChange_det (F G : Sweep.Sq n R) : (upperChange F G).det = 1 := by
  obtain ⟨diag, tri⟩ := upperChange_shape F G
  rw [det_of_isUpperTriangular (fun {i j} h => tri i j h)]
  simp [diag]

/-- The jth adapted vector is simultaneously a combination of the
first j+1 columns of F and of the last n-j columns of G. -/
theorem adaptedFrame_eq_lower (F G : Sweep.Sq n R) (h : IsUnit (oppositeDelta F G)) :
    adaptedFrame F G = G * lowerChange F G := by
  ext i j
  have hj := ((oppositeDelta_unit F G).mp h).2 j
  have eq := congrFun (congrFun ((mixed F G j.val).mul_nonsing_inv_cancel_left F hj) i) j
  rw [Matrix.mul_apply] at eq
  unfold adaptedFrame upperChange
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_eq_iff_eq_add, ← eq,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k < j <;> simp [mixed, lowerChange, mixedCoeff, hk, show (k.val < j.val) ↔ k < j from Iff.rfl]

theorem adaptedFrame_det (F G : Sweep.Sq n R) : (adaptedFrame F G).det = F.det := by
  simp [adaptedFrame, Matrix.det_mul, upperChange_det]

/-- The inverse adapted frame sends both flags to the coordinate pair.
All matrix inverses in this construction exist over any base ring in
which the single mixed determinant product is a unit. -/
theorem opposite_straightening (F G : Sweep.Sq n R) (h : IsUnit (oppositeDelta F G)) :
    let H := adaptedFrame F G
    IsUnit H.det ∧ Sweep.UnitUpper (upperChange F G) ∧
    (lowerChange F G).IsLowerTriangular ∧ IsUnit (lowerChange F G).det ∧
    H⁻¹ * F * upperChange F G = 1 ∧ H⁻¹ * G * lowerChange F G = 1 := by
  have hu : IsUnit (adaptedFrame F G).det := adaptedFrame_det F G ▸ ((oppositeDelta_unit F G).mp h).1
  have hl := hu
  rw [adaptedFrame_eq_lower F G h, Matrix.det_mul, IsUnit.mul_iff] at hl
  refine ⟨hu, upperChange_shape F G, lowerChange_shape F G, hl.2, ?_, ?_⟩
  · exact (Matrix.mul_assoc _ _ _).trans ((adaptedFrame F G).nonsing_inv_mul hu)
  · rw [Matrix.mul_assoc, ← adaptedFrame_eq_lower F G h, Matrix.nonsing_inv_mul _ hu]

theorem mixed_left_mul (H F G : Sweep.Sq n R) (k : ℕ) :
    mixed (H * F) (H * G) k = H * mixed F G k := by
  ext i j
  by_cases h : j.val < k <;> simp [mixed, Matrix.mul_apply, h]

private theorem mixed_triangular_unit {A B : Sweep.Sq n R} (k : ℕ)
    (a : A.IsUpperTriangular) (b : B.IsLowerTriangular) (ha : IsUnit A.det) (hb : IsUnit B.det) :
    IsUnit (mixed A B k).det := by
  have au : ∀ i, IsUnit (A i i) := by simpa [det_of_isUpperTriangular a] using ha
  have bu : ∀ i, IsUnit (B i i) := by simpa [det_of_isLowerTriangular B b] using hb
  let c := fun j : Fin n => j.val < k
  rw [Matrix.twoBlockTriangular_det _ c]
  · have u : ((mixed A B k).toSquareBlockProp c).IsUpperTriangular := by
      intro i j h
      simpa [toSquareBlockProp, mixed, show j.val.val < k from j.property] using a (show j.val < i.val from h)
    have l : ((mixed A B k).toSquareBlockProp (fun j => ¬ c j)).IsLowerTriangular := by
      intro i j h
      simpa [toSquareBlockProp, mixed, show ¬ j.val.val < k from j.property] using b (show i.val < j.val from h)
    rw [det_of_isUpperTriangular u, det_of_isLowerTriangular _ l, IsUnit.mul_iff]
    constructor
    · simpa [toSquareBlockProp, mixed, fun j : Subtype c => show j.val.val < k from j.property] using
        (fun j : Subtype c => au j.val)
    · simpa [toSquareBlockProp, mixed, fun j : {i // ¬ c i} => show ¬ j.val.val < k from j.property] using
        (fun j : {i // ¬ c i} => bu j.val)
  · intro i hi j hj
    have hij : j < i := Nat.lt_of_lt_of_le hj (Nat.le_of_not_gt hi)
    exact (if_pos hj).trans (a hij)

/-- Being an opposite pair is equivalent to admitting one common frame,
with upper and lower triangular changes of basis. -/
theorem oppositeDelta_iff_common_frame (F G : Sweep.Sq n R) :
    IsUnit (oppositeDelta F G) ↔ ∃ H A B : Sweep.Sq n R, IsUnit H.det ∧
      A.IsUpperTriangular ∧ B.IsLowerTriangular ∧ IsUnit A.det ∧ IsUnit B.det ∧
      F * A = H ∧ G * B = H := by
  constructor
  · intro h
    obtain ⟨hu,ua,lb,ub,_,_⟩ := opposite_straightening F G h
    exact ⟨_,_,_,hu,fun {i j} hij => ua.2 i j hij,lb,upperChange_det F G ▸ isUnit_one, ub,
      rfl,(adaptedFrame_eq_lower F G h).symm⟩
  · rintro ⟨H,A,B,hh,ua,lb,ha,hb,ea,eb⟩
    let :=  Matrix.invertibleOfIsUnitDet A ha
    let :=  Matrix.invertibleOfIsUnitDet B hb
    have fa : F = H * A⁻¹ := by rw [← ea, Matrix.mul_nonsing_inv_cancel_right _ _ ha]
    have gb : G = H * B⁻¹ := by rw [← eb, Matrix.mul_nonsing_inv_cancel_right _ _ hb]
    rw [oppositeDelta_unit, fa, gb, Matrix.det_mul]
    refine ⟨hh.mul (A.isUnit_nonsing_inv_det ha), fun j => ?_⟩
    rw [mixed_left_mul, Matrix.det_mul]
    exact hh.mul (mixed_triangular_unit _ (Matrix.blockTriangular_inv_of_blockTriangular ua)
      (Matrix.blockTriangular_inv_of_blockTriangular lb) (A.isUnit_nonsing_inv_det ha)
      (B.isUnit_nonsing_inv_det hb))

private theorem upper_diagonal_mul (A B : Sweep.Sq n R) (u : A.IsUpperTriangular)
    (v : B.IsUpperTriangular) (j : Fin n) : (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  intro t _ ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [u h, zero_mul]
  · rw [v h, mul_zero]

/-- Uniqueness of simultaneous straightening with the first change of
basis unit upper and the second lower triangular. -/
theorem adaptedFrame_unique (F G U L : Sweep.Sq n R) (h : IsUnit (oppositeDelta F G))
    (u : Sweep.UnitUpper U) (l : L.IsLowerTriangular) (eq : F * U = G * L) :
    adaptedFrame F G = F * U := by
  let A := upperChange F G
  let B := lowerChange F G
  let H := adaptedFrame F G
  obtain ⟨hh,au,bl,hb,_,_⟩ := opposite_straightening F G h
  have ha : IsUnit A.det := upperChange_det F G ▸ isUnit_one
  let := Matrix.invertibleOfIsUnitDet A ha
  let := Matrix.invertibleOfIsUnitDet B hb
  have ua : A.IsUpperTriangular := fun {i j} hij => au.2 i j hij
  have uu : U.IsUpperTriangular := fun {i j} hij => u.2 i j hij
  have inva := Matrix.blockTriangular_inv_of_blockTriangular ua
  have fa : H⁻¹ * F = A⁻¹ := by
    change (F * A)⁻¹ * F = _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((oppositeDelta_unit F G).mp h).1,
      Matrix.mul_one]
  have hg : IsUnit G.det := by
    have hu := hh
    rw [adaptedFrame_eq_lower F G h, det_mul, IsUnit.mul_iff] at hu
    exact hu.1
  have gb : H⁻¹ * G = B⁻¹ := by
    change (adaptedFrame F G)⁻¹ * G = _
    rw [adaptedFrame_eq_lower F G h, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg,
      Matrix.mul_one]
  have same : A⁻¹ * U = B⁻¹ * L := by
    rw [← fa, ← gb, Matrix.mul_assoc, eq, ← Matrix.mul_assoc]
  have trivial : A⁻¹ * U = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · have low := Matrix.BlockTriangular.mul (Matrix.blockTriangular_inv_of_blockTriangular bl) l
      rw [same, low (show i < j from hij), Matrix.one_apply_ne' hij.ne']
    · subst j
      have e := congrFun (congrFun (Matrix.nonsing_inv_mul A ha) i) i
      rw [upper_diagonal_mul _ _ inva ua, show A i i = 1 from au.1 i, mul_one] at e
      rw [upper_diagonal_mul _ _ inva uu, u.1 i, mul_one, e]
    · rw [(Matrix.BlockTriangular.mul inva uu) hij, Matrix.one_apply_ne' hij.ne]
  change H = F * U
  rw [← Matrix.one_mul (F * U), ← H.mul_nonsing_inv hh, Matrix.mul_assoc, ← Matrix.mul_assoc H⁻¹,
    fa, trivial, Matrix.mul_one]

/-- A pivot chart is the row-permuted lower unitriangular matrix. -/
def flagChart (p : Perm n) (x : Sweep.Entry n → R) : Sweep.Sq n R :=
  fun i j => if h : j < p.symm i then x ⟨(j, p.symm i), h⟩ else if p.symm i = j then 1 else 0

abbrev Prefix (n k : ℕ) := {i : Fin n // i.val < k}

/-- Plücker coordinate of the first k columns, in the row order given by q. -/
def plucker (M : Sweep.Sq n R) (k : ℕ) (q : Perm n) : R :=
  (M.submatrix (fun i : Prefix n k => q i.val) Subtype.val).det

theorem flagChart_pivot (p : Perm n) (x : Sweep.Entry n → R) (k : ℕ) :
    plucker (flagChart p x) k p = 1 := by
  unfold plucker
  rw [det_of_isLowerTriangular]
  · simp [Matrix.submatrix_apply, flagChart]
  · intro i j h
    have hij : i < j := h
    have h' : i.val < j.val := hij
    simp [flagChart, h'.ne, h'.asymm]

def Schubert (w : Perm n) (M : Sweep.Sq n R) : Prop :=
  ∀ k q, plucker M k q ≠ 0 → ∀ r, prefixRank w k r ≤ prefixRank q k r

def OppSchubert (v : Perm n) (M : Sweep.Sq n R) : Prop :=
  ∀ k q, plucker M k q ≠ 0 → ∀ r, prefixRank q k r ≤ prefixRank v k r

def Richardson (v w : Perm n) (M : Sweep.Sq n R) : Prop := Schubert w M ∧ OppSchubert v M

theorem chart_meets_only_interval [Nontrivial R] {p v w : Perm n} {x : Sweep.Entry n → R}
    (h : Richardson v w (flagChart p x)) : Bruhat v p ∧ Bruhat p w := by
  have nz (k : ℕ) : plucker (flagChart p x) k p ≠ 0 := by simp [flagChart_pivot]
  exact ⟨(bruhat_iff_rankBelow _ _).mpr (fun k => h.2 k p (nz k)),
    (bruhat_iff_rankBelow _ _).mpr (fun k => h.1 k p (nz k))⟩

theorem empty_of_not_bruhat [Nontrivial R] {v w : Perm n} (h : ¬ Bruhat v w)
    (p : Perm n) (x : Sweep.Entry n → R) : ¬ Richardson v w (flagChart p x) := by
  intro hx
  obtain ⟨a,b⟩ := chart_meets_only_interval hx
  exact h (a.trans b)

private theorem prefixRank_sum (p : Perm n) (k r : ℕ) :
    prefixRank p k r = ∑ i : Prefix n k, if (p i.val).val < r then (1:ℤ) else 0 := by
  unfold prefixRank
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => i.val < k)]
  have no : (∑ i : {i : Fin n // ¬ i.val < k},
      if i.val.val < k ∧ (p i.val).val < r then (1:ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg (fun h => i.property h.1)
  rw [no, add_zero]
  exact Finset.sum_congr rfl fun i _ => by simp [i.property]

private theorem matching_of_plucker {M : Sweep.Sq n R} {k : ℕ} {q : Perm n}
    (h : plucker M k q ≠ 0) : ∃ σ : Equiv.Perm (Prefix n k), ∀ i, M (q (σ i).val) i.val ≠ 0 := by
  classical
  contrapose! h
  unfold plucker
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := h σ
  have z := Finset.prod_eq_zero (s := Finset.univ) (f := fun j : Prefix n k => M (q (σ j).val) j.val)
    (Finset.mem_univ i) hi
  simp [Matrix.submatrix_apply, z]

theorem schubert_of_column_support (w : Perm n) (M : Sweep.Sq n R)
    (hs : ∀ i j, M i j ≠ 0 → i ≤ w j) : Schubert w M := by
  intro k q h r
  obtain ⟨σ, nz⟩ := matching_of_plucker h
  rw [prefixRank_sum, prefixRank_sum, ← Equiv.sum_comp σ (fun i : Prefix n k =>
    if (q i.val).val < r then (1:ℤ) else 0)]
  apply Finset.sum_le_sum
  intro i _
  have lt := hs _ _ (nz i)
  change (q (σ i).val).val ≤ (w i.val).val at lt
  split_ifs <;> omega

theorem oppSchubert_of_column_support (v : Perm n) (M : Sweep.Sq n R)
    (hs : ∀ i j, M i j ≠ 0 → v j ≤ i) : OppSchubert v M := by
  intro k q h r
  obtain ⟨σ, nz⟩ := matching_of_plucker h
  rw [prefixRank_sum, prefixRank_sum, ← Equiv.sum_comp σ (fun i : Prefix n k =>
    if (q i.val).val < r then (1:ℤ) else 0)]
  apply Finset.sum_le_sum
  intro i _
  have lt := hs _ _ (nz i)
  change (v i.val).val ≤ (q (σ i).val).val at lt
  split_ifs <;> omega

private theorem fixed_support (p : Perm n) (i j : Fin n)
    (h : flagChart p (fun _ => (0:R)) i j ≠ 0) : i = p j := by
  by_contra hn
  have ne : p.symm i ≠ j := by simpa [Equiv.symm_apply_eq] using hn
  simp [flagChart, ne] at h

theorem fixed_richardson [Nontrivial R] (p v w : Perm n) :
    Richardson v w (flagChart p (fun _ => (0:R))) ↔ Bruhat v p ∧ Bruhat p w := by
  refine ⟨chart_meets_only_interval, ?_⟩
  rintro ⟨hv, hw⟩
  have s := schubert_of_column_support (R := R) p _ (fun i j h => (fixed_support p i j h).le)
  have o := oppSchubert_of_column_support (R := R) p _ (fun i j h => (fixed_support p i j h).ge)
  exact ⟨fun k q h r => ((bruhat_iff_rankBelow _ _).mp hw k r).trans (s k q h r),
    fun k q h r => (o k q h r).trans ((bruhat_iff_rankBelow _ _).mp hv k r)⟩

theorem chart_nonempty_iff [Nontrivial R] (p v w : Perm n) :
    (∃ x : Sweep.Entry n → R, Richardson v w (flagChart p x)) ↔ Bruhat v p ∧ Bruhat p w :=
  ⟨fun ⟨_, h⟩ => chart_meets_only_interval h, fun h => ⟨_, (fixed_richardson p v w).mpr h⟩⟩

/-- Replacing the last pivot row in a principal minor extracts a single
affine coordinate, without division or a choice of row ordering. -/
theorem one_swap_plucker (p : Perm n) (x : Sweep.Entry n → R) {a b : Fin n} (hab : a < b) :
    plucker (flagChart p x) (a.val+1) (p * Equiv.swap a b) = x ⟨(a,b), hab⟩ := by
  let t : Prefix n (a.val+1) := ⟨a, Nat.lt_succ_self _⟩
  have row {i : Prefix n (a.val+1)} (hi : i ≠ t) : Equiv.swap a b i.val = i.val := by
    have ne : i.val ≠ a := fun e => hi (Subtype.ext e)
    have hle : i.val ≤ a := Nat.le_of_lt_succ i.property
    exact Equiv.swap_apply_of_ne_of_ne ne (hle.trans_lt hab).ne
  unfold plucker
  rw [det_of_isLowerTriangular]
  · rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ t)]
    · simp [t, Matrix.submatrix_apply, flagChart, hab]
    · intro i _ hi
      simp [Matrix.submatrix_apply, flagChart, row hi]
  · intro i j h
    have hj : j.val ≤ a := Nat.le_of_lt_succ j.property
    have h' : i.val < j.val := h
    have ne : i ≠ t := fun e => (h'.trans_le hj).ne (congrArg Subtype.val e)
    simp [Matrix.submatrix_apply, flagChart, row ne, h'.ne, h'.asymm]

theorem schubert_pivot_iff (p : Perm n) (x : Sweep.Entry n → R) :
    Schubert p (flagChart p x) ↔ ∀ e : Sweep.Entry n, p e.val.1 < p e.val.2 → x e = 0 := by
  constructor
  · intro s e he
    by_contra hn
    obtain ⟨⟨a,b⟩,hab⟩ := e
    let k := a.val+1
    let r := (p a).val+1
    have nz : plucker (flagChart p x) k (p * Equiv.swap a b) ≠ 0 :=
      (one_swap_plucker p x hab) ▸ hn
    have le := s k _ nz r
    have diff := prefixRank_swap_sub p hab he k r
    have ha : a.val < b.val := hab
    have hp : (p a).val < (p b).val := he
    simp [k,r,ha,hp] at diff
    dsimp [k,r] at le
    omega
  · intro h
    apply schubert_of_column_support
    intro i j nz
    by_contra! lt
    have ne : p.symm i ≠ j := fun e => lt.ne (by simpa using (congrArg p e).symm)
    by_cases hj : j < p.symm i
    · have eq := h ⟨(j, p.symm i), hj⟩ (by simpa using lt)
      exact nz (by simp [flagChart, hj, eq])
    · exact nz (by simp [flagChart, hj, ne])

theorem oppSchubert_pivot_iff (p : Perm n) (x : Sweep.Entry n → R) :
    OppSchubert p (flagChart p x) ↔ ∀ e : Sweep.Entry n, p e.val.2 < p e.val.1 → x e = 0 := by
  constructor
  · intro s e he
    by_contra hn
    obtain ⟨⟨a,b⟩,hab⟩ := e
    let k := a.val+1
    let r := (p b).val+1
    have nz : plucker (flagChart p x) k (p * Equiv.swap a b) ≠ 0 :=
      (one_swap_plucker p x hab) ▸ hn
    have le := s k _ nz r
    have diff := prefixRank_swap_sub (p * Equiv.swap a b) hab (by simpa using he) k r
    have ha : a.val < b.val := hab
    have hp : (p b).val < (p a).val := he
    simp [k,r,ha,hp,mul_assoc] at diff
    dsimp [k,r] at le
    omega
  · intro h
    apply oppSchubert_of_column_support
    intro i j nz
    by_contra! lt
    have ne : p.symm i ≠ j := fun e => lt.ne (by simpa using congrArg p e)
    by_cases hj : j < p.symm i
    · have eq := h ⟨(j, p.symm i), hj⟩ (by simpa using lt)
      exact nz (by simp [flagChart, hj, eq])
    · exact nz (by simp [flagChart, hj, ne])

variable {K : Type} [Field K]

/-- Expanding by rows gives the support part of Cauchy--Binet. Repeated
intermediate rows contribute zero by alternation. -/
theorem plucker_mul_support (G M : Sweep.Sq n R) (k : ℕ) (q : Perm n)
    (nz : plucker (G * M) k q ≠ 0) : ∃ t : Perm n, plucker M k t ≠ 0 ∧
      ∀ i : Prefix n k, G (q i.val) (t i.val) ≠ 0 := by
  classical
  let D := (Matrix.detRowAlternating : (Prefix n k → R) [⋀^Prefix n k]→ₗ[R] R).toMultilinearMap
  let v (i : Prefix n k) (s : Fin n) : Prefix n k → R := fun j => G (q i.val) s * M s j.val
  have eq : plucker (G * M) k q = D (fun i => ∑ s, v i s) := by
    change D _ = D _
    congr 1
    ext i j
    simp [v,Matrix.mul_apply]
  have exp := D.map_sum v
  obtain ⟨f, ne⟩ : ∃ f : Prefix n k → Fin n, D (fun i => v i (f i)) ≠ 0 := by
    by_contra! h
    exact nz (by rw [eq, exp, Finset.sum_eq_zero fun i _ => h i])
  let N := M.submatrix f (Subtype.val : Prefix n k → Fin n)
  have scalar : (∏ i, G (q i.val) (f i)) * N.det ≠ 0 := by
    rwa [← det_mul_column (fun i => G (q i.val) (f i)) N]
  have hn : N.det ≠ 0 := fun h => scalar (by rw [h, mul_zero])
  have inj : Function.Injective f := by
    intro i j h
    by_contra e
    exact hn (Matrix.det_zero_of_row_eq e (by change M (f i) ∘ Subtype.val = M (f j) ∘ Subtype.val; rw [h]))
  obtain ⟨t,ht⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : Prefix n k → Fin n) f Subtype.val_injective inj
  refine ⟨t, ?_, ?_⟩
  · simpa only [plucker, ht, N] using hn
  · intro i hi
    have z := Finset.prod_eq_zero (s := Finset.univ) (f := fun a : Prefix n k => G (q a.val) (f a))
      (Finset.mem_univ i) (ht i ▸ hi)
    exact scalar (by rw [z, zero_mul])

theorem schubert_mul_upper {G M : Sweep.Sq n R} (upper : G.IsUpperTriangular)
    {w : Perm n} (s : Schubert w M) : Schubert w (G * M) := by
  intro k q nz r
  obtain ⟨t,h,rows⟩ := plucker_mul_support G M k q nz
  apply (s k t h r).trans
  rw [prefixRank_sum, prefixRank_sum]
  apply Finset.sum_le_sum
  intro i _
  have lt : q i.val ≤ t i.val := le_of_not_gt fun h => rows i (upper h)
  change (q i.val).val ≤ (t i.val).val at lt
  split_ifs <;> omega

theorem oppSchubert_mul_lower {G M : Sweep.Sq n R} (lower : G.IsLowerTriangular)
    {v : Perm n} (s : OppSchubert v M) : OppSchubert v (G * M) := by
  intro k q nz r
  obtain ⟨t,h,rows⟩ := plucker_mul_support G M k q nz
  apply le_trans _ (s k t h r)
  rw [prefixRank_sum, prefixRank_sum]
  apply Finset.sum_le_sum
  intro i _
  have lt : t i.val ≤ q i.val := le_of_not_gt fun h => rows i (lower h)
  change (t i.val).val ≤ (q i.val).val at lt
  split_ifs <;> omega

/-- Every prefix of an invertible frame has a nonzero Plücker coordinate.
The row indices of an independent minor extend to a permutation. -/
theorem exists_nonzero_plucker {M : Sweep.Sq n K} (h : IsUnit M.det) (k : ℕ) :
    ∃ q : Perm n, plucker M k q ≠ 0 := by
  have eq : plucker (1 : Sweep.Sq n K) k 1 = 1 := by
    change ((1 : Sweep.Sq n K).submatrix (Subtype.val : Prefix n k → Fin n) Subtype.val).det = 1
    rw [Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  obtain ⟨q,hq,_⟩ := plucker_mul_support M⁻¹ M k 1 (by rw [Matrix.nonsing_inv_mul _ h,eq]; exact one_ne_zero)
  exact ⟨q,hq⟩

theorem bruhat_of_frame {M : Sweep.Sq n K} (hm : IsUnit M.det) {v w : Perm n}
    (h : Richardson v w M) : Bruhat v w := by
  apply (bruhat_iff_rankBelow _ _).mpr
  intro k r
  obtain ⟨q,nz⟩ := exists_nonzero_plucker hm k
  exact (h.1 k q nz r).trans (h.2 k q nz r)

/-- Right multiplication by an upper triangular frame change rescales every
minor of a fixed prefix by the same unit. -/
theorem plucker_mul_upper (M A : Sweep.Sq n R) (u : A.IsUpperTriangular) (k : ℕ) (q : Perm n) :
    plucker (M * A) k q = plucker M k q * ∏ i : Prefix n k, A i.val i.val := by
  let B : Matrix (Prefix n k) (Prefix n k) R := A.submatrix Subtype.val Subtype.val
  have ub : B.IsUpperTriangular := fun {i j} h => u (show j.val < i.val from h)
  have eq : (M * A).submatrix (fun i : Prefix n k => q i.val) Subtype.val =
      M.submatrix (fun i : Prefix n k => q i.val) Subtype.val * B := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun t : Fin n => t.val < k)]
    have hz : (∑ t : {t : Fin n // ¬ t.val < k}, M (q i.val) t.val * A t.val j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp [u (show j.val < t.val from Nat.lt_of_lt_of_le j.property (Nat.le_of_not_gt t.property))]
    rw [hz, add_zero]
    rfl
  unfold plucker
  rw [eq, det_mul, det_of_isUpperTriangular ub]
  rfl

theorem richardson_mul_upper_iff (M A : Sweep.Sq n R) (u : A.IsUpperTriangular)
    (ha : IsUnit A.det) (v w : Perm n) : Richardson v w (M * A) ↔ Richardson v w M := by
  have unit (i : Fin n) : IsUnit (A i i) := by
    have H : ∀ i, IsUnit (A i i) := by simpa [det_of_isUpperTriangular u] using ha
    exact H i
  have nz (k : ℕ) (q : Perm n) : plucker (M * A) k q ≠ 0 ↔ plucker M k q ≠ 0 := by
    rw [plucker_mul_upper _ _ u]
    have hu : IsUnit (∏ i : Prefix n k, A i.val i.val) := by simpa using fun i : Prefix n k => unit i.val
    exact not_congr hu.mul_left_eq_zero
  simp only [Richardson, Schubert, OppSchubert, nz]

/-- The jth pivot has been normalized, cleared from all later columns,
and chosen as the maximal nonzero row in the supplied row ordering. -/
private def PivotAt (order p : Perm n) (M : Sweep.Sq n K) (j : Fin n) : Prop :=
  M (p j) j = 1 ∧ (∀ t, j < t → M (p j) t = 0) ∧ ∀ r, order (p j) < order r → M r j = 0

private def clearStep (j : Fin n) (c : Fin n → K) : Sweep.Sq n K :=
  1 + Matrix.of fun i t => if i = j then c t else 0

private theorem mul_clearStep (M : Sweep.Sq n K) (j : Fin n) (c : Fin n → K) (i t : Fin n) :
    (M * clearStep j c) i t = M i t + M i j * c t := by
  rw [clearStep, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  simp [mul_ite]

private theorem pivot_stage (order : Perm n) (M : Sweep.Sq n K) (hm : IsUnit M.det) (k : ℕ) :
    ∃ (p : Perm n) (A : Sweep.Sq n K), A.IsUpperTriangular ∧ IsUnit A.det ∧
      ∀ j : Fin n, j.val < k → PivotAt order p (M * A) j := by
  classical
  induction k with
  | zero => exact ⟨1,1,Matrix.blockTriangular_one,by simp,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨p,A,ua,ha,prev⟩ := ih
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      let N := M * A
      have hn : IsUnit N.det := (det_mul M A) ▸ hm.mul ha
      let s := Finset.univ.filter fun r => N r j ≠ 0
      have non : s.Nonempty := by
        by_contra! h
        have z : N.col j = 0 := by
          funext i
          by_contra hc
          exact (Finset.notMem_empty i) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        exact (Matrix.linearIndependent_cols_of_det_ne_zero hn.ne_zero).ne_zero j z
      obtain ⟨r, hr, maximal⟩ := s.exists_max_image order non
      have nz : N r j ≠ 0 := (Finset.mem_filter.mp hr).2
      have maxrow (a : Fin n) (hi : order r < order a) : N a j = 0 := by
        by_contra ne
        exact hi.not_ge (maximal a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
      let b := p.symm r
      have unused : j ≤ b := by
        by_contra! h
        exact nz (by simpa [b,N] using (prev b h).2.1 j h)
      let q := p * Equiv.swap j b
      have qj : q j = r := by simp [q,b]
      have old (t : Fin n) (ht : t < j) : q t = p t := by
        simp [q, Equiv.swap_apply_of_ne_of_ne ht.ne (ht.trans_le unused).ne]
      let c : Fin n → K := fun t => if t < j then 0 else
        if t = j then (N r j)⁻¹ - 1 else -(N r t / N r j)
      let B := clearStep j c
      have ub : B.IsUpperTriangular := by
        intro a t h
        change t < a at h
        by_cases e : a = j
        · subst a; simp [B,clearStep,c,h,h.ne']
        · simp [B,clearStep,e,h.ne']
      have diag (t : Fin n) : B t t = if t = j then (N r j)⁻¹ else 1 := by
        by_cases e : t = j <;> simp [B,clearStep,c,e]
      have hb : IsUnit B.det := by
        rw [det_of_isUpperTriangular ub]
        exact (Finset.prod_ne_zero_iff.mpr fun t _ => by rw [diag]; split <;> simp [nz]).isUnit
      refine ⟨q,A * B,Matrix.BlockTriangular.mul ua ub,(det_mul A B) ▸ ha.mul hb,?_⟩
      rw [← Matrix.mul_assoc]
      intro t ht
      change PivotAt order q (N * B) t
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with before | here
      · have lt : t < j := before
        obtain ⟨d,l,m⟩ := prev t before
        unfold PivotAt
        rw [old t lt]
        simp only [B, mul_clearStep, c, if_pos lt, mul_zero, add_zero]
        exact ⟨d,fun a h => by simp [show N (p t) a = 0 from l a h, show N (p t) j = 0 from l j lt], m⟩
      · have e : t = j := Fin.ext here
        subst t
        unfold PivotAt
        rw [qj]
        simp only [B, mul_clearStep]
        refine ⟨?_,?_,?_⟩
        · simp [c, mul_sub, nz]
        · intro a h
          simp [c,h.asymm,h.ne',div_eq_mul_inv]
          ring_nf
          simp [nz]
        · intro a hi
          simp [maxrow a hi]
    · exact ⟨p,A,ua,ha, fun j _ => prev j (by omega)⟩

/-- Gaussian elimination covers every invertible frame by a pivot chart.
The row ordering can be reversed to obtain the opposite cells. -/
theorem exists_pivot_chart (order : Perm n) (M : Sweep.Sq n K) (hm : IsUnit M.det) :
    ∃ (p : Perm n) (x : Sweep.Entry n → K) (A : Sweep.Sq n K),
      A.IsUpperTriangular ∧ IsUnit A.det ∧ M * A = flagChart p x ∧
      ∀ i j, flagChart p x i j ≠ 0 → order i ≤ order (p j) := by
  obtain ⟨p,A,ua,ha,h⟩ := pivot_stage order M hm n
  let N := M * A
  let x : Sweep.Entry n → K := fun e => N (p e.val.2) e.val.1
  have eq : N = flagChart p x := by
    ext i j
    rcases lt_trichotomy j (p.symm i) with lt | e | lt
    · simp [flagChart,lt,x]
    · subst j
      simpa [flagChart,N] using (h (p.symm i) (p.symm i).isLt).1
    · simpa [flagChart,lt.asymm,lt.ne,N] using (h (p.symm i) (p.symm i).isLt).2.1 j lt
  exact ⟨p,x,A,ua,ha,eq,fun i j nz => le_of_not_gt fun lt =>
    nz (eq ▸ (h j j.isLt).2.2 i lt)⟩

/-- The upper triangular double coset, allowing singular frames in its
polynomial parametrization. The column permutation sends column j to p j. -/
def orbitMatrix (p : Perm n) (H V : Sweep.Sq n R) : Sweep.Sq n R :=
  H.submatrix id p * V

abbrev FrameVars (n : ℕ) := Fin n × Fin n

def frameValue {A : Type} [CommRing A] [Algebra K A] (M : Sweep.Sq n A) :
    MvPolynomial (FrameVars n) K →ₐ[K] A := MvPolynomial.aeval (fun e => M e.1 e.2)

private theorem map_frameValue {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (M : Sweep.Sq n A) (g : MvPolynomial (FrameVars n) K) :
    f (frameValue M g) = frameValue (f.mapMatrix M) g := by
  exact DFunLike.congr_fun (show f.comp (frameValue M) = frameValue (f.mapMatrix M) by ext; simp [frameValue]) g

private theorem map_transvection_matrix {A : Type} [CommRing A] (f : R →+* A) (a b : Fin n) (x : R) :
    f.mapMatrix (transvection a b x) = transvection a b (f x) := by
  rw [Matrix.transvection, map_add, map_one]
  exact congrArg (fun M => 1 + M) (Matrix.map_single a b x f)

private theorem cover_curve (H : Sweep.Sq n K) (p : Perm n) {a b : Fin n} (ab : a < b)
    {t : K} (nt : t ≠ 0) :
    let V := Matrix.diagonal (fun j => if j = a then t else if j = b then -t⁻¹ else 1) +
      (Matrix.single a b 1 : Sweep.Sq n K)
    H.submatrix id p * transvection b a t =
      orbitMatrix (p * Equiv.swap a b) (H * transvection (p a) (p b) t⁻¹) V := by
  dsimp only
  unfold orbitMatrix
  rw [Matrix.mul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, Equiv.Perm.mul_apply, id_eq]
  have ne := p.injective.ne ab.ne
  rcases eq_or_ne j a with rfl | ja
  · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ ab.ne,
      Matrix.mul_transvection_apply_same]
    ring_nf
    simp [nt]
  · rcases eq_or_ne j b with rfl | jb
    · simp [ja, Matrix.mul_transvection_apply_of_ne _ _ _ _ ja,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ ne]
      ring
    · have hpb := p.injective.ne jb
      simp [ja,jb,Equiv.swap_apply_of_ne_of_ne ja jb,Matrix.mul_single_apply_of_ne _ _ _ _ _ jb,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ ja,Matrix.mul_transvection_apply_of_ne _ _ _ _ hpb]

def vanishesOnOrbit (p : Perm n) (g : MvPolynomial (FrameVars n) K) : Prop :=
  ∀ H V : Sweep.Sq n K, H.IsUpperTriangular → V.IsUpperTriangular → frameValue (orbitMatrix p H V) g = 0

theorem vanishesOnOrbit_cover [Infinite K] {p q : Perm n} (edge : BruhatCover p q)
    {g : MvPolynomial (FrameVars n) K} (v : vanishesOnOrbit q g) : vanishesOnOrbit p g := by
  obtain ⟨a,b,ab,rfl,len⟩ := edge
  have up := BruhatCover.ascending ab rfl len
  intro H V hH hV
  let C := Polynomial.C (R := K)
  let N := (C.mapMatrix (H.submatrix id p) * transvection b a Polynomial.X) * C.mapMatrix V
  let f := frameValue N g
  have ev (t : K) : f.eval t = frameValue ((H.submatrix id p * transvection b a t) * V) g := by
    let e := Polynomial.aeval (R := K) t
    have eq (A : Sweep.Sq n K) : e.toRingHom.mapMatrix (C.mapMatrix A) = A := by ext; simp [C,e]
    change e (frameValue N g) = _
    rw [map_frameValue]
    unfold N
    change frameValue (e.toRingHom.mapMatrix _) g = _
    rw [map_mul, map_mul, eq, eq, map_transvection_matrix]
    simp [e]
  have zero : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0:K)).infinite_compl.mono
    intro t ht
    have nt : t ≠ 0 := ht
    change f.eval t = 0
    rw [ev,cover_curve H p ab nt,orbitMatrix,Matrix.mul_assoc]
    apply v
    · exact Matrix.BlockTriangular.mul hH (Matrix.blockTriangular_transvection (by exact up.le) _)
    · apply Matrix.BlockTriangular.mul _ hV
      exact Matrix.BlockTriangular.add (Matrix.blockTriangular_diagonal _)
        (Matrix.blockTriangular_single (by exact ab.le) _)
  simpa [f, orbitMatrix] using (ev 0).symm.trans (by rw [zero]; simp)

theorem vanishesOnOrbit_bruhat [Infinite K] {p w : Perm n} (h : Bruhat p w)
    {g : MvPolynomial (FrameVars n) K} (v : vanishesOnOrbit w g) : vanishesOnOrbit p g := by
  induction h with
  | refl => exact v
  | tail _ e ih => exact ih (vanishesOnOrbit_cover e v)

theorem schubert_frame_closure [Infinite K] {M : Sweep.Sq n K} (hm : IsUnit M.det) {w : Perm n}
    (h : Schubert w M) {g : MvPolynomial (FrameVars n) K} (v : vanishesOnOrbit w g) :
    frameValue M g = 0 := by
  obtain ⟨p,x,A,ua,ha,eq,support⟩ := exists_pivot_chart 1 M hm
  let N := flagChart p x
  have sp (k : ℕ) : plucker M k p ≠ 0 := by
    intro hz
    have e := plucker_mul_upper M A ua k p
    rw [eq,flagChart_pivot,hz,zero_mul] at e
    exact one_ne_zero e
  have hp := (bruhat_iff_rankBelow p w).mpr (fun k r => h k p (sp k) r)
  let H := N.submatrix id p.symm
  have hu : H.IsUpperTriangular := by
    intro i j lt
    by_contra nz
    have le := support i (p.symm j) nz
    simpa using lt.not_ge (show i ≤ j by simpa using le)
  let := Matrix.invertibleOfIsUnitDet A ha
  have hv := vanishesOnOrbit_bruhat hp v H A⁻¹ hu (Matrix.blockTriangular_inv_of_blockTriangular ua)
  have he : H.submatrix id p = N := by ext; simp [H]
  rwa [orbitMatrix, he, show N = M * A from eq.symm, Matrix.mul_nonsing_inv_cancel_right _ _ ha] at hv

private def triangularVariables {B : Type} [Zero B] (x : FrameVars n → B) : Sweep.Sq n B :=
  fun i j => if i ≤ j then x (i,j) else 0

private theorem variables_upper {B : Type} [Zero B] (x : FrameVars n → B) :
    (triangularVariables x).IsUpperTriangular := fun {_ _} h => if_neg (not_le_of_gt h)

private theorem variables_of_upper (H : Sweep.Sq n R) (u : H.IsUpperTriangular) :
    triangularVariables (fun e => H e.1 e.2) = H := by
  ext i j
  by_cases le : i ≤ j
  · simp [triangularVariables,le]
  · simp [triangularVariables,le,u (lt_of_not_ge le)]

abbrev OrbitVars (n : ℕ) := FrameVars n ⊕ FrameVars n

def genericOrbit (K : Type) [Field K] (p : Perm n) : Sweep.Sq n (MvPolynomial (OrbitVars n) K) :=
  orbitMatrix p (triangularVariables (fun e => MvPolynomial.X (.inl e)))
    (triangularVariables (fun e => MvPolynomial.X (.inr e)))

private theorem genericOrbit_eval (p : Perm n) (x : OrbitVars n → K) :
    (MvPolynomial.aeval x).mapMatrix (genericOrbit K p) =
      orbitMatrix p (triangularVariables (x ∘ Sum.inl)) (triangularVariables (x ∘ Sum.inr)) := by
  have eq (s : FrameVars n → OrbitVars n) : (MvPolynomial.aeval (R := K) x).mapMatrix
      (triangularVariables (fun e => MvPolynomial.X (s e))) = triangularVariables (x ∘ s) := by
    ext i j
    by_cases h : i ≤ j <;> simp [triangularVariables,h]
  unfold genericOrbit orbitMatrix
  change (MvPolynomial.aeval x).toRingHom.mapMatrix _ = _
  rw [map_mul]
  congr 1
  · exact congrArg (fun M : Sweep.Sq n K => M.submatrix id p) (eq Sum.inl)
  · exact eq Sum.inr

theorem orbit_kernel [Infinite K] (p : Perm n) (g : MvPolynomial (FrameVars n) K) :
    frameValue (genericOrbit K p) g = 0 ↔ vanishesOnOrbit p g := by
  constructor
  · intro h H V hu vu
    let x := Sum.elim (fun e : FrameVars n => H e.1 e.2) (fun e : FrameVars n => V e.1 e.2)
    have eq := map_frameValue (MvPolynomial.aeval x) (genericOrbit K p) g
    rw [h,map_zero,genericOrbit_eval] at eq
    simpa [x, Function.comp_def, variables_of_upper _ hu, variables_of_upper _ vu] using eq.symm
  · intro h
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.aeval x _ = MvPolynomial.aeval x _
    rw [map_frameValue,genericOrbit_eval,map_zero]
    exact h _ _ (variables_upper _) (variables_upper _)

theorem orbit_schubert (p : Perm n) (H V : Sweep.Sq n R) (u : H.IsUpperTriangular)
    (v : V.IsUpperTriangular) : Schubert p (orbitMatrix p H V) := by
  have s := schubert_of_column_support p (H.submatrix id p) fun i j ne =>
    le_of_not_gt fun lt => ne (u lt)
  intro k q nz r
  apply s k q _ r
  intro z
  exact nz (by rw [orbitMatrix,plucker_mul_upper _ _ v,z,zero_mul])

/-- The reduced ideal of the ordinary Schubert locus of invertible frames
is exactly the prime kernel of the polynomial upper double-coset map. -/
theorem schubert_frame_kernel [Infinite K] (w : Perm n) (g : MvPolynomial (FrameVars n) K) :
    (∀ M : Sweep.Sq n K, IsUnit M.det → Schubert w M → frameValue M g = 0) ↔
      frameValue (genericOrbit K w) g = 0 := by
  refine ⟨?_,fun h _ hm hs => schubert_frame_closure hm hs ((orbit_kernel w g).mp h)⟩
  intro h
  let T := genericOrbit K w
  have nz : T.det ≠ 0 := by
    let x : OrbitVars n → K := Sum.elim (fun e => (1 : Sweep.Sq n K) e.1 e.2)
      (fun e => (1 : Sweep.Sq n K) e.1 e.2)
    have unit : IsUnit ((MvPolynomial.aeval x).mapMatrix T).det := by
      rw [show (MvPolynomial.aeval x).mapMatrix T = _ from genericOrbit_eval w x]
      change IsUnit (orbitMatrix w (triangularVariables (fun e => (1 : Sweep.Sq n K) e.1 e.2))
        (triangularVariables (fun e => (1 : Sweep.Sq n K) e.1 e.2))).det
      rw [variables_of_upper _ Matrix.blockTriangular_one,orbitMatrix,Matrix.mul_one,det_permute',det_one,mul_one]
      exact (Equiv.Perm.sign w).isUnit.map (Int.castRingHom K)
    intro z
    rw [← AlgHom.map_det, z, map_zero] at unit
    exact not_isUnit_zero unit
  have mult : T.det * frameValue T g = 0 := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.aeval (R := K) x
    change e _ = e _
    rw [map_mul,map_zero,map_frameValue,AlgHom.map_det]
    by_cases z : (e.mapMatrix T).det = 0
    · rw [z,zero_mul]
    · have act : Schubert w (e.mapMatrix T) := (genericOrbit_eval w x) ▸ orbit_schubert w _ _
        (variables_upper _) (variables_upper _)
      rw [h _ (isUnit_iff_ne_zero.mpr z) act,mul_zero]
  exact (mul_eq_zero.mp mult).resolve_left nz

def schubertFrameIdeal (K : Type) [Field K] (w : Perm n) : Ideal (MvPolynomial (FrameVars n) K) :=
  MvPolynomial.vanishingIdeal K {x : FrameVars n → K | let M : Sweep.Sq n K := Function.curry x
    IsUnit M.det ∧ Schubert w M}

theorem schubertFrameIdeal_prime [Infinite K] (w : Perm n) : (schubertFrameIdeal K w).IsPrime := by
  have eq : schubertFrameIdeal K w = RingHom.ker (frameValue (K := K) (genericOrbit K w)).toRingHom := by
    ext f
    change f ∈ schubertFrameIdeal K w ↔ frameValue (genericOrbit K w) f = 0
    rw [← schubert_frame_kernel]
    exact ⟨fun h M hm hs => h (fun e => M e.1 e.2) ⟨hm,hs⟩,fun h x hx => h (Matrix.of (Function.curry x)) hx.1 hx.2⟩
  rw [eq]
  exact RingHom.ker_isPrime _

private theorem reversed_rank (p : Perm n) (k r : ℕ) :
    prefixRank (Fin.revPerm * p) k r + prefixRank p k (n-r) = Fintype.card (Prefix n k) := by
  rw [prefixRank_sum, prefixRank_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Prefix n k, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (if (p i.val).rev.val < r then (1:ℤ) else 0) + _ = 1
      rw [Fin.val_rev]
      have := (p i.val).isLt
      split_ifs <;> omega
    _ = _ := by simp

theorem oppSchubert_reversed (p : Perm n) (M : Sweep.Sq n R) :
    OppSchubert p M ↔ Schubert (Fin.revPerm * p) (M.submatrix Fin.rev id) := by
  have coord (k : ℕ) (q : Perm n) :
      plucker (M.submatrix Fin.rev id) k q = plucker M k (Fin.revPerm * q) := rfl
  have inv (q : Perm n) : Fin.revPerm * (Fin.revPerm * q) = q := by ext; simp [Fin.revPerm]
  constructor
  · intro ho k q h r
    rw [coord] at h
    have le := ho k _ h (n-r)
    have a := reversed_rank (Fin.revPerm * q) k r
    rw [inv] at a
    have b := reversed_rank p k r
    omega
  · intro hs k q h r
    have nz : plucker (M.submatrix Fin.rev id) k (Fin.revPerm * q) ≠ 0 := by rwa [coord,inv]
    by_cases hr : r ≤ n
    · have le := hs k _ nz (n-r)
      have a := reversed_rank p k (n-r)
      have b := reversed_rank q k (n-r)
      rw [Nat.sub_sub_self hr] at a b
      omega
    · simp [prefixRank,fun i : Fin n => show i.val < r from i.isLt.trans (lt_of_not_ge hr)]

def oppFrameIdeal (K : Type) [Field K] (v : Perm n) : Ideal (MvPolynomial (FrameVars n) K) :=
  MvPolynomial.vanishingIdeal K {x : FrameVars n → K | let M : Sweep.Sq n K := Function.curry x
    IsUnit M.det ∧ OppSchubert v M}

theorem oppFrameIdeal_prime [Infinite K] (v : Perm n) : (oppFrameIdeal K v).IsPrime := by
  let rev := fun e : FrameVars n => (e.1.rev,e.2)
  let P := schubertFrameIdeal K (Fin.revPerm * v)
  have changeFrame (M : Sweep.Sq n K) : IsUnit M.det ↔ IsUnit (M.submatrix Fin.rev id).det := by
    have eq := Matrix.det_permute (R := K) Fin.revPerm M
    have u := (Equiv.Perm.sign (@Fin.revPerm n)).isUnit.map (Int.castRingHom K)
    change IsUnit M.det ↔ IsUnit (M.submatrix Fin.revPerm id).det
    rw [eq, IsUnit.mul_iff]
    exact ⟨fun h => ⟨u,h⟩,And.right⟩
  have eq : oppFrameIdeal K v = P.comap (MvPolynomial.rename rev).toRingHom := by
    ext f
    change (∀ x : FrameVars n → K, IsUnit (Matrix.of (Function.curry x)).det ∧
        OppSchubert v (Function.curry x) → MvPolynomial.aeval x f = 0) ↔
      ∀ y : FrameVars n → K, IsUnit (Matrix.of (Function.curry y)).det ∧
        Schubert (Fin.revPerm * v) (Function.curry y) → MvPolynomial.aeval y (MvPolynomial.rename rev f) = 0
    constructor
    · intro h y hy
      rw [MvPolynomial.aeval_rename]
      apply h
      refine ⟨(changeFrame _).mp hy.1, (oppSchubert_reversed _ _).mpr ?_⟩
      have e : (Matrix.of (Function.curry (y ∘ rev))).submatrix Fin.rev id = Matrix.of (Function.curry y) := by
        ext i j
        simp [Function.curry,rev]
      exact e ▸ hy.2
    · intro h x hx
      have hy := h (x ∘ rev) ⟨(changeFrame _).mp hx.1,(oppSchubert_reversed _ _).mp hx.2⟩
      rw [MvPolynomial.aeval_rename] at hy
      simpa [rev,Function.comp_def] using hy
  rw [eq]
  have : P.IsPrime := schubertFrameIdeal_prime _
  infer_instance

/-- The product of two irreducible point loci over the very same ground
field is irreducible. Fixing either group of coordinates reduces each
polynomial to a polynomial on the other factor. -/
theorem product_locus_prime {ι κ : Type} (S : Set (ι → K)) (T : Set (κ → K))
    (p : (MvPolynomial.vanishingIdeal K S).IsPrime) (q : (MvPolynomial.vanishingIdeal K T).IsPrime) :
    (MvPolynomial.vanishingIdeal K {z : ι ⊕ κ → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}).IsPrime := by
  classical
  let I := MvPolynomial.vanishingIdeal K {z : ι ⊕ κ → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}
  have mem (f : MvPolynomial (ι ⊕ κ) K) : f ∈ I ↔
      ∀ x ∈ S, ∀ y ∈ T, MvPolynomial.aeval (Sum.elim x y) f = 0 := by
    constructor
    · exact fun h x hx y hy => h _ ⟨hx,hy⟩
    · intro h z hz
      have eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
      exact eq ▸ h _ hz.1 _ hz.2
  have inhabited {α : Type} {V : Set (α → K)} (h : (MvPolynomial.vanishingIdeal K V).IsPrime) : V.Nonempty := by
    by_contra! e
    rw [e,MvPolynomial.vanishingIdeal_empty] at h
    exact h.ne_top rfl
  obtain ⟨x₀,hx₀⟩ := inhabited p
  obtain ⟨y₀,hy₀⟩ := inhabited q
  change I.IsPrime
  refine ⟨fun e => one_ne_zero ((map_one _).symm.trans ((mem 1).mp (e ▸ Submodule.mem_top) x₀ hx₀ y₀ hy₀)),?_⟩
  intro f g h
  by_cases hf : f ∈ I
  · exact Or.inl hf
  · right
    rw [mem] at hf ⊢
    push Not at hf
    obtain ⟨a,ha,b,hb,ab⟩ := hf
    let atX (x : ι → K) := MvPolynomial.aeval (R := K) (Sum.elim (MvPolynomial.C ∘ x) (MvPolynomial.X (R := K) (σ := κ)))
    let atY (y : κ → K) := MvPolynomial.aeval (R := K) (Sum.elim (MvPolynomial.X (R := K) (σ := ι)) (MvPolynomial.C ∘ y))
    have evX (x : ι → K) (y : κ → K) : (MvPolynomial.aeval y).comp (atX x) = MvPolynomial.aeval (Sum.elim x y) := by
      ext i; cases i <;> simp [atX]
    have evY (x : ι → K) (y : κ → K) : (MvPolynomial.aeval x).comp (atY y) = MvPolynomial.aeval (Sum.elim x y) := by
      ext i; cases i <;> simp [atY]
    intro x hx y hy
    have prod : atY b f * atY y g ∈ MvPolynomial.vanishingIdeal K S := by
      intro s hs
      rw [map_mul]
      by_cases z : MvPolynomial.aeval s (atY b f) = 0
      · rw [z,zero_mul]
      · have row : atX s f * atX s g ∈ MvPolynomial.vanishingIdeal K T := by
          intro t ht
          exact (congrArg (fun e : MvPolynomial (ι ⊕ κ) K →ₐ[K] K => e (f*g)) (evX s t)).trans
            ((mem (f*g)).mp h s hs t ht) |> fun e => by simpa [AlgHom.comp_apply] using e
        have non : atX s f ∉ MvPolynomial.vanishingIdeal K T := fun e => z
          ((DFunLike.congr_fun (evY s b) f).trans ((DFunLike.congr_fun (evX s b) f).symm.trans (e b hb)))
        have gz := (q.mem_or_mem row).resolve_left non
        rw [show MvPolynomial.aeval s (atY y g) = 0 from (DFunLike.congr_fun (evY s y) g).trans
          ((DFunLike.congr_fun (evX s y) g).symm.trans (gz y hy)),mul_zero]
    have non : atY b f ∉ MvPolynomial.vanishingIdeal K S := fun e => ab
      ((DFunLike.congr_fun (evY a b) f).symm.trans (e a ha))
    exact (DFunLike.congr_fun (evY x y) g).symm.trans ((p.mem_or_mem prod).resolve_left non x hx)

theorem independent_frames_prime [Infinite K] (w v : Perm n) :
    (MvPolynomial.vanishingIdeal K {z : OrbitVars n → K |
      let M : Sweep.Sq n K := Function.curry (z ∘ Sum.inl)
      let N : Sweep.Sq n K := Function.curry (z ∘ Sum.inr)
      (IsUnit M.det ∧ Schubert w M) ∧ (IsUnit N.det ∧ OppSchubert v N)}).IsPrime :=
  product_locus_prime _ _ (schubertFrameIdeal_prime w) (oppFrameIdeal_prime v)

private theorem mixed_one_det (M : Sweep.Sq n R) (p : Perm n) (k : ℕ) :
    (mixed (M.submatrix p id) 1 k).det = plucker M k p := by
  let c := fun j : Fin n => j.val < k
  rw [Matrix.twoBlockTriangular_det' _ c]
  · have eq : (mixed (M.submatrix p id) 1 k).toSquareBlockProp (fun j => ¬ c j) = 1 := by
      ext i j
      simp [toSquareBlockProp, mixed, show ¬ j.val.val < k from j.property, Matrix.one_apply, Subtype.ext_iff]
    rw [eq, det_one, mul_one]
    unfold plucker
    congr 1
    ext i j
    simp [toSquareBlockProp, mixed, show j.val.val < k from j.property]
  · intro i hi j hj
    have ne : i ≠ j := fun e => hj (e ▸ hi)
    simp [mixed, show ¬ j.val < k from hj, ne]

/-- A frame belongs to the p chart precisely when its leading p minors
are nonzero. Its normalized representative is unique in that chart. -/
theorem flagChart_open_iff (M : Sweep.Sq n K) (hm : IsUnit M.det) (p : Perm n) :
    (∀ k, plucker M k p ≠ 0) ↔
      ∃ x : Sweep.Entry n → K, ∃ A : Sweep.Sq n K, A.IsUpperTriangular ∧ IsUnit A.det ∧
        M * A = flagChart p x := by
  constructor
  · intro h
    let N := M.submatrix p id
    have hn : IsUnit N.det := by
      rw [show N = _ from rfl, det_permute]
      exact ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm
    have hd : IsUnit (oppositeDelta N 1) := (oppositeDelta_unit _ _).mpr
      ⟨hn, fun j => (mixed_one_det M p j.val) ▸ (h j.val).isUnit⟩
    let U := upperChange N 1
    let L := lowerChange N 1
    have eq : N * U = L := by simpa [adaptedFrame, U, L] using adaptedFrame_eq_lower N 1 hd
    have lu : L.IsLowerTriangular := lowerChange_shape N 1
    have du : IsUnit L.det := (opposite_straightening N 1 hd).2.2.2.1
    have di : ∀ i, IsUnit (L i i) := by
      simpa [det_of_isLowerTriangular L lu, Finset.prod_ne_zero_iff] using du
    let D : Sweep.Sq n K := Matrix.diagonal fun i => (L i i)⁻¹
    have da : IsUnit D.det := by
      simpa [D, Matrix.det_diagonal, Finset.prod_ne_zero_iff] using fun i => (di i).inv
    have mat : N * (U * D) = L * D := by rw [← Matrix.mul_assoc, eq]
    let x : Sweep.Entry n → K := fun e => (L * D) e.val.2 e.val.1
    refine ⟨x, U * D, Matrix.BlockTriangular.mul (fun {i j} hij => (upperChange_shape N 1).2 i j hij)
      (Matrix.blockTriangular_diagonal _), ?_, ?_⟩
    · rw [det_mul, upperChange_det, one_mul]
      exact da
    · ext i j
      have entry := congrFun (congrFun mat (p.symm i)) j
      have e : (M * (U * D)) i j = (L * D) (p.symm i) j := by
        simpa [Matrix.mul_apply, N] using entry
      rw [e]
      rcases lt_trichotomy j (p.symm i) with hj | hj | hj
      · simp [flagChart, hj, x]
      · subst j
        simp [flagChart, D, (di _).ne_zero]
      · have z : L (p.symm i) j = 0 := lu hj
        simp [flagChart, hj.asymm, hj.ne, D, z]
  · rintro ⟨x,A,ua,_,e⟩ k z
    have eq := plucker_mul_upper M A ua k p
    rw [e, flagChart_pivot, z, zero_mul] at eq
    exact one_ne_zero eq

theorem flagChart_extract (M A : Sweep.Sq n K) (p : Perm n) (x : Sweep.Entry n → K)
    (ua : A.IsUpperTriangular) (eq : M * A = flagChart p x) (e : Sweep.Entry n) :
    x e = plucker M (e.val.1.val+1) (p * Equiv.swap e.val.1 e.val.2) /
      plucker M (e.val.1.val+1) p := by
  let k := e.val.1.val+1
  have pivot := plucker_mul_upper M A ua k p
  have swap := plucker_mul_upper M A ua k (p * Equiv.swap e.val.1 e.val.2)
  rw [eq, flagChart_pivot] at pivot
  rw [eq, one_swap_plucker _ _ e.property] at swap
  have nz : plucker M k p ≠ 0 := by
    intro h
    simp [h] at pivot
  apply (eq_div_iff nz).mpr
  change x e * plucker M k p = _
  rw [swap, mul_assoc, mul_comm _ (plucker M k p), ← pivot, mul_one]

def chartIdeal (K : Type) [Field K] (p v w : Perm n) : Ideal (MvPolynomial (Sweep.Entry n) K) :=
  MvPolynomial.vanishingIdeal K {x : Sweep.Entry n → K | Richardson v w (flagChart p x)}

theorem chartIdeal_eq_top_iff (p v w : Perm n) :
    chartIdeal K p v w = ⊤ ↔ ¬ (Bruhat v p ∧ Bruhat p w) := by
  constructor
  · intro h hv
    have mem : (1 : MvPolynomial (Sweep.Entry n) K) ∈ chartIdeal K p v w := h ▸ Submodule.mem_top
    obtain ⟨x,hx⟩ := (chart_nonempty_iff (R := K) p v w).mpr hv
    exact one_ne_zero ((map_one _).symm.trans (mem x hx))
  · intro h
    have e : {x : Sweep.Entry n → K | Richardson v w (flagChart p x)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx => h (chart_meets_only_interval hx)
    rw [chartIdeal, e, MvPolynomial.vanishingIdeal_empty]

/-- All forbidden Plücker coordinates, evaluated symbolically on the pivot chart. -/
def minorIdeal (K : Type) [Field K] (p v w : Perm n) : Ideal (MvPolynomial (Sweep.Entry n) K) :=
  Ideal.span {f | ∃ k q, (∃ r, prefixRank q k r < prefixRank w k r ∨
    prefixRank v k r < prefixRank q k r) ∧ f = plucker (flagChart p MvPolynomial.X) k q}

theorem aeval_plucker (p q : Perm n) (x : Sweep.Entry n → K) (k : ℕ) :
    MvPolynomial.aeval x (plucker (flagChart p (MvPolynomial.X (R := K))) k q) =
      plucker (flagChart p x) k q := by
  unfold plucker
  rw [AlgHom.map_det]
  congr 1
  ext i j
  by_cases h : j.val < p.symm (q i.val) <;> by_cases he : p.symm (q i.val) = j.val <;>
    simp [Matrix.submatrix_apply, flagChart, h, he]

theorem minorIdeal_zeroLocus (p v w : Perm n) :
    MvPolynomial.zeroLocus K (minorIdeal K p v w) = {x | Richardson v w (flagChart p x)} := by
  rw [minorIdeal, MvPolynomial.zeroLocus_span]
  ext x
  constructor
  · intro h
    have le (k : ℕ) (q : Perm n) (nz : plucker (flagChart p x) k q ≠ 0) (r : ℕ) :
        prefixRank w k r ≤ prefixRank q k r ∧ prefixRank q k r ≤ prefixRank v k r := by
      by_contra! hle
      exact nz ((aeval_plucker p q x k).symm.trans (h _ ⟨k,q,⟨r,by omega⟩,rfl⟩))
    exact ⟨fun k q nz r => (le k q nz r).1, fun k q nz r => (le k q nz r).2⟩
  · rintro ⟨hs,ho⟩ f ⟨k,q,⟨r,bad⟩,rfl⟩
    rw [aeval_plucker]
    by_contra nz
    exact bad.elim (not_lt_of_ge (hs k q nz r)) (not_lt_of_ge (ho k q nz r))

theorem chartIdeal_eq_radical [IsAlgClosed K] (p v w : Perm n) :
    chartIdeal K p v w = (minorIdeal K p v w).radical := by
  rw [chartIdeal, ← minorIdeal_zeroLocus, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]

/-- Masked variables give the full coordinate ring of any coordinate subspace. -/
def coordinateMap {ι : Type} (K : Type) [Field K] (free : ι → Prop) [DecidablePred free] :
    MvPolynomial ι K →ₐ[K] MvPolynomial (Subtype free) K :=
  MvPolynomial.aeval fun i => if h : free i then MvPolynomial.X ⟨i,h⟩ else 0

def coordinatePoint {ι : Type} (free : ι → Prop) [DecidablePred free] (x : Subtype free → R)
    (i : ι) : R := if h : free i then x ⟨i,h⟩ else 0

theorem coordinateMap_surjective {ι : Type} (free : ι → Prop) [DecidablePred free] :
    Function.Surjective (coordinateMap K free) := by
  have eq : (coordinateMap K free).comp (MvPolynomial.rename Subtype.val) = AlgHom.id K _ := by
    ext i
    simp [coordinateMap, i.property]
  exact fun f => ⟨MvPolynomial.rename Subtype.val f, DFunLike.congr_fun eq f⟩

theorem coordinateIdeal_eq_kernel {ι : Type} [Infinite K] (free : ι → Prop) [DecidablePred free] :
    MvPolynomial.vanishingIdeal K {x : ι → K | ∀ i, ¬ free i → x i = 0} =
      RingHom.ker (coordinateMap K free).toRingHom := by
  have comp (x : Subtype free → K) : (MvPolynomial.aeval x).comp (coordinateMap K free) =
      MvPolynomial.aeval (coordinatePoint free x) := by
    ext i
    by_cases h : free i <;> simp [coordinateMap, coordinatePoint, h]
  ext f
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    have e := DFunLike.congr_fun (comp x) f
    have z := h (coordinatePoint free x) (fun i hi => by simp [coordinatePoint, hi])
    simpa using e.trans z
  · intro h x hx
    have eq : coordinatePoint free (fun i => x i.val) = x := by
      funext i
      by_cases hi : free i
      · simp [coordinatePoint, hi]
      · simp [coordinatePoint, hi, hx i hi]
    have e := DFunLike.congr_fun (comp (fun i => x i.val)) f
    rw [eq] at e
    change coordinateMap K free f = 0 at h
    simp [← e, AlgHom.comp_apply, h]

theorem coordinate_locus_prime_dim {ι : Type} [Infinite K] (free : ι → Prop) [DecidablePred free]
    [Fintype (Subtype free)] :
    let P := MvPolynomial.vanishingIdeal K {x : ι → K | ∀ i, ¬ free i → x i = 0}
    P.IsPrime ∧ Algebra.trdeg K (MvPolynomial ι K ⧸ P) = Fintype.card (Subtype free) := by
  dsimp only
  rw [coordinateIdeal_eq_kernel]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective (coordinateMap_surjective (K := K) free)).trdeg_eq.trans (by
    simp [MvPolynomial.trdeg_of_isDomain])

abbrev Inversion (p : Perm n) (e : Sweep.Entry n) : Prop := p e.val.2 < p e.val.1

theorem inversion_count (p : Perm n) :
    Fintype.card {e : Sweep.Entry n // Inversion p e} = inversionLength p := by
  classical
  let e : {a : Sweep.Entry n // Inversion p a} ≃ ↥(inversions p) :=
    { toFun := fun a => ⟨a.val.val, (mem_inversions _ _).mpr ⟨a.val.property, a.property⟩⟩
      invFun := fun a => ⟨⟨a.val, ((mem_inversions _ _).mp a.property).1⟩,
        ((mem_inversions _ _).mp a.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans ((Fintype.card_coe (inversions p)).trans (inversionLength_eq_card p).symm)

theorem schubert_cell_prime_dim [Infinite K] (p : Perm n) :
    let P := MvPolynomial.vanishingIdeal K {x : Sweep.Entry n → K | Schubert p (flagChart p x)}
    P.IsPrime ∧ Algebra.trdeg K (MvPolynomial (Sweep.Entry n) K ⧸ P) = inversionLength p := by
  classical
  have eq : {x : Sweep.Entry n → K | Schubert p (flagChart p x)} =
      {x | ∀ e, ¬ Inversion p e → x e = 0} := by
    ext x
    rw [Set.mem_ofPred, schubert_pivot_iff]
    exact forall_congr' fun e => by
      have ne := p.injective.ne e.property.ne
      simp [Inversion, le_iff_lt_or_eq, ne]
  dsimp only
  rw [eq, ← inversion_count]
  exact coordinate_locus_prime_dim (Inversion p)

theorem opposite_cell_prime_dim [Infinite K] (p : Perm n) :
    let P := MvPolynomial.vanishingIdeal K {x : Sweep.Entry n → K | OppSchubert p (flagChart p x)}
    P.IsPrime ∧ Algebra.trdeg K (MvPolynomial (Sweep.Entry n) K ⧸ P) =
      (Fintype.card (Sweep.Entry n) - inversionLength p : ℕ) := by
  classical
  have eq : {x : Sweep.Entry n → K | OppSchubert p (flagChart p x)} =
      {x | ∀ e, ¬ (¬ Inversion p e) → x e = 0} := by
    ext x
    simp [oppSchubert_pivot_iff, Inversion]
  dsimp only
  rw [eq, ← inversion_count, ← Fintype.card_subtype_compl]
  exact coordinate_locus_prime_dim (fun e => ¬ Inversion p e)

theorem diagonal_richardson [Infinite K] (p : Perm n) :
    (chartIdeal K p p p).IsPrime ∧
      Algebra.trdeg K (MvPolynomial (Sweep.Entry n) K ⧸ chartIdeal K p p p) = 0 := by
  classical
  have eq : {x : Sweep.Entry n → K | Richardson p p (flagChart p x)} =
      {x | ∀ e, ¬ False → x e = 0} := by
    ext x
    rw [Set.mem_ofPred, Richardson, schubert_pivot_iff, oppSchubert_pivot_iff]
    constructor
    · rintro ⟨a,b⟩ e _
      exact (lt_or_gt_of_ne (p.injective.ne e.property.ne)).elim (a e) (b e)
    · intro h
      exact ⟨fun e _ => h e id, fun e _ => h e id⟩
  rw [chartIdeal, eq]
  simpa using coordinate_locus_prime_dim (K := K) (fun _ : Sweep.Entry n => False)

/-- The homogeneous cone over [1:0] in the rank-two flag variety has
one free coordinate. Its ring has transcendence degree one. -/
theorem homogeneous_point_cone [Infinite K] :
    let P := MvPolynomial.vanishingIdeal K {x : Fin 2 → K | x 1 = 0}
    P.IsPrime ∧ Algebra.trdeg K (MvPolynomial (Fin 2) K ⧸ P) = 1 := by
  have eq : {x : Fin 2 → K | x 1 = 0} = {x | ∀ i, ¬ (i = 0) → x i = 0} := by
    ext x
    constructor
    · intro h i hi
      fin_cases i <;> simp_all
    · exact fun h => h 1 (by decide)
  dsimp only
  rw [eq]
  simpa using coordinate_locus_prime_dim (K := K) (fun i : Fin 2 => i = 0)

/-- Evaluating the cone at its normalized representative has image dimension
zero and a strictly larger kernel. Dimension-zero affine density therefore
cannot be applied to the homogeneous cone. -/
theorem homogeneous_point_specialization [Infinite K] :
    let P := MvPolynomial.vanishingIdeal K {x : Fin 2 → K | x 1 = 0}
    let ψ := MvPolynomial.aeval (R := K) (fun i : Fin 2 => if i = 0 then (1:K) else 0)
    P < RingHom.ker ψ.toRingHom ∧ Algebra.trdeg K ψ.range = 0 := by
  dsimp only
  constructor
  · apply lt_of_le_of_ne (fun _ h => h _ (show (if (1:Fin 2) = 0 then (1:K) else 0) = 0 by simp))
    intro eq
    let f := (MvPolynomial.X (0:Fin 2) - 1 : MvPolynomial (Fin 2) K)
    have mem : f ∈ RingHom.ker (MvPolynomial.aeval (R := K)
        (fun i : Fin 2 => if i = 0 then (1:K) else 0)).toRingHom := by
      change MvPolynomial.aeval _ f = 0
      simp [f]
    rw [← eq] at mem
    have hz := mem (fun _ => 0) rfl
    simp [f] at hz
  · let ψ := MvPolynomial.aeval (R := K) (fun i : Fin 2 => if i = 0 then (1:K) else 0)
    exact le_antisymm ((trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans_eq
      (trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K K))) zero_le

/-- Full dimension forces a map from an integral affine locus to be dense. -/
theorem kernel_eq_of_dimension {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] [IsDomain D] (P : Ideal A) [P.IsPrime]
    (ψ : A →ₐ[K] D) (h : P ≤ RingHom.ker ψ.toRingHom) (d : ℕ)
    (hd : Algebra.trdeg K (A ⧸ P) = d) (hψ : (d : Cardinal) ≤ Algebra.trdeg K ψ.range) :
    RingHom.ker ψ.toRingHom = P := by
  let f := Ideal.Quotient.liftₐ P ψ.rangeRestrict (fun x hx => Subtype.ext (h hx))
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := ψ.rangeRestrict_surjective z
    exact ⟨Ideal.Quotient.mk P x, hx⟩
  have inj : Function.Injective f := by
    by_contra hn
    have lt := GradedDegree.trdeg_lt_of_proper_quotient f hs hn (hd.trans_lt Cardinal.natCast_lt_aleph0)
    exact (not_lt_of_ge (hd.trans_le hψ)) lt
  apply le_antisymm _ h
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply inj
  rw [map_zero]
  exact Subtype.ext hx

/-- A rational point of the open reference-pair chart gives a retraction
onto the coefficient ring. A domain after straightening therefore has
an integral fiber. -/
theorem product_open_domain {ι A : Type} [CommRing A] (δ : MvPolynomial ι A)
    (x : ι → A) (hx : IsUnit (MvPolynomial.eval x δ)) [IsDomain (Localization.Away δ)] :
    IsDomain A := by
  let f := (algebraMap (MvPolynomial ι A) (Localization.Away δ)).comp MvPolynomial.C
  let g : Localization.Away δ →+* A := IsLocalization.Away.lift δ hx
  have retract : Function.LeftInverse g f := fun a => by simp [f,g]
  exact Function.Injective.isDomain f retract.injective

theorem product_open_trdeg {ι A : Type} [Fintype ι] [CommRing A] [Algebra K A]
    (δ : MvPolynomial ι A) (x : ι → A) (hx : IsUnit (MvPolynomial.eval x δ))
    [IsDomain (Localization.Away δ)] :
    Algebra.trdeg K (Localization.Away δ) = Algebra.trdeg K A + Fintype.card ι := by
  let :=  product_open_domain δ x hx
  have nz : δ ≠ 0 := fun h => (hx.ne_zero (by simp [h]))
  let S := Localization.Away δ
  let :=  (faithfulSMul_iff_algebraMap_injective (MvPolynomial ι A) S).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors nz))
  rw [← trdeg_add_eq K (MvPolynomial ι A) (A := S), trdeg_eq_zero_iff.mpr
    (IsLocalization.isAlgebraic S (Submonoid.powers δ)), add_zero,
    ← trdeg_add_eq K A (A := MvPolynomial ι A), MvPolynomial.trdeg_of_isDomain]
  simp

theorem map_oppositeDelta {S : Type} [CommRing S] (f : R →+* S) (F G : Sweep.Sq n R) :
    f (oppositeDelta F G) = oppositeDelta (f.mapMatrix F) (f.mapMatrix G) := by
  have eq (k : ℕ) : f.mapMatrix (mixed F G k) = mixed (f.mapMatrix F) (f.mapMatrix G) k := by
    ext i j
    by_cases h : j.val < k <;> simp [mixed, h]
  simp [oppositeDelta, RingHom.map_det, eq]

/-- Independently varying charts of the ascending and descending flags
around the standard pair. Their common adapted frame is defined globally
over this principal open, including its non-field-valued points. -/
abbrev PairVars (n : ℕ) := Sweep.Entry n ⊕ Sweep.Entry n

def pairFirst (K : Type) [Field K] (n : ℕ) : Sweep.Sq n (MvPolynomial (PairVars n) K) :=
  flagChart 1 (fun e => MvPolynomial.X (Sum.inl e))

def pairSecond (K : Type) [Field K] (n : ℕ) : Sweep.Sq n (MvPolynomial (PairVars n) K) :=
  Sweep.upperMatrix (fun e => MvPolynomial.X (Sum.inr e))

def pairDelta (K : Type) [Field K] (n : ℕ) : MvPolynomial (PairVars n) K :=
  oppositeDelta (pairFirst K n) (pairSecond K n)

theorem pairDelta_at_origin (K : Type) [Field K] (n : ℕ) :
    MvPolynomial.eval (fun _ => 0) (pairDelta K n) = 1 := by
  let f := MvPolynomial.eval (fun _ : PairVars n => (0:K))
  have ident (i : Fin n) : (1 : Perm n).symm i = i := rfl
  have a : f.mapMatrix (pairFirst K n) = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [f, pairFirst, flagChart, ident, h.ne, h.asymm]
    · subst j; simp [f, pairFirst, flagChart, ident]
    · simp [f, pairFirst, flagChart, ident, h, h.ne']
  have b : f.mapMatrix (pairSecond K n) = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [f, pairSecond, Sweep.upperMatrix, h.ne, h]
    · subst j; simp [f, pairSecond, Sweep.upperMatrix]
    · simp [f, pairSecond, Sweep.upperMatrix, h.asymm, h.ne']
  have m (k : ℕ) : mixed (1 : Sweep.Sq n K) 1 k = 1 := by ext; simp [mixed]
  exact (map_oppositeDelta f _ _).trans (by simp [a,b,oppositeDelta,m])

theorem opposite_pair_dimension (K : Type) [Field K] (n : ℕ) :
    IsDomain (Localization.Away (pairDelta K n)) ∧
      Algebra.trdeg K (Localization.Away (pairDelta K n)) = 2 * Fintype.card (Sweep.Entry n) := by
  have hx := pairDelta_at_origin K n
  have nz : pairDelta K n ≠ 0 := by intro h; simp [h] at hx
  have dom := Localization.Away.isDomain nz
  refine ⟨dom, ?_⟩
  have t := product_open_trdeg (K := K) (pairDelta K n) (fun _ => 0) (hx ▸ isUnit_one)
  simpa [PairVars, two_mul, trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K K)] using t

theorem universal_opposite_frame (K : Type) [Field K] (n : ℕ) :
    let f := algebraMap _ (Localization.Away (pairDelta K n))
    let F := f.mapMatrix (pairFirst K n)
    let G := f.mapMatrix (pairSecond K n)
    ∃ H A B : Sweep.Sq n (Localization.Away (pairDelta K n)), IsUnit H.det ∧
      A.IsUpperTriangular ∧ B.IsLowerTriangular ∧ IsUnit A.det ∧ IsUnit B.det ∧
      F * A = H ∧ G * B = H := by
  apply (oppositeDelta_iff_common_frame _ _).mp
  rw [← map_oppositeDelta]
  exact IsLocalization.Away.algebraMap_isUnit (pairDelta K n)

/-- On a common affine chart the diagonal identifies the two entries
for each free flag coordinate. This bounds the height of every component. -/
def diagonalIdeal {ι A : Type} [CommRing A] (x y : ι → A) : Ideal A :=
  Ideal.span (Set.range fun i => x i - y i)

theorem diagonal_height {ι A : Type} [Fintype ι] [CommRing A] [IsNoetherianRing A]
    (x y : ι → A) {P : Ideal A} (h : P ∈ (diagonalIdeal x y).minimalPrimes) :
    P.height ≤ Fintype.card ι := by
  classical
  let s := Finset.univ.image (fun i => x i - y i)
  have he : (s : Set A) = Set.range (fun i => x i - y i) := by simp [s]
  have hp := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := s) (p := P) (he ▸ h)
  exact hp.trans (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ))

/-- The ideal of a finite union of strata is the ideal of its top stratum
when every component meets the dimension lower bound and all other strata
are smaller. Empty lower strata can be omitted from the finite index set. -/
theorem radical_eq_top_stratum {ι A : Type} [CommRing A] [Algebra K A]
    (I : Ideal A) (J : ι → Ideal A) (s : Finset ι) (w : ι) (hw : w ∈ s)
    (union_eq : I.radical = s.inf J) (top_prime : (J w).IsPrime) (d : ℕ)
    (lower : ∀ P ∈ I.minimalPrimes, (d : Cardinal) ≤ Algebra.trdeg K (A ⧸ P))
    (small : ∀ z ∈ s, z ≠ w → Algebra.trdeg K (A ⧸ J z) < d) :
    I.radical = J w ∧ I.radical.IsPrime := by
  suffices e : I.radical = J w from ⟨e, e ▸ top_prime⟩
  have incl : I.radical ≤ J w := union_eq.trans_le (Finset.inf_le hw)
  apply incl.antisymm
  rw [← Ideal.sInf_minimalPrimes]
  apply le_sInf
  intro P hP
  obtain ⟨z,hz,h⟩ := hP.isPrime.inf_le'.mp (union_eq ▸ hP.isPrime.radical_le_iff.mpr hP.le)
  by_cases eq : z = w
  · exact eq ▸ h
  · let f := Ideal.Quotient.factorₐ K h
    have le := trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective h)
    exact False.elim ((not_lt_of_ge (lower P hP)) (le.trans_lt (small z hz eq)))

/-- Rank bounds for the flag incidence in frame coordinates. -/
def incidencePoint (u v w : Perm n) (G Y : Sweep.Sq n R) : Prop :=
  Sweep.UnitUpper G ∧ IsUnit Y.det ∧ Richardson u w Y ∧ Richardson v w (G * Y)

/-- The irreducibility argument can use two independently varying matrix
frames. On the open opposite locus the inverse adapted frame is the
Richardson flag. The other coordinates are an upper unitriangular and
a lower invertible triangular matrix. -/
def splitFrame (M N : Sweep.Sq n K) := (adaptedFrame M⁻¹ N⁻¹)⁻¹

theorem splitFrame_coordinates {w v : Perm n} {M N : Sweep.Sq n K}
    (hm : IsUnit M.det) (hn : IsUnit N.det) (s : Schubert w M) (o : OppSchubert v N)
    (h : IsUnit (oppositeDelta M⁻¹ N⁻¹)) :
    let U := upperChange M⁻¹ N⁻¹
    let L := lowerChange M⁻¹ N⁻¹
    let Z := splitFrame M N
    IsUnit Z.det ∧ Richardson v w Z ∧ Sweep.UnitUpper U ∧ L.IsLowerTriangular ∧ IsUnit L.det ∧
      U * Z = M ∧ L * Z = N := by
  let U := upperChange M⁻¹ N⁻¹
  let L := lowerChange M⁻¹ N⁻¹
  obtain ⟨hh,u,l,hl,_,_⟩ := opposite_straightening M⁻¹ N⁻¹ h
  have hu : IsUnit U.det := upperChange_det M⁻¹ N⁻¹ ▸ isUnit_one
  let := Matrix.invertibleOfIsUnitDet U hu
  let := Matrix.invertibleOfIsUnitDet L hl
  have a : splitFrame M N = U⁻¹ * M := by
    rw [splitFrame,adaptedFrame,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hm]
  have b : splitFrame M N = L⁻¹ * N := by
    rw [splitFrame,adaptedFrame_eq_lower _ _ h,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hn]
  have ua : U.IsUpperTriangular := fun {i j} hij => u.2 i j hij
  exact ⟨Matrix.isUnit_nonsing_inv_det _ hh,
    ⟨a ▸ schubert_mul_upper (Matrix.blockTriangular_inv_of_blockTriangular ua) s,
      b ▸ oppSchubert_mul_lower (Matrix.blockTriangular_inv_of_blockTriangular l) o⟩,u,l,hl,
    a ▸ U.mul_nonsing_inv_cancel_left M hu, b ▸ L.mul_nonsing_inv_cancel_left N hl⟩

theorem splitFrame_reconstruct {w v : Perm n} {U L Z : Sweep.Sq n K}
    (u : Sweep.UnitUpper U) (l : L.IsLowerTriangular) (hl : IsUnit L.det)
    (hz : IsUnit Z.det) (hzr : Richardson v w Z) :
    let M := U * Z
    let N := L * Z
    IsUnit M.det ∧ IsUnit N.det ∧ Schubert w M ∧ OppSchubert v N ∧
      IsUnit (oppositeDelta M⁻¹ N⁻¹) ∧ splitFrame M N = Z := by
  have ua : U.IsUpperTriangular := fun {i j} hij => u.2 i j hij
  have hu : IsUnit U.det := by rw [det_of_isUpperTriangular ua]; simp [u.1]
  have a : (U * Z)⁻¹ * U = Z⁻¹ := by rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  have b : (L * Z)⁻¹ * L = Z⁻¹ := by rw [Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hl,Matrix.mul_one]
  have openPair := (oppositeDelta_iff_common_frame (U * Z)⁻¹ (L * Z)⁻¹).mpr
    ⟨Z⁻¹,U,L,Z.isUnit_nonsing_inv_det hz,ua,l,hu,hl,a,b⟩
  refine ⟨(det_mul U Z) ▸ hu.mul hz,(det_mul L Z) ▸ hl.mul hz,schubert_mul_upper ua hzr.1,
    oppSchubert_mul_lower l hzr.2,openPair,?_⟩
  rw [splitFrame,adaptedFrame_unique _ _ U L openPair u l (a.trans b.symm),a,
    Matrix.nonsing_inv_nonsing_inv _ hz]

theorem incidence_order {u v w : Perm n} {G Y : Sweep.Sq n K}
    (h : incidencePoint u v w G Y) : Bruhat u w ∧ Bruhat v w := by
  have hg : G.det = 1 := by
    rw [det_of_isUpperTriangular (fun {i j} hij => h.1.2 i j hij)]
    simp [h.1.1]
  exact ⟨bruhat_of_frame h.2.1 h.2.2.1, bruhat_of_frame (by simpa [det_mul, hg] using h.2.1) h.2.2.2⟩

/-- The incidence ideal in joint coordinates on a specified flag chart.
Its contraction along the first coordinate injection retains the transporter. -/
def incidenceChartIdeal (K : Type) [Field K] (p u v w : Perm n) :
    Ideal (MvPolynomial (PairVars n) K) :=
  MvPolynomial.vanishingIdeal K {z : PairVars n → K | incidencePoint u v w
    (Sweep.upperMatrix (z ∘ Sum.inl)) (flagChart p (z ∘ Sum.inr))}

theorem mem_incidenceChartIdeal (p u v w : Perm n) (f : MvPolynomial (PairVars n) K) :
    f ∈ incidenceChartIdeal K p u v w ↔
      ∀ a b : Sweep.Entry n → K, incidencePoint u v w (Sweep.upperMatrix a) (flagChart p b) →
        MvPolynomial.aeval (Sum.elim a b) f = 0 := by
  constructor
  · exact fun h a b hab => h (Sum.elim a b) hab
  · intro h z hz
    have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
    exact e ▸ h _ _ hz

/-- Elimination to the transporter coordinates is vanishing on precisely
those unit upper matrices that have a flag witness. -/
def incidenceImageIdeal (K : Type) [Field K] (u v w : Perm n) :
    Ideal (MvPolynomial (Sweep.Entry n) K) :=
  MvPolynomial.vanishingIdeal K
    {x : Sweep.Entry n → K | ∃ G Y : Sweep.Sq n K, incidencePoint u v w G Y ∧ Sweep.entries G = x}

theorem mem_incidenceImageIdeal (u v w : Perm n) (f : MvPolynomial (Sweep.Entry n) K) :
    f ∈ incidenceImageIdeal K u v w ↔
      ∀ G Y : Sweep.Sq n K, Sweep.UnitUpper G → IsUnit Y.det → Richardson u w Y →
        Richardson v w (G * Y) → MvPolynomial.aeval (Sweep.entries G) f = 0 := by
  constructor
  · intro h G Y hg hy hu hv
    exact h _ ⟨G,Y,⟨hg,hy,hu,hv⟩,rfl⟩
  · rintro h _ ⟨G,Y,⟨hg,hy,hu,hv⟩,rfl⟩
    exact h G Y hg hy hu hv

theorem incidenceImageIdeal_eq_top_of_outside {u v w : Perm n} (outside : ¬ (Bruhat u w ∧ Bruhat v w)) :
    incidenceImageIdeal K u v w = ⊤ := by
  apply top_unique
  intro f _
  exact (mem_incidenceImageIdeal _ _ _ _).mpr (fun _ _ hg hy hu hv =>
    (outside (incidence_order ⟨hg,hy,hu,hv⟩)).elim)

theorem lower_stratum_dimension_lt {u v z w : Perm n} (hu : Bruhat u z)
    (hz : Bruhat z w) (hne : z ≠ w) : Sweep.chartDim u v z < Sweep.chartDim u v w := by
  have a := hu.length_le
  have b := Sweep.inversion_bound v
  have c := hz.eq_or_length_lt.resolve_left hne
  unfold Sweep.chartDim
  omega

end

end OMA.S_arxiv_2608_17378.RichardsonIrred
