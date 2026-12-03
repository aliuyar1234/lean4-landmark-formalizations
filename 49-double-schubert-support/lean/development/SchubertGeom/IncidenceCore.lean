import SchubertGeom.SegreSlice
import SchubertGeom.Sweep

namespace OMA.S_arxiv_2608_17378.Sweep

open MvPolynomial SegreSlice GradedDegree

noncomputable section

variable {n : ℕ}

def segreWeight (f : Fin n → ℤ) (I : FlagMinorIndex n) : ℤ :=
  - ∑ j : Fin n, ∑ l : Fin (j.val + 1), f (I j l)

def segreShift (f : Fin n → ℤ) : ℕ :=
  Finset.univ.sup (fun I => (segreWeight f I).natAbs) + 1

theorem segreShift_pos (f : Fin n → ℤ) (I : FlagMinorIndex n) :
    0 < (segreShift f : ℤ) + segreWeight f I := by
  have h := Finset.le_sup (f := fun J => (segreWeight f J).natAbs) (Finset.mem_univ I)
  unfold segreShift
  omega

def incidenceCone (u v w : Perm n) : Ideal (Ambient ℚ (Entry n) (FlagMinorIndex n)) :=
  coneKernel (chartMap u v w) (incidenceSegre u v w)

instance incidenceCone_isPrime (u v w : Perm n) : (incidenceCone u v w).IsPrime :=
  RingHom.ker_isPrime _

def pivotForm (w : Perm n) : Ambient ℚ (Entry n) (FlagMinorIndex n) := X (Sum.inr (segrePivot w))

theorem pivotForm_notMem_iff (u v w p : Perm n) :
    pivotForm p ∉ incidenceCone u v w ↔ incidenceSegre u v w (segrePivot p) ≠ 0 := by
  change ¬ (coneMap _ _) (X _) = 0 ↔ _
  simp [coneMap,coneX]

theorem incidenceCone_output_nonzero {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    pivotForm w ∉ incidenceCone u v w :=
  (pivotForm_notMem_iff ..).2 ((incidenceSegre_pivot hu hv).trans_ne one_ne_zero)

theorem incidenceCone_primeDimension {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    primeDimension ℚ (incidenceCone u v w) = chartDim u v w + 1 :=
  chart_cone_dimension _ _ _ ((incidenceSegre_pivot hu hv).trans_ne one_ne_zero) (incidenceSegre_generates hu hv)

theorem incidenceCone_relevant {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    ¬ irrelevant ℚ ≤ incidenceCone u v w :=
  chartAt_relevant _ _ _ ((incidenceSegre_pivot hu hv).trans_ne one_ne_zero)

private theorem targetBudget {u v w : Perm n} (hv : Bruhat v w) :
    0 + (inversionLength w - inversionLength v) ≤ chartDim u v w := by
  have := inversion_bound u
  have := hv.length_le
  unfold chartDim
  omega

private theorem targetMinor_iff {u v w : Perm n} (hv : Bruhat v w)
    {k : ℕ} (h : k ≤ n) (I : Fin k → Fin n) :
    pluckerMinor ((targetSection u v w).submatrix id w) h I ≠ 0 ↔
      pluckerMinor (chartColumns (d := chartDim u v w) (markedWord v (chartWord w)) 0).1 h I ≠ 0 := by
  obtain ⟨B,hB,det,eq⟩ := chartCell_right_equivalent (chartColumns_cell hv _ _ (targetBudget (u := u) hv))
  rw [Matrix.det_of_isUpperTriangular hB] at det
  have nz := Finset.prod_ne_zero_iff.mp det
  conv_rhs => rw [eq, pluckerMinor_mul_upper _ _ hB]
  exact (mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.mpr fun i _ => nz _ (Finset.mem_univ _))).symm

theorem incidenceCone_input_nonzero {u v w : Perm n} (hv : Bruhat v w) :
    pivotForm v ∉ incidenceCone u v w := by
  apply (pivotForm_notMem_iff ..).2
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply (targetMinor_iff (u := u) hv _ _).2
  exact (lowerPivots_minor (chartColumns_lowerPivots hv _ _) j.isLt).trans_ne one_ne_zero

private theorem pivot_bounds {u v w p : Perm n} (hv : Bruhat v w)
    (nz : pivotForm p ∉ incidenceCone u v w) : Bruhat v p ∧ Bruhat p w := by
  have nn := Finset.prod_ne_zero_iff.mp ((pivotForm_notMem_iff ..).1 nz)
  have hc := chartColumns_richardson hv _ _ (targetBudget (u := u) hv)
  have rank (k r : ℕ) : prefixRank w k r ≤ prefixRank p k r ∧ prefixRank p k r ≤ prefixRank v k r := by
    have cap (q : Perm n) : prefixRank q (min k n) r = prefixRank q k r := by
      unfold prefixRank
      exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [← cap w, ← cap p, ← cap v]
    have hm := min_le_right k n
    generalize min k n = m at hm ⊢
    cases m with
    | zero => simp [prefixRank]
    | succ j =>
      let i : Fin n := ⟨j,hm⟩
      have hh := (targetMinor_iff (u := u) hv _ _).1 (nn i (Finset.mem_univ _))
      exact ⟨(rowCount_pivot p hm r) ▸ hc.1 _ _ _ hh r,(rowCount_pivot p hm r) ▸ hc.2 _ _ _ hh r⟩
  exact ⟨(bruhat_iff_rankBelow ..).2 fun k r => (rank k r).2,
    (bruhat_iff_rankBelow ..).2 fun k r => (rank k r).1⟩

theorem incidenceCone_output_injective {u v z y : Perm n} (uz : Bruhat u z) (vz : Bruhat v z)
    (uy : Bruhat u y) (vy : Bruhat v y) (eq : incidenceCone u v z = incidenceCone u v y) : z = y := by
  exact ((pivot_bounds vy (eq ▸ incidenceCone_output_nonzero uz vz)).2).antisymm
    (pivot_bounds vz (eq.symm ▸ incidenceCone_output_nonzero uy vy)).2

theorem incidenceCone_input_injective {u v z w : Perm n} (hv : Bruhat v w)
    (hz : Bruhat z w) (eq : incidenceCone u v w = incidenceCone u z w) : v = z := by
  exact ((pivot_bounds hv (eq.symm ▸ incidenceCone_input_nonzero (u := u) hz)).1).antisymm
    (pivot_bounds hz (eq ▸ incidenceCone_input_nonzero (u := u) hv)).1

theorem chartDim_pos_of_ne {u v w : Perm n} (hv : Bruhat v w) (hne : v ≠ w) :
    0 < chartDim u v w := by
  have := inversion_bound u
  have := hv.eq_or_length_lt.resolve_left hne
  unfold chartDim
  omega

private theorem segreWeight_pivot (f : Fin n → ℤ) (p : Perm n) :
    (segreWeight f (segrePivot p) : ℚ) =
      - eval (fun i => (f i : ℚ)) (H_poly p) - ∑ i, (f i : ℚ) := by
  classical
  have prefix_sum (j : Fin n) : (∑ l : Fin (j.val+1), (f (p (Fin.castLE j.isLt l)) : ℚ)) =
      ∑ i : Fin n, if i ≤ j then (f (p i) : ℚ) else 0 := by
    apply Fintype.sum_of_injective (Fin.castLE j.isLt) (Fin.castLE_injective _) _ _
    · intro i hi
      rw [if_neg]
      intro h
      exact hi ⟨⟨i.val,Nat.lt_succ_of_le h⟩,rfl⟩
    · intro l
      rw [if_pos (show Fin.castLE j.isLt l ≤ j from Nat.le_of_lt_succ l.isLt)]
  have total : (∑ i, (f i : ℚ)) = ∑ i, (f (p i) : ℚ) := (Fintype.sum_equiv p _ _ fun _ => rfl).symm
  simp only [segreWeight,segrePivot,Int.cast_neg,Int.cast_sum,prefix_sum,H_poly,map_sum,
    Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,eval_X]
  rw [Finset.sum_comm,total]
  apply neg_eq_iff_add_eq_zero.mpr
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_filter,show Finset.univ.filter (fun j => i ≤ j) = Finset.Ici i by ext j; simp,
    Finset.sum_const,Fin.card_Ici,nsmul_eq_mul]
  have h : n-i.val = n-1-i.val+1 := by have := i.isLt; omega
  rw [h,Nat.cast_add,Nat.cast_one]
  ring

theorem segreWeight_difference (f : Fin n → ℤ) (v w : Perm n) :
    ((segreWeight f (segrePivot v) - segreWeight f (segrePivot w) : ℤ) : ℚ) =
      eval (fun i => (f i : ℚ)) (H_poly w) - eval (fun i => (f i : ℚ)) (H_poly v) := by
  rw [Int.cast_sub,segreWeight_pivot,segreWeight_pivot]
  ring

section JointAction

open Matrix TorusSwap StabilizerDiag

variable {K : Type} [Field K] [Algebra ℚ K] {d : ℕ}

private def Eigen (σ : K →ₐ[ℚ] K) (a : ℚˣ) (x : K) :=
  σ x = algebraMap ℚ K (a : ℚ) * x

private theorem Eigen.mul {σ : K →ₐ[ℚ] K} {a b : ℚˣ} {x y : K}
    (h : Eigen σ a x) (h' : Eigen σ b y) : Eigen σ (a*b) (x*y) := by
  unfold Eigen at h h' ⊢
  simp only [map_mul,Units.val_mul,h,h']; ring

private theorem Eigen.div {σ : K →ₐ[ℚ] K} {a b : ℚˣ} {x y : K}
    (h : Eigen σ a x) (h' : Eigen σ b y) : Eigen σ (a/b) (x/y) := by
  unfold Eigen at h h' ⊢
  simp only [map_div₀,Units.val_div_eq_div_val,h,h']; ring

private theorem Eigen.add {σ : K →ₐ[ℚ] K} {a : ℚˣ} {x y : K}
    (h : Eigen σ a x) (h' : Eigen σ a y) : Eigen σ a (x+y) := by
  unfold Eigen at h h' ⊢
  simp only [map_add,h,h',mul_add]

private theorem Eigen.sub {σ : K →ₐ[ℚ] K} {a : ℚˣ} {x y : K}
    (h : Eigen σ a x) (h' : Eigen σ a y) : Eigen σ a (x-y) := by
  unfold Eigen at h h' ⊢
  simp only [map_sub,h,h',mul_sub]

private def Cov (σ : K →ₐ[ℚ] K) (r c : Fin n → ℚˣ) (A : Sq n K) :=
  ∀ i j, Eigen σ (r i / c j) (A i j)

private theorem cov_one (σ : K →ₐ[ℚ] K) (r : Fin n → ℚˣ) : Cov σ r r 1 := by
  intro i j
  by_cases h : i = j <;> simp [Eigen,Matrix.one_apply,h]

private theorem Cov.mul {σ : K →ₐ[ℚ] K} {r c b : Fin n → ℚˣ} {A B : Sq n K}
    (hA : Cov σ r c A) (hB : Cov σ c b B) : Cov σ r b (A*B) := by
  intro i j
  simp only [Eigen,Matrix.mul_apply,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Eigen,div_mul_div_cancel] using (hA i k).mul (hB k j)

private def Scales (σ : ChartField d →ₐ[ℚ] ChartField d) (g : ℕ → ℚˣ) (k : ℕ) :=
  ∀ j < k, Eigen σ (g j) (parameter d j)

private theorem flag_plan (l : List (Fin (n-1) × Bool)) (p : Sq n (ChartField d) × ℕ)
    (r c : Fin n → ℚˣ) (g : ℕ → ℚˣ) :
    let out := l.foldl colStep p
    ∃ (g' : ℕ → ℚˣ) (c' : Fin n → ℚˣ), (∀ j < p.2, g' j = g j) ∧ p.2 ≤ out.2 ∧
      ∀ σ, Scales σ g' out.2 → Cov σ r c p.1 → Cov σ r c' out.1 := by
  induction l generalizing p c g with
  | nil => exact ⟨g,c,fun _ _ => rfl,le_rfl,fun _ _ h => h⟩
  | cons s l ih =>
    obtain ⟨i,b⟩ := s
    let a := (adjacentPositions i).1
    let b' := (adjacentPositions i).2
    cases b with
    | true =>
      let π := Equiv.swap a b'
      obtain ⟨g',c',he,hk,run⟩ := ih (colStep p (i,true)) (c ∘ π) g
      exact ⟨g',c',he,hk,fun σ sc h => run σ sc (fun x y => h x (π y))⟩
    | false =>
      let g₁ := Function.update g p.2 (c b' / c a)
      obtain ⟨g',c',he,hk,run⟩ := ih (colStep p (i,false)) c g₁
      change p.2+1 ≤ _ at hk
      refine ⟨g',c',fun j hj => (he j (by change j < p.2+1; omega)).trans
        (Function.update_of_ne hj.ne _ _),by exact (Nat.le_succ _).trans hk,?_⟩
      intro σ sc h
      have tp := sc p.2 (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
      rw [he p.2 (by exact Nat.lt_succ_self _),show g₁ p.2 = _ from Function.update_self ..] at tp
      apply run σ sc
      intro x y
      by_cases ey : y = a
      · subst y
        change Eigen σ _ (Matrix.updateCol _ a _ x a)
        rw [Matrix.updateCol_self]
        apply (h x a).add
        have hh := tp.mul (h x b')
        rw [mul_comm (c b' / c a),div_mul_div_cancel] at hh
        exact hh
      · change Eigen σ _ (Matrix.updateCol _ a _ x y)
        rw [Matrix.updateCol_ne ey]
        exact h x y

private theorem columns_plan (l : List (Fin (n-1) × Bool)) (k : ℕ) (r : Fin n → ℚˣ) (g : ℕ → ℚˣ) :
    let out := chartColumns (d := d) l k
    ∃ (g' : ℕ → ℚˣ) (c' : Fin n → ℚˣ), (∀ j < k, g' j = g j) ∧ k ≤ out.2 ∧
      ∀ σ, Scales σ g' out.2 → Cov σ r c' out.1 := by
  obtain ⟨g',c',he,hk,run⟩ := flag_plan l ((1 : Sq n (ChartField d)),k) r r g
  exact ⟨g',c',he,hk,fun σ sc => run σ sc (cov_one σ r)⟩

private def elimStep (w : Perm n) (j : Fin n) (A : Sq n K) (k : Fin n) :=
  if k < j then A.updateCol j (fun i => A i j - A (w k) j * A i k) else A

private def pivotStep (w : Perm n) (A : Sq n K) (j : Fin n) :=
  let T := (List.finRange n).foldl (elimStep w j) A
  T.updateCol j (fun i => T i j / T (w j) j)

private theorem cov_pivot (σ : K →ₐ[ℚ] K) (r c : Fin n → ℚˣ) (w : Perm n)
    (j : Fin n) (before : ∀ k < j, c k = r (w k)) (A : Sq n K) (h : Cov σ r c A) :
    Cov σ r (Function.update c j (r (w j))) (pivotStep w A j) := by
  have elim (l : List (Fin n)) (B : Sq n K) (hb : Cov σ r c B) :
      Cov σ r c (l.foldl (elimStep w j) B) := by
    induction l generalizing B with
    | nil => exact hb
    | cons k l ih =>
      apply ih
      unfold elimStep
      split
      · rename_i hk
        intro i s
        by_cases e : s = j
        · subst s; rw [Matrix.updateCol_self]
          apply (hb i j).sub
          have hh := (hb (w k) j).mul (hb i k)
          rw [before k hk,mul_comm (r (w k) / c j),div_mul_div_cancel] at hh
          exact hh
        · rw [Matrix.updateCol_ne e]; exact hb i s
      · exact hb
  have he := elim (List.finRange n) A h
  intro i s
  unfold pivotStep
  by_cases e : s = j
  · subst s; rw [Matrix.updateCol_self,Function.update_self]
    simpa only [div_div_div_cancel_right] using (he i j).div (he (w j) j)
  · rw [Matrix.updateCol_ne e, Function.update_of_ne e]; exact he i s

private theorem echelon_cov (σ : K →ₐ[ℚ] K) {r c : Fin n → ℚˣ} (w : Perm n) (A : Sq n K)
    (h : Cov σ r c A) : Cov σ r r (echelon w A) := by
  have run (l : List (Fin n)) (ord : l.Pairwise (· < ·)) (c : Fin n → ℚˣ)
      (done_ : ∀ k ∉ l, c k = r (w k)) (B : Sq n K) (hb : Cov σ r c B) :
      Cov σ r (r ∘ w) (l.foldl (pivotStep w) B) := by
    induction l generalizing c B with
    | nil => simpa [show c = r ∘ w from funext fun k => done_ k (by simp)] using hb
    | cons j l ih =>
      apply ih ord.of_cons (Function.update c j (r (w j)))
      · intro k hk
        by_cases e : k = j
        · simp [e]
        · rw [Function.update_of_ne e]; exact done_ k (by simp [e,hk])
      · apply cov_pivot σ r c w j _ B hb
        intro k hk
        apply done_
        simp only [List.mem_cons,not_or]
        exact ⟨hk.ne, fun hm => hk.asymm (List.pairwise_cons.mp ord |>.1 k hm)⟩
  have eq := run (List.finRange n) (List.pairwise_lt_finRange n) c (by simp) A h
  intro i j
  change Eigen σ _ ((List.finRange n).foldl (pivotStep w) A i (w.symm j))
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq i (w.symm j)

private def diagScale (K : Type) [Field K] [Algebra ℚ K] (r : Fin n → ℚˣ) : Sq n K :=
  diagonal fun i => algebraMap ℚ K (r i : ℚ)

private theorem diagScale_inv (r : Fin n → ℚˣ) : (diagScale K r)⁻¹ = diagScale K (fun i => (r i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagScale,diagScale,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1; funext i
  rw [← map_mul]; simp

private theorem cov_matrix (σ : K ≃ₐ[ℚ] K) (r c : Fin n → ℚˣ) (A : Sq n K) :
    Cov σ.toAlgHom r c A ↔ σ.mapMatrix A = diagScale K r * A * (diagScale K c)⁻¹ := by
  rw [diagScale_inv]
  constructor
  · intro h
    ext i j
    simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
      div_eq_mul_inv,mul_right_comm] using h i j
  · intro h i j
    simpa only [Eigen,AlgEquiv.mapMatrix_apply,Matrix.map_apply,AlgEquiv.coe_toAlgHom,diagScale,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_mul,map_mul,Units.val_inv_eq_inv_val,map_inv₀,
      div_eq_mul_inv,mul_right_comm] using congrArg (fun M : Sq n K => M i j) h

private theorem matrix_map_inverse {R S : Type} [CommRing R] [CommRing S] (g : R ≃+* S) (A : Sq n R) :
    g.mapMatrix A⁻¹ = (g.mapMatrix A)⁻¹ := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  by_cases h : IsUnit A
  · obtain ⟨a,rfl⟩ := h
    let u : (Sq n S)ˣ := Units.map (g.mapMatrix (m := Fin n)).toMonoidHom a
    change g.mapMatrix (Ring.inverse (a : Sq n R)) = Ring.inverse (u : Sq n S)
    rw [Ring.inverse_unit,Ring.inverse_unit]
    rfl
  · rw [Ring.inverse_non_unit _ h,map_zero,Ring.inverse_non_unit _ (fun hu => h (by exact (g.mapMatrix.symm_apply_apply A) ▸ hu.map (g.mapMatrix (m := Fin n)).symm.toMonoidHom))]

private theorem cov_inv (σ : K ≃ₐ[ℚ] K) (r c : Fin n → ℚˣ) (A : Sq n K)
    (h : Cov σ.toAlgHom r c A) : Cov σ.toAlgHom c r A⁻¹ := by
  rw [cov_matrix] at h ⊢
  change σ.toRingEquiv.mapMatrix A⁻¹ = _
  rw [matrix_map_inverse,show σ.toRingEquiv.mapMatrix A = _ from h,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  rw [diagScale_inv,diagScale_inv]
  simp [Matrix.mul_assoc]

private theorem joint_torus (u v w : Perm n) (r : Fin n → ℚˣ) :
    ∃ σ : ChartField (chartDim u v w) ≃ₐ[ℚ] ChartField (chartDim u v w),
      (∀ i j, σ (targetSection u v w i j) = algebraMap ℚ _ (↑(r i / r j) : ℚ) * targetSection u v w i j) ∧
      ∀ i j, σ (transporter u v w i j) =
        algebraMap ℚ _ (↑(r i / r j) : ℚ) * transporter u v w i j := by
  let d := chartDim u v w
  let A := chartColumns (d := d) (markedWord v (chartWord w)) 0
  let B := chartColumns (d := d) (markedWord u (chartWord w)) A.2
  obtain ⟨gA,cA,_,_,hA⟩ := columns_plan (d := d) (markedWord v (chartWord w)) 0 r (fun _ => 1)
  obtain ⟨gB,cB,old,le,hB⟩ := columns_plan (d := d) (markedWord u (chartWord w)) A.2 r gA
  let l := freePairs w
  let g (j : ℕ) := if j < B.2 then gB j else
    if h : j-B.2 < l.length then r (l[j-B.2]).1 / r (l[j-B.2]).2 else 1
  let σ := parameterScaling (d := d) g
  have scB : Scales σ.toAlgHom gB B.2 := by
    intro j hj
    change σ (parameter d j) = _
    rw [show σ (parameter d j) = _ from parameterScaling_apply g j, show g j = gB j from if_pos hj]
  have scA : Scales σ.toAlgHom gA A.2 := fun j hj => old j hj ▸ scB j (lt_of_lt_of_le hj le)
  have st : Cov σ.toAlgHom r r (stabilizerChart d w B.2) := by
    intro i j
    rw [stabilizer_all_entries]
    apply (cov_one σ.toAlgHom r i j).add
    by_cases h : (i,j) ∈ l
    · have hlt := List.idxOf_lt_length_of_mem h
      rw [if_pos h]
      have he : g (B.2 + l.idxOf (i,j)) = r i / r j := by
        simp [g,l.getElem_idxOf, hlt]
      rw [← he]
      exact parameterScaling_apply g _
    · rw [if_neg h]; simp [Eigen]
  exact ⟨σ, echelon_cov σ.toAlgHom w A.1 (hA _ scA), (echelon_cov σ.toAlgHom w A.1 (hA _ scA)).mul st |>.mul
    (cov_inv σ _ _ _ (echelon_cov σ.toAlgHom w B.1 (hB _ scB)))⟩

end JointAction

private def charVal (K : Type) [Field K] [Algebra ℚ K] (t : ℚˣ) (a : ℤ) : K :=
  algebraMap ℚ K ((t ^ a : ℚˣ) : ℚ)

private theorem charVal_add {K : Type} [Field K] [Algebra ℚ K] (t : ℚˣ) (a b : ℤ) :
    charVal K t (a+b) = charVal K t a * charVal K t b := by simp only [charVal,zpow_add,Units.val_mul,map_mul]

private theorem charVal_sum {K ι : Type} [Field K] [Algebra ℚ K] (t : ℚˣ) (a : ι → ℤ) (s : Finset ι) :
    charVal K t (∑ i ∈ s, a i) = ∏ i ∈ s, charVal K t (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charVal]
  | insert i s hi ih => simp [hi,charVal_add,ih]

private theorem segre_torus (f : Fin n → ℤ) (t : ℚˣ) (u v w : Perm n) :
    ∃ σ : ChartField (chartDim u v w) ≃ₐ[ℚ] ChartField (chartDim u v w),
      (∀ i : Entry n, σ (chartMap u v w (X i)) =
        charVal _ t (f i.1.2 - f i.1.1) * chartMap u v w (X i)) ∧
      ∀ I, σ (incidenceSegre u v w I) =
        charVal _ t (segreWeight f I - segreWeight f (segrePivot w)) * incidenceSegre u v w I := by
  let K := ChartField (chartDim u v w)
  obtain ⟨σ,flag,grp⟩ := joint_torus u v w (fun i => t ^ (-f i))
  refine ⟨σ,fun i => ?_,fun I => ?_⟩
  · simp only [chartMap,aeval_X,grp,charVal]
    rw [div_eq_mul_inv,← zpow_sub,show -f i.1.1 - -f i.1.2 = f i.1.2 - f i.1.1 by omega]
  · let A := (targetSection u v w).submatrix id w
    have minor (j : Fin n) :
        σ (pluckerMinor A j.isLt (I j)) =
          charVal K t ((∑ l, -f (I j l)) + ∑ l, f (segrePivot w j l)) * pluckerMinor A j.isLt (I j) := by
      let B := A.submatrix (I j) (Fin.castLE j.isLt)
      let r := fun l => charVal K t (-f (I j l))
      let c := fun l => charVal K t (f (segrePivot w j l))
      have mapped : σ.mapMatrix B = Matrix.of (fun i j => r i * ((Matrix.of fun i j => c j * B i j) i j)) := by
        ext i l
        change σ (targetSection u v w _ _) = r i * (c l * B i l)
        rw [flag,← mul_assoc]
        congr 1
        change algebraMap ℚ K ((t ^ _ / t ^ _ : ℚˣ) : ℚ) = _
        simp only [id_eq]
        rw [div_eq_mul_inv,← zpow_sub,show -f (I j i) - -f (w (Fin.castLE j.isLt l)) =
            -f (I j i) + f (segrePivot w j l) by unfold segrePivot; omega]
        exact charVal_add ..
      change σ B.det = _ * B.det
      rw [AlgEquiv.map_det,mapped,Matrix.det_mul_column,Matrix.det_mul_row,charVal_add,charVal_sum,charVal_sum,mul_assoc]
    simp only [incidenceSegre,map_prod]
    change (∏ j, σ (pluckerMinor A j.isLt (I j))) = _
    simp_rw [minor]
    rw [Finset.prod_mul_distrib,← charVal_sum]
    congr 2
    simp [segreWeight,Finset.sum_add_distrib,sub_eq_add_neg]

private theorem cone_action {K : Type} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K) (a : K) (ha : a ≠ 0) :
    ∃ τ : ConeField K →ₐ[ℚ] ConeField K,
      (∀ b : K, τ (algebraMap K _ b) = algebraMap K _ (σ b)) ∧
      τ (coneX K) = algebraMap K _ a * coneX K := by
  let := invertibleOfNonzero ha
  let e := (Polynomial.mapAlgEquiv σ).trans ((Polynomial.algEquivCMulXAddC a 0).restrictScalars ℚ)
  let τ : ConeField K ≃ₐ[ℚ] ConeField K := IsFractionRing.algEquivOfAlgEquiv e
  refine ⟨τ.toAlgHom,fun b => ?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply K (Polynomial K) (ConeField K)]
    change IsFractionRing.algEquivOfAlgEquiv e (algebraMap (Polynomial K) _ _) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,IsScalarTower.algebraMap_apply K (Polynomial K) (ConeField K)]
    simp [e,Polynomial.algebraMap_eq]
  · change IsFractionRing.algEquivOfAlgEquiv e (algebraMap (Polynomial K) _ _) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,IsScalarTower.algebraMap_apply K (Polynomial K) (ConeField K)]
    simp [e,coneX,Polynomial.algebraMap_eq]

private abbrev coneAlgebra (k K : Type) [Field k] [Field K] [Algebra k K] :
    Algebra k (ConeField K) := inferInstance

theorem incidenceCone_bihomogeneous (f : Fin n → ℤ) (hf : StrictMono f) (C : ℕ)
    (hC : ∀ I, 0 < (C : ℤ) + segreWeight f I) (u v w : Perm n) :
    IsBihomogeneous (shiftedWeight C (entryWeight f) (segreWeight f)) (incidenceCone u v w) := by
  let K := ChartField (chartDim u v w)
  let φ := chartMap u v w
  let z := incidenceSegre u v w
  let _ : Algebra ℚ (ConeField K) := coneAlgebra ℚ K
  let ψ := coneMap φ z
  apply bihomogeneous_iff.mpr
  constructor <;> intro p hp l <;> refine @TorusSwap.kernel_components_of_dilations _ _ _ _ ψ _ ?_ p hp l
  · intro s hs
    obtain ⟨τ,base,px⟩ := cone_action (AlgEquiv.refl (R := ℚ) (A₁ := K)) (algebraMap ℚ K s) ((map_ne_zero (algebraMap ℚ K)).mpr hs)
    dsimp only [K] at base px
    refine ⟨τ,?_⟩
    rintro (i | j)
    · simp [ψ,coneMap,pDeg,base]
    · simp only [ψ,coneMap,aeval_X,Sum.elim_inr,pDeg,map_mul,px,base,AlgEquiv.coe_refl,pow_one]
      rw [← IsScalarTower.algebraMap_apply ℚ K (ConeField K),mul_assoc]
      exact congrArg (fun q => q * _) (DFunLike.congr_fun (Subsingleton.elim _ _) s : (algebraMap ℚ (ConeField K)) s = _)
  · intro s hs
    let t := Units.mk0 s hs
    obtain ⟨σ,b,h⟩ := segre_torus f t u v w
    let a := (C : ℤ) + segreWeight f (segrePivot w)
    obtain ⟨τ,base,px⟩ := cone_action σ (charVal K t a) (by exact (map_ne_zero (algebraMap ℚ K)).mpr (t^a).ne_zero)
    have nat (m : ℕ) : algebraMap K (ConeField K) (charVal K t (m : ℤ)) = (algebraMap ℚ _ s)^m := by
      simp only [charVal,t,zpow_natCast,Units.val_pow_eq_pow_val,Units.val_mk0,map_pow,← IsScalarTower.algebraMap_apply]
    refine ⟨τ,?_⟩
    rintro (i | j)
    · simp only [ψ,coneMap,aeval_X,Sum.elim_inl,base,φ,b,map_mul,shiftedWeight]
      rw [← nat]
      congr 3
      exact (Int.toNat_of_nonneg (sub_nonneg.mpr (hf i.2).le)).symm
    · simp only [ψ,coneMap,aeval_X,Sum.elim_inr,map_mul,px,base,z,h,shiftedWeight]
      rw [← nat,Int.toNat_of_nonneg (hC j).le]
      have eq : charVal K t ((C : ℤ) + segreWeight f j) =
          charVal K t a * charVal K t (segreWeight f j - segreWeight f (segrePivot w)) := by
        rw [← charVal_add]
        congr 1
        dsimp [a]
        omega
      rw [eq,map_mul]
      ring

theorem incidenceCone_projLeading_eq_M_geom (f : Fin n → ℤ) (hf : StrictMono f) (C : ℕ)
    (hC : ∀ I, 0 < (C : ℤ) + segreWeight f I) {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    (∏ i : Entry n, (entryWeight f i : ℚ)) * projLeading (entryWeight f) (segreWeight f) C
      (incidenceCone u v w) = M_geom Bruhat f hf u v w :=
  chart_M_geom Bruhat u v w hu hv f hf _ _ ((incidenceSegre_pivot hu hv).trans_ne one_ne_zero)
    (incidenceSegre_generates hu hv) _ C hC (incidenceCone_bihomogeneous f hf C hC u v w)

/-- Reordering the rows of the full pivot changes the patch equation by a unit. -/
theorem cover_patch_pivot_product {R : Type} [CommRing R] [Nontrivial R]
    (z : Perm n) {a b : Fin n} (ab : a < b) (G : Sq n R)
    (side : (UnitUpper G ∧ z a < z b) ∨ (UnitUpper G.transpose ∧ z b < z a)) (t : R) :
    Associated (t ^ (b.val - a.val))
      (∏ j : Fin n, pluckerMinor (G * rootLine z a b t) j.isLt (segrePivot (z * Equiv.swap a b) j)) := by
  rw [← cover_patch_product ab G side t]
  apply Associated.prod
  intro j _
  by_cases hit : a ≤ j ∧ j < b
  · rw [if_pos hit]
    rfl
  rw [if_neg hit]
  let A := G * rootLine z a b t
  let c := Fin.castLE j.isLt
  by_cases hi : b ≤ j
  · let a' : Fin (j.val+1) := ⟨a.val,Nat.lt_succ_of_le (ab.le.trans hi)⟩
    let b' : Fin (j.val+1) := ⟨b.val,Nat.lt_succ_of_le hi⟩
    let e := Equiv.swap a' b'
    let B := A.submatrix (z ∘ c) c
    have commute (i : Fin (j.val+1)) : c (e i) = Equiv.swap a b (c i) := by
      by_cases ha : i = a'
      · subst i; simp [e,c,a',b']
      by_cases hb : i = b'
      · subst i; simp [e,c,a',b']
      have h1 : c i ≠ a := fun h => ha (Fin.ext (congrArg (fun x : Fin n => x.val) h))
      have h2 : c i ≠ b := fun h => hb (Fin.ext (congrArg (fun x : Fin n => x.val) h))
      simp [e,Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne h1 h2]
    have eq : A.submatrix (segrePivot (z * Equiv.swap a b) j) c = B.submatrix e id := by
      ext i l
      change A (z (Equiv.swap a b (c i))) (c l) = A (z (c (e i))) (c l)
      rw [commute]
    change Associated B.det (A.submatrix _ c).det
    rw [eq,Matrix.det_permute]
    refine ⟨Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign e),?_⟩
    simp [mul_comm]
  · have ja : j < a := lt_of_not_ge (fun h => hit ⟨h,lt_of_not_ge hi⟩)
    have rows : (fun i => z (c i)) = segrePivot (z * Equiv.swap a b) j := by
      funext i
      have h : c i ≤ j := Nat.le_of_lt_succ i.isLt
      change z (c i) = z (Equiv.swap a b (c i))
      rw [Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt h ja).ne (lt_of_le_of_lt h (ja.trans ab)).ne]
    change Associated (pluckerMinor A _ (fun i => z (c i))) _
    rw [rows]

abbrev IncidenceAmbient (n : ℕ) := Ambient ℚ (Entry n) (FlagMinorIndex n)

private theorem localRingOn_domain {P Q : Ideal (IncidenceAmbient n)} [P.IsPrime] [Q.IsPrime] (le : P ≤ Q) :
    IsDomain (localRingOn P Q) := by
  have := Ideal.isPrime_map_of_isLocalizationAtPrime (S := Localization.AtPrime Q) Q le
  exact Ideal.Quotient.isDomain _

private theorem localRingOn_nonzero {P Q : Ideal (IncidenceAmbient n)} [P.IsPrime] [Q.IsPrime]
    (le : P ≤ Q) {x : IncidenceAmbient n} (nx : x ∉ P) : algebraMap _ (localRingOn P Q) x ≠ 0 := by
  intro eq
  have h := (Ideal.Quotient.eq_zero_iff_mem).mp eq
  apply nx
  rw [← Ideal.under_map_of_isLocalizationAtPrime (S := Localization.AtPrime Q) Q le]
  exact h

def patchVariable (z : Perm n) (r j : Fin n) : IncidenceAmbient n :=
  X (Sum.inr (Function.update (segrePivot z) j (pivotEntryRows z j r)))

private theorem cramer_columns {K : Type} [Field K] (A : Sq n K) (z : Perm n) (s : Fin n → K) :
    ∃ B : Sq n K, B.IsUpperTriangular ∧
      ∀ r j, (A * B) r j = s j * pluckerMinor A j.isLt (pivotEntryRows z j r) := by
  let c (j : Fin n) := Fin.castLE j.isLt
  let M (j : Fin n) := A.submatrix (z ∘ c j) (c j)
  let a (j : Fin n) (i : Fin (j.val+1)) := (M j).adjugate i (Fin.last j.val)
  let B : Sq n K := fun i j => if h : i ≤ j then s j * a j ⟨i.val,Nat.lt_succ_of_le h⟩ else 0
  refine ⟨B,fun i j h => dif_neg h.not_ge,?_⟩
  intro r j
  let x (i : Fin (j.val+1)) := A r (c j i)
  have update : (M j).updateRow (Fin.last j.val) x = A.submatrix (pivotEntryRows z j r) (c j) := by
    ext i l
    by_cases h : i = Fin.last j.val
    · subst i; simp [pivotEntryRows,x]
    · have ne : i.val ≠ j.val := fun H => h (Fin.ext H)
      simp [Matrix.updateRow_ne h,pivotEntryRows,M,c,ne]
  have C := congrFun (Matrix.cramer_eq_adjugate_mulVec (M j).transpose x) (Fin.last j.val)
  rw [Matrix.cramer_transpose_apply,update,← Matrix.adjugate_transpose] at C
  have H : pluckerMinor A j.isLt (pivotEntryRows z j r) = ∑ i, a j i * x i := C
  rw [H,Finset.mul_sum,Matrix.mul_apply]
  apply Eq.symm
  apply Fintype.sum_of_injective (c j) (Fin.castLE_injective _) _ _
  · intro l hl
    have ne : ¬ l ≤ j := fun h => hl ⟨⟨l.val,Nat.lt_succ_of_le h⟩,rfl⟩
    simp [B,ne]
  · intro i
    have le : c j i ≤ j := Nat.le_of_lt_succ i.isLt
    simp only [B,dif_pos le,x]
    change s j * (a j i * A r (c j i)) = A r (c j i) * (s j * a j i)
    ring

private theorem local_embedding {A K : Type} [CommRing A] [Field K] (φ : A →+* K)
    (Q : Ideal A) [Q.IsPrime] (le : RingHom.ker φ ≤ Q) :
    ∃ e : localRingOn (RingHom.ker φ) Q →+* K, Function.Injective e ∧
      ∀ x : A, e (algebraMap A _ x) = φ x := by
  let S := Localization.AtPrime Q
  have unit (s : Q.primeCompl) : IsUnit (φ s) := isUnit_iff_ne_zero.mpr (fun h => s.2 (le h))
  let g : S →+* K := IsLocalization.lift unit
  have under : (RingHom.ker g).under A = RingHom.ker φ := by
    ext x
    change g (algebraMap A S x) = 0 ↔ φ x = 0
    rw [IsLocalization.lift_eq]
  have ker : (RingHom.ker φ).map (algebraMap A S) = RingHom.ker g := by
    rw [← under,IsLocalization.map_under Q.primeCompl]
  let e := (RingHom.kerLift g).comp (Ideal.quotEquivOfEq ker).toRingHom
  refine ⟨e,(RingHom.kerLift_injective g).comp (Ideal.quotEquivOfEq ker).injective,fun x => ?_⟩
  exact IsLocalization.lift_eq unit x

private theorem patchVariable_action {u v w : Perm n} (z : Perm n) (r j : Fin n) :
    let A := (targetSection u v w).submatrix id w
    let m (i : Fin n) := pluckerMinor A i.isLt (segrePivot z i)
    let k := ChartField (chartDim u v w)
    coneMap (chartMap u v w) (incidenceSegre u v w) (patchVariable z r j) =
      coneX k * algebraMap k _ ((∏ i ∈ Finset.univ.erase j, m i) * pluckerMinor A j.isLt (pivotEntryRows z j r)) := by
  simp only [patchVariable,coneMap,aeval_X,Sum.elim_inr,incidenceSegre]
  congr 2
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem patchVariable_diag (z : Perm n) (j : Fin n) : patchVariable z (z j) j = pivotForm z := by
  have same : pivotEntryRows z j (z j) = segrePivot z j := by
    funext l
    dsimp [pivotEntryRows,segrePivot]
    split
    · rename_i h
      rw [show Fin.castLE j.isLt l = j from Fin.ext h]
    · rfl
  simp [patchVariable,same,pivotForm]

private theorem patchVariable_zero {u v w : Perm n} (z : Perm n) {i j : Fin n} (h : i < j) :
    patchVariable z (z i) j ∈ incidenceCone u v w := by
  change coneMap _ _ _ = 0
  rw [patchVariable_action]
  let a : Fin (j.val+1) := ⟨i.val,Nat.lt_succ_of_lt h⟩
  have ne : a ≠ Fin.last j.val := fun eq => h.ne (Fin.ext (congrArg (fun x : Fin (j.val+1) => x.val) eq))
  have eq : pivotEntryRows z j (z i) a = pivotEntryRows z j (z i) (Fin.last j.val) := by
    simp [a,pivotEntryRows]
  have hz : pluckerMinor ((targetSection u v w).submatrix id w) j.isLt (pivotEntryRows z j (z i)) = 0 :=
    Matrix.det_zero_of_row_eq ne (funext fun l => congrArg (fun r => targetSection u v w r (w (Fin.castLE j.isLt l))) eq)
  simp [hz]

private theorem flag_minor_ratio {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime]
    (le : incidenceCone u v w ≤ Q) (z : Perm n) (hz : pivotForm z ∉ Q) :
    let R := localRingOn (incidenceCone u v w) Q
    let ρ := algebraMap (IncidenceAmbient n) R
    ∃ (c : Rˣ) (N : Sq n R), ↑c = ρ (pivotForm z) ∧ (∀ r j, N r j = ↑c⁻¹ * ρ (patchVariable z r j)) ∧
      (∀ j, N (z j) j = 1) ∧ (N.submatrix z id).IsLowerTriangular ∧
      (∀ k (h : k ≤ n) I, pluckerMinor N h I ≠ 0 →
        pluckerMinor ((targetSection u v w).submatrix id w) h I ≠ 0) ∧
      ∀ p : Perm n, ρ (pivotForm p) = ↑c * ∏ j : Fin n, pluckerMinor N j.isLt (segrePivot p j) := by
  let K := ChartField (chartDim u v w)
  let F := ConeField K
  let A := (targetSection u v w).submatrix id w
  let _ : Algebra ℚ (ConeField K) := coneAlgebra ℚ K
  let φ := (coneMap (chartMap u v w) (incidenceSegre u v w)).toRingHom
  let P := incidenceCone u v w
  let R := localRingOn P Q
  let ρ := algebraMap (IncidenceAmbient n) R
  let ι := algebraMap K F
  have dom : IsDomain R := localRingOn_domain le
  obtain ⟨e,inj,comm⟩ : ∃ e : R →+* F, Function.Injective e ∧ ∀ x, e (ρ x) = φ x := local_embedding φ Q le
  have unit := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (pivotForm z)).2 hz
  obtain ⟨c,hc⟩ := unit.map (Ideal.Quotient.mk (P.map (algebraMap _ (Localization.AtPrime Q))))
  change (c : R) = ρ (pivotForm z) at hc
  let N : Sq n R := fun r j => ↑c⁻¹ * ρ (patchVariable z r j)
  have diag (j : Fin n) : N (z j) j = 1 := by simp [N,patchVariable_diag,← hc]
  have low : (N.submatrix z id).IsLowerTriangular := by
    intro i j h
    have H := patchVariable_zero (u := u) (v := v) (w := w) z h
    have zero : ρ (patchVariable z (z i) j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ H)
    change ↑c⁻¹ * ρ (patchVariable z (z i) j) = 0
    rw [zero,mul_zero]
  let m (j : Fin n) := pluckerMinor A j.isLt (segrePivot z j)
  obtain ⟨B,upper,ent⟩ := cramer_columns A z (fun j => ∏ i ∈ Finset.univ.erase j, m i)
  let scale : F := e (↑c⁻¹ : R) * coneX K
  have evalN (r j) : e (N r j) = scale * ι ((A*B) r j) := by
    rw [ent]
    change e ((↑c⁻¹ : R) * ρ _) = _
    rw [map_mul,comm]
    change e (↑c⁻¹ : R) * coneMap _ _ (patchVariable z r j) = _
    rw [patchVariable_action]
    exact (mul_assoc ..).symm
  let wt (k : ℕ) (h : k ≤ n) := scale ^ k * ι (∏ i : Fin k, B (Fin.castLE h i) (Fin.castLE h i))
  have ev {k : ℕ} (h : k ≤ n) (I : Fin k → Fin n) :
      e (pluckerMinor N h I) = wt k h * ι (pluckerMinor A h I) := by
    let U := (A * B).submatrix I (Fin.castLE h)
    have H : e.mapMatrix (N.submatrix I (Fin.castLE h)) =
        Matrix.of (fun i j => (fun _ : Fin k => scale) i * (ι.mapMatrix U) i j) :=
      Matrix.ext fun i j => evalN _ _
    rw [show e (pluckerMinor N h I) = (e.mapMatrix (N.submatrix I (Fin.castLE h))).det from e.map_det _,H,Matrix.det_mul_column,← RingHom.map_det,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change _ * ι (pluckerMinor (A*B) h I) = _
    rw [pluckerMinor_mul_upper _ _ upper,map_mul]
    dsimp only [wt]
    ring
  refine ⟨c,N,hc,fun _ _ => rfl,diag,low,?_,?_⟩
  · intro k h I hn hz'
    change pluckerMinor A h I = 0 at hz'
    exact hn (inj (by rw [ev,hz',map_zero,mul_zero,map_zero]))
  · let scaleAll := ∏ j : Fin n, wt (j.val+1) j.isLt
    have prod (p : Perm n) : e (∏ j : Fin n, pluckerMinor N j.isLt (segrePivot p j)) =
        scaleAll * ι (incidenceSegre u v w (segrePivot p)) := by
      simp only [map_prod,ev,Finset.prod_mul_distrib,scaleAll,incidenceSegre]
      rfl
    have one : (∏ j : Fin n, pluckerMinor N j.isLt (segrePivot z j)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      let D := N.submatrix (segrePivot z j) (Fin.castLE j.isLt)
      have hd : D.IsLowerTriangular := fun _ _ h => low (show Fin.castLE j.isLt _ < Fin.castLE j.isLt _ from h)
      change D.det = 1
      rw [Matrix.det_of_isLowerTriangular _ hd]
      exact Finset.prod_eq_one fun i _ => diag _
    have sz := prod z
    rw [one,map_one] at sz
    have E (p : Perm n) : e (ρ (pivotForm p)) = coneX K * ι (incidenceSegre u v w (segrePivot p)) := by
      rw [comm]
      simp [φ,pivotForm,coneMap]
      rfl
    intro p
    apply inj
    rw [E,map_mul,prod,hc,E]
    calc
      _ = (coneX K * ι (incidenceSegre u v w (segrePivot p))) * 1 := (mul_one _).symm
      _ = _ := by rw [sz]; ring

/-- Local coordinates required at a boundary point. The normal entry cuts out
the reduced boundary, and the normalized flag represents the projective section. -/
def incidencePatchAt (P Q : Ideal (IncidenceAmbient n)) [Q.IsPrime] (z p : Perm n)
    (a b : Fin n) (output : Bool) : Prop :=
  let R := localRingOn P Q
  P ≤ Q ∧ ∃ L : Sq n R, (∀ i, L i i = 1) ∧ L.IsLowerTriangular ∧
    (if output then L.submatrix z.symm id ∈ schubertLocus p else L.submatrix z.symm id ∈ oppositeLocus p) ∧
    Q.map (algebraMap (IncidenceAmbient n) R) ≤ Ideal.span {L b a} ∧
    Associated (∏ j : Fin n, pluckerMinor (L.submatrix z.symm id) j.isLt (segrePivot p j))
      (algebraMap (IncidenceAmbient n) R (pivotForm p))

/-- The two kernel containments on the transverse chart, with denominators
cleared in the ambient polynomial ring. -/
def coverKernelContains (P Q : Ideal (IncidenceAmbient n)) (z : Perm n) (a b : Fin n) : Prop :=
  P ≤ Q ∧ ∀ x ∈ Q, ∃ s ∉ Q, s * x ∈ P ⊔ Ideal.span {patchVariable z (z b) a}

def incidencePatchContains (n : ℕ) : Prop :=
  ∀ (u v w z : Perm n) (a b : Fin n), a < b →
    (w = z * Equiv.swap a b → inversionLength w = inversionLength z + 1 → Bruhat u z → Bruhat v z →
      coverKernelContains (incidenceCone u v w) (incidenceCone u v z) z a b) ∧
    (z = v * Equiv.swap a b → inversionLength z = inversionLength v + 1 → Bruhat u w → Bruhat z w →
      coverKernelContains (incidenceCone u v w) (incidenceCone u z w) z a b)

theorem incidencePatchAt_of_kernel {u v w z p : Perm n} {a b : Fin n} {out : Bool}
    {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime] (hv : Bruhat v w)
    (side : (out = true ∧ p = w) ∨ (out = false ∧ p = v)) (hz : pivotForm z ∉ Q)
    (contains : coverKernelContains (incidenceCone u v w) Q z a b) :
    incidencePatchAt (incidenceCone u v w) Q z p a b out := by
  let P := incidenceCone u v w
  let R := localRingOn P Q
  let ρ := algebraMap (IncidenceAmbient n) R
  let y := patchVariable z (z b) a
  obtain ⟨le,kernel⟩ := contains
  obtain ⟨c,N,_,entries,diag,low,transfer,sectionEq⟩ := flag_minor_ratio le z hz
  let L := N.submatrix z id
  have raw : L.submatrix z.symm id = N := by ext; simp [L]
  refine ⟨le,L,diag,low,?_,?_,?_⟩
  · have rich := chartColumns_richardson hv _ _ (targetBudget (u := u) hv)
    rw [raw]
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun k h I hn => rich.1 k h I ((targetMinor_iff (u := u) hv _ _).1 (transfer k h I hn))
    · exact fun k h I hn => rich.2 k h I ((targetMinor_iff (u := u) hv _ _).1 (transfer k h I hn))
  · change Q.map ρ ≤ Ideal.span {N (z b) a}
    rw [entries,Ideal.span_singleton_mul_left_unit c⁻¹.isUnit]
    apply Ideal.map_le_iff_le_comap.mpr
    have sub : P ⊔ Ideal.span {y} ≤ (Ideal.span {ρ y}).comap ρ := by
      refine sup_le (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
      change ρ x ∈ Ideal.span {ρ y}
      rw [show ρ x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)]
      exact Ideal.zero_mem _
    intro x hx
    obtain ⟨s,hs,eq⟩ := kernel x hx
    have U := ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q s).2 hs).map
      (Ideal.Quotient.mk (P.map (algebraMap _ (Localization.AtPrime Q))))
    have mem : ρ (s*x) ∈ Ideal.span {ρ y} := sub eq
    rw [map_mul] at mem
    exact (Ideal.unit_mul_mem_iff_mem _ U).mp mem
  · rw [raw]
    exact ⟨c,(mul_comm ..).trans (sectionEq p).symm⟩

def HasCoverOrder (P Q : Ideal (IncidenceAmbient n)) [Q.IsPrime] (p : Perm n) (r : ℕ) : Prop :=
  let R := localRingOn P Q
  ∃ (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (π : R) (e : Rˣ),
      Ideal.span {π} = IsLocalRing.maximalIdeal R ∧
        algebraMap _ R (pivotForm p) = ↑e * π ^ r

theorem incidencePatch_order {P Q : Ideal (IncidenceAmbient n)} [P.IsPrime] [Q.IsPrime]
    {z p : Perm n} {a b : Fin n} {output : Bool} (ab : a < b) (np : pivotForm p ∉ P) (zeroQ : pivotForm p ∈ Q)
    (patch : incidencePatchAt P Q z p a b output)
    (side : (output = true ∧ p = z * Equiv.swap a b ∧ inversionLength p = inversionLength z + 1) ∨
      (output = false ∧ z = p * Equiv.swap a b ∧ inversionLength z = inversionLength p + 1)) :
    HasCoverOrder P Q p (b.val - a.val) := by
  let R := localRingOn P Q
  obtain ⟨le,L,diag,lower,closed,parameter,sectionEq⟩ := patch
  have dom : IsDomain R := localRingOn_domain le
  have loc : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let G := (removeCoverEntry L a b).submatrix z.symm z.symm
  let t := L b a
  have shape : ((UnitUpper G ∧ z a < z b) ∨ (UnitUpper G.transpose ∧ z b < z a)) ∧ p = z * Equiv.swap a b := by
    rcases side with ⟨rfl,eq,len⟩ | ⟨rfl,eq,len⟩
    · exact ⟨Or.inl ⟨(schubert_cover_patch ab eq len L diag lower).mp closed,BruhatCover.ascending ab eq len⟩,eq⟩
    · refine ⟨Or.inr ⟨(opposite_cover_patch ab eq len L diag lower).mp closed,?_⟩,?_⟩
      · have asc := BruhatCover.ascending ab eq len
        simpa [eq] using asc
      · simp [eq,mul_assoc]
  have line : L.submatrix z.symm id = G * rootLine z a b t := by
    rw [rootLine_eq_matrix,Matrix.submatrix_mul_equiv,cover_patch_right_inverse L ab]
  rw [line,shape.2] at sectionEq
  obtain ⟨e,he⟩ := (cover_patch_pivot_product z ab G shape.1 t).trans sectionEq
  rw [← shape.2] at he
  have nz : t ≠ 0 := by
    intro ht
    apply localRingOn_nonzero le np
    rw [← he,ht,zero_pow (Nat.sub_ne_zero_of_lt ab),zero_mul]
  have maximal : Q.map (algebraMap (IncidenceAmbient n) R) = IsLocalRing.maximalIdeal R := by
    change Q.map ((Ideal.Quotient.mk _).comp (algebraMap _ (Localization.AtPrime Q))) = _
    rw [← Ideal.map_map,Localization.AtPrime.map_eq_maximalIdeal,IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have vanish := Ideal.mem_map_of_mem (algebraMap (IncidenceAmbient n) R) zeroQ
  rw [maximal] at vanish
  have gen : Ideal.span {t} = IsLocalRing.maximalIdeal R := by
    apply le_antisymm _ (maximal ▸ parameter)
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change ¬ IsUnit t
    intro ht
    apply (show ¬ IsUnit _ from vanish)
    rw [← he]
    exact (ht.pow _).mul e.isUnit
  have nonfield : ¬ IsField R := by
    intro field
    have H := IsLocalRing.isField_iff_maximalIdeal_eq.mp field
    exact nz (Ideal.span_singleton_eq_bot.mp (gen.trans H))
  have principal : (IsLocalRing.maximalIdeal R).IsPrincipal := ⟨t,gen.symm⟩
  have dvr : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R nonfield).out 4 0).mp principal
  exact ⟨dom,dvr,t,e,gen,he.symm.trans (mul_comm ..)⟩

theorem HasCoverOrder.localMult_eq {P Q : Ideal (IncidenceAmbient n)} [Q.IsPrime]
    {p : Perm n} {r : ℕ} (h : HasCoverOrder P Q p r) :
    localMult (P ⊔ Ideal.span {pivotForm p}) Q = r := by
  obtain ⟨_,_,π,e,gen,eq⟩ := h
  exact localMult_eq_of_dvr_order P Q _ π e _ gen eq

theorem output_cover_comparison {u v w z : Perm n} {a b : Fin n}
    (H : coverKernelContains (incidenceCone u v w) (incidenceCone u v z) z a b)
    (ab : a < b) (eq : w = z * Equiv.swap a b) (len : inversionLength w = inversionLength z + 1)
    (uz : Bruhat u z) (vz : Bruhat v z) :
    let P := incidenceCone u v w
    let Q := incidenceCone u v z
    P ⊔ Ideal.span {pivotForm w} ≤ Q ∧ HasCoverOrder P Q w (b.val - a.val) := by
  have zw : Bruhat z w := .single ⟨a,b,ab,eq,len⟩
  have van : pivotForm w ∈ incidenceCone u v z := by
    by_contra hn
    have := (pivot_bounds vz hn).2.length_le
    omega
  have localChart := incidencePatchAt_of_kernel (vz.trans zw) (Or.inl ⟨rfl,rfl⟩) (incidenceCone_output_nonzero uz vz) H
  exact ⟨sup_le H.1 ((Ideal.span_singleton_le_iff_mem _).mpr van),
    incidencePatch_order ab (incidenceCone_output_nonzero (uz.trans zw) (vz.trans zw)) van localChart (Or.inl ⟨rfl,eq,len⟩)⟩

theorem input_cover_comparison {u v w z : Perm n} {a b : Fin n}
    (H : coverKernelContains (incidenceCone u v w) (incidenceCone u z w) z a b)
    (ab : a < b) (eq : z = v * Equiv.swap a b) (len : inversionLength z = inversionLength v + 1)
    (zw : Bruhat z w) :
    let P := incidenceCone u v w
    let Q := incidenceCone u z w
    P ⊔ Ideal.span {pivotForm v} ≤ Q ∧ HasCoverOrder P Q v (b.val - a.val) := by
  have vz : Bruhat v z := .single ⟨a,b,ab,eq,len⟩
  have van : pivotForm v ∈ incidenceCone u z w := by
    by_contra hn
    have := (pivot_bounds zw hn).1.length_le
    omega
  have localChart := incidencePatchAt_of_kernel (vz.trans zw) (Or.inr ⟨rfl,rfl⟩) (incidenceCone_input_nonzero (u := u) zw) H
  exact ⟨sup_le H.1 ((Ideal.span_singleton_le_iff_mem _).mpr van),
    incidencePatch_order ab (incidenceCone_input_nonzero (u := u) (vz.trans zw)) van localChart (Or.inr ⟨rfl,eq,len⟩)⟩

def outputBoundary (u v w : Perm n) : Finset (Perm n) := by
  classical exact (lowerCovers w).filter fun z => Bruhat u z ∧ Bruhat v z

def inputBoundary (v w : Perm n) : Finset (Perm n) := by
  classical exact (higherCovers v).filter fun z => Bruhat z w

/-- Only the exhaustive direction of the top-prime classification. -/
def topPrimeCover (n : ℕ) : Prop :=
  ∀ (u v w : Perm n), Bruhat u w → Bruhat v w → v ≠ w →
  ∀ Q : Ideal (IncidenceAmbient n), Q.IsPrime → ¬ irrelevant ℚ ≤ Q → chartDim u v w ≤ primeDimension ℚ Q →
    (incidenceCone u v w ⊔ Ideal.span {pivotForm v} ≤ Q → ∃ z ∈ inputBoundary v w, incidenceCone u z w = Q) ∧
    (incidenceCone u v w ⊔ Ideal.span {pivotForm w} ≤ Q → ∃ z ∈ outputBoundary u v w, incidenceCone u v z = Q)

private theorem cover_top_set {P : Ideal (IncidenceAmbient n)} [P.IsPrime] {F : IncidenceAmbient n}
    (nz : F ∉ P) {d : ℕ} (dim : primeDimension ℚ P = d+2) (T : Finset (Ideal (IncidenceAmbient n)))
    (data : ∀ Q ∈ T, (P ⊔ Ideal.span {F}) ≤ Q ∧ Q.IsPrime ∧ ¬ irrelevant ℚ ≤ Q ∧ primeDimension ℚ Q = d+1)
    (all : ∀ Q : Ideal (IncidenceAmbient n), P ⊔ Ideal.span {F} ≤ Q → Q.IsPrime → ¬ irrelevant ℚ ≤ Q →
      d+1 ≤ primeDimension ℚ Q → Q ∈ T) : IsTopSet (P ⊔ Ideal.span {F}) d T := by
  refine ⟨?_,all⟩
  intro Q mem
  obtain ⟨le,prime,rel,dimQ⟩ := data Q mem
  refine ⟨⟨⟨prime,le⟩,?_⟩,rel,dimQ⟩
  rintro J ⟨pj,cut⟩ jq
  by_contra no
  have one := prime_dimension_lt (K := ℚ) pj prime (lt_of_le_not_ge jq no)
  have pl : P ≤ J := le_sup_left.trans cut
  have strict : ¬ J ≤ P := fun back => nz (back ((le_sup_right.trans cut) (Ideal.subset_span (by simp))))
  have two := prime_dimension_lt (K := ℚ) (inferInstance : P.IsPrime) pj (lt_of_le_not_ge pl strict)
  omega

private theorem cover_sum {α : Type} [DecidableEq α] (T : Finset α) (q : α → Ideal (IncidenceAmbient n))
    (inj : Set.InjOn q (T : Set α)) (P : Ideal (IncidenceAmbient n)) (F : IncidenceAmbient n)
    (D : Ideal (IncidenceAmbient n) → ℚ) (s : ℚ) (M c : α → ℚ)
    (deg : ∀ z ∈ T, s * D (q z) = M z) (mult : ∀ z ∈ T, (localMult (P ⊔ Ideal.span {F}) (q z) : ℚ) = c z) :
    s * (∑ Q ∈ T.image q, (localMult (P ⊔ Ideal.span {F}) Q : ℚ) * D Q) = ∑ z ∈ T, c z * M z := by
  classical
  rw [Finset.sum_image fun x hx y hy => inj hx hy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z hz => by rw [mult z hz,← deg z hz]; ring

theorem divisorStep_of_topPrimes (patch : incidencePatchContains n) (complete : topPrimeCover n) : divisorStep n := by
  classical
  intro f hf u v w hu hv ne
  let P := incidenceCone u v w
  let d := chartDim u v w - 1
  let C := segreShift f
  let μ := segreWeight f
  let D := projLeading (entryWeight f) μ C (k := ℚ)
  let s := ∏ i : Entry n, (entryWeight f i : ℚ)
  have pos := chartDim_pos_of_ne (u := u) hv ne
  have dd : d+1 = chartDim u v w := by dsimp [d]; omega
  have dim : primeDimension ℚ P = d+2 := (incidenceCone_primeDimension hu hv).trans (by omega)
  have cp := complete u v w hu hv ne
  have ub := inversion_bound u
  have inD (z) (hz : z ∈ inputBoundary v w) :
      let Q := incidenceCone u z w
      P ⊔ Ideal.span {pivotForm v} ≤ Q ∧ ¬ irrelevant ℚ ≤ Q ∧ primeDimension ℚ Q = d+1 ∧
        (localMult (P ⊔ Ideal.span {pivotForm v}) Q : ℚ) = coverWeight v z := by
    obtain ⟨cover,zw⟩ := Finset.mem_filter.mp (show z ∈ (higherCovers v).filter _ from hz)
    obtain ⟨a,b,ab,eq,len⟩ := (Finset.mem_filter.mp cover).2
    obtain ⟨le,ord⟩ := input_cover_comparison ((patch u v w z a b ab).2 eq len hu zw) ab eq len zw
    refine ⟨le,incidenceCone_relevant hu zw,?_,?_⟩
    · rw [incidenceCone_primeDimension hu zw,dd]
      have := zw.length_le
      unfold chartDim
      omega
    · rw [ord.localMult_eq,coverWeight_eq ab eq len,Nat.cast_sub (show a.val ≤ b.val from ab.le)]
  have outD (z) (hz : z ∈ outputBoundary u v w) :
      let Q := incidenceCone u v z
      P ⊔ Ideal.span {pivotForm w} ≤ Q ∧ ¬ irrelevant ℚ ≤ Q ∧ primeDimension ℚ Q = d+1 ∧
        (localMult (P ⊔ Ideal.span {pivotForm w}) Q : ℚ) = coverWeight z w := by
    obtain ⟨cover,uz,vz⟩ := Finset.mem_filter.mp (show z ∈ (lowerCovers w).filter _ from hz)
    obtain ⟨a,b,ab,eq,len⟩ := (Finset.mem_filter.mp cover).2
    obtain ⟨le,ord⟩ := output_cover_comparison ((patch u v w z a b ab).1 eq len uz vz) ab eq len uz vz
    refine ⟨le,incidenceCone_relevant uz vz,?_,?_⟩
    · rw [incidenceCone_primeDimension uz vz,dd]
      have := vz.length_le
      unfold chartDim
      omega
    · rw [ord.localMult_eq,coverWeight_eq ab eq len,Nat.cast_sub (show a.val ≤ b.val from ab.le)]
  have nzv := incidenceCone_input_nonzero (u := u) hv
  have nzw := incidenceCone_output_nonzero hu hv
  have ti := cover_top_set (d := d) nzv dim ((inputBoundary v w).image fun z => incidenceCone u z w) (by
    rintro Q m
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp m
    have H := inD z hz
    exact ⟨H.1,inferInstance,H.2.1,H.2.2.1⟩) (by
    intro Q le pq rel high
    exact Finset.mem_image.mpr ((cp Q pq rel (dd ▸ high)).1 le))
  have to' := cover_top_set (d := d) nzw dim ((outputBoundary u v w).image fun z => incidenceCone u v z) (by
    rintro Q m
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp m
    have H := outD z hz
    exact ⟨H.1,inferInstance,H.2.1,H.2.2.1⟩) (by
    intro Q le pq rel high
    exact Finset.mem_image.mpr ((cp Q pq rel (dd ▸ high)).2 le))
  let wt := shiftedWeight C (entryWeight f) μ
  have cast (p : Perm n) : (wt (Sum.inr (segrePivot p)) : ℤ) = C + μ (segrePivot p) :=
    Int.toNat_of_nonneg (segreShift_pos f _).le
  have piece (p : Perm n) : pivotForm p ∈ biPiece ℚ wt (toLex (1,(wt (Sum.inr (segrePivot p)) : ℤ))) :=
    isWeightedHomogeneous_X ℚ (biWeight wt) _
  have E := divisor_difference_formula (entryWeight_pos hf) (segreShift_pos f) (incidenceCone_isPrime u v w)
    (incidenceCone_bihomogeneous f hf C (segreShift_pos f) u v w) (incidenceCone_relevant hu hv) dim
    _ _ nzv nzw _ _ (cast v) (cast w) (piece v) (piece w) ti to'
  have lead {a b c : Perm n} (ac : Bruhat a c) (bc : Bruhat b c) :
      s * D (incidenceCone a b c) = M_geom Bruhat f hf a b c :=
    incidenceCone_projLeading_eq_M_geom f hf C (segreShift_pos f) ac bc
  have toW {z} (hz : z ∈ inputBoundary v w) : Bruhat z w := (Finset.mem_filter.mp hz).2
  have fromUV {z} (hz : z ∈ outputBoundary u v w) : Bruhat u z ∧ Bruhat v z := (Finset.mem_filter.mp hz).2
  have I := cover_sum (inputBoundary v w) (fun z => incidenceCone u z w)
    (fun _ hx _ hy => incidenceCone_input_injective (toW hx) (toW hy)) P (pivotForm v) D s
    (fun z => M_geom Bruhat f hf u z w) (coverWeight v) (fun _ hz => lead hu (toW hz)) (fun z hz => (inD z hz).2.2.2)
  have O := cover_sum (outputBoundary u v w) (fun z => incidenceCone u v z) (fun _ hx _ hy =>
    incidenceCone_output_injective (fromUV hx).1 (fromUV hx).2 (fromUV hy).1 (fromUV hy).2) P (pivotForm w) D s
    (fun z => M_geom Bruhat f hf u v z) (fun z => coverWeight z w) (fun _ hz => lead (fromUV hz).1 (fromUV hz).2)
    (fun z hz => (outD z hz).2.2.2)
  have fillI : (∑ z ∈ inputBoundary v w, coverWeight v z * M_geom Bruhat f hf u z w) =
      ∑ z ∈ higherCovers v, coverWeight v z * M_geom Bruhat f hf u z w := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro z hz hn
    have no : ¬ Bruhat z w := fun m => hn (Finset.mem_filter.mpr ⟨hz,m⟩)
    simp [M_geom,no]
  have fillO : (∑ z ∈ outputBoundary u v w, coverWeight z w * M_geom Bruhat f hf u v z) =
      ∑ z ∈ lowerCovers w, coverWeight z w * M_geom Bruhat f hf u v z := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro z hz hn
    have no : ¬ (Bruhat u z ∧ Bruhat v z) := fun m => hn (Finset.mem_filter.mpr ⟨hz,m⟩)
    simp [M_geom,no]
  dsimp only
  rw [← fillI,← fillO,← I,← O,← lead hu hv,← segreWeight_difference]
  linear_combination s * E

end

end OMA.S_arxiv_2608_17378.Sweep
