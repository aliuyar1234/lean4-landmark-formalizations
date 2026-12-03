import SchubertAlg.Chevalley
import SchubertGeom.SweepCore
import SchubertGeom.StabilizerDiag

namespace OMA.S_arxiv_2608_17378.Sweep.TorusSwap

open MvPolynomial Matrix Finsupp StabilizerDiag

noncomputable section

variable {ι : Type} {K : Type} [Field K] [Algebra ℚ K]

/-- A relation vanishing at every rational dilation vanishes degree by degree. -/
theorem kernel_components_of_dilations (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (wt : ι → ℕ)
    (action : ∀ s : ℚ, s ≠ 0 → ∃ σ : K →ₐ[ℚ] K,
      ∀ i, σ (φ (X i)) = (algebraMap ℚ K s) ^ wt i * φ (X i))
    (p : MvPolynomial ι ℚ) (hp : φ p = 0) (m : ℕ) :
    φ (weightedHomogeneousComponent wt m p) = 0 := by
  classical
  let F : Polynomial K := ∑ d ∈ p.support, Polynomial.monomial (weight wt d) (φ (monomial d (coeff d p)))
  have root (s : ℚ) (hs : s ≠ 0) : F.IsRoot (algebraMap ℚ K s) := by
    obtain ⟨σ,hσ⟩ := action s hs
    have mono (d : ι →₀ ℕ) (c : ℚ) :
        σ (φ (monomial d c)) = φ (monomial d c) * (algebraMap ℚ K s) ^ weight wt d := by
      have eval := MvPolynomial.aeval_unique φ
      have form : φ (monomial d c) = _ := (DFunLike.congr_fun eval _).trans (aeval_monomial _ _ _)
      rw [form]
      simp only [map_mul,AlgHom.commutes,Finsupp.prod,map_prod,map_pow,Function.comp_apply,hσ,mul_pow,Finset.prod_mul_distrib]
      simp only [weight,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      simp only [Nat.mul_comm (wt _)]
      ring
    change F.eval _ = 0
    rw [show (0 : K) = σ (φ p) by simp [hp]]
    conv_rhs => rw [p.as_sum,map_sum,map_sum]
    simp [F,Polynomial.eval_finsetSum,mono]
  have zero : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioi_infinite (0 : ℚ)).image (algebraMap ℚ K).injective.injOn).mono
    rintro _ ⟨s,hs,rfl⟩
    exact root s (ne_of_gt hs)
  have hc := congrArg (fun P : Polynomial K => P.coeff m) zero
  simpa [F,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,weightedHomogeneousComponent_apply,
    Finset.sum_filter,apply_ite φ,eq_comm] using hc

private def stretch (g : ι → ℚˣ) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
  aeval fun i => C (g i : ℚ) * X i

private theorem stretch_inv (g : ι → ℚˣ) :
    (stretch g).comp (stretch fun i => (g i)⁻¹) = AlgHom.id ℚ _ := by
  apply algHom_ext
  intro i
  simp only [stretch,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,AlgHom.id_apply]
  change C _ * (C _ * X i) = _
  rw [← mul_assoc,← map_mul]; simp

def parameterScaling {d : ℕ} (g : ℕ → ℚˣ) : ChartField d ≃ₐ[ℚ] ChartField d :=
  let v : Fin d → ℚˣ := fun i => g i.val
  let e := AlgEquiv.ofAlgHom (stretch v) (stretch fun i => (v i)⁻¹) (stretch_inv v)
    (by simpa using stretch_inv (fun i => (v i)⁻¹))
  IsFractionRing.algEquivOfAlgEquiv e

theorem parameterScaling_apply {d : ℕ} (g : ℕ → ℚˣ) (k : ℕ) :
    parameterScaling (d := d) g (parameter d k) =
      algebraMap ℚ (ChartField d) (g k : ℚ) * parameter d k := by
  by_cases h : k < d
  · simp [parameterScaling,parameter,h,IsFractionRing.algEquivOfAlgEquiv_algebraMap,stretch]
    exact (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin d) ℚ) (ChartField d) _).symm
  · simp [parameter,h]

variable {n d : ℕ}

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

theorem transporter_torus (u v w : Perm n) (r : Fin n → ℚˣ) :
    ∃ σ : ChartField (chartDim u v w) ≃ₐ[ℚ] ChartField (chartDim u v w),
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
  exact ⟨σ, (echelon_cov σ.toAlgHom w A.1 (hA _ scA)).mul st |>.mul
    (cov_inv σ _ _ _ (echelon_cov σ.toAlgHom w B.1 (hB _ scB)))⟩

theorem chartMap_ker_weightedHomogeneous (f : Fin n → ℤ) (hf : StrictMono f)
    (u v w : Perm n) (P : MvPolynomial (Entry n) ℚ) (hp : P ∈ RingHom.ker (chartMap u v w).toRingHom)
    (m : ℕ) : weightedHomogeneousComponent (entryWeight f) m P ∈ RingHom.ker (chartMap u v w).toRingHom := by
  apply kernel_components_of_dilations _ _ _ P hp m
  intro s hs
  let t := Units.mk0 s hs
  obtain ⟨σ,h⟩ := transporter_torus u v w (fun i => t ^ (-f i))
  refine ⟨σ.toAlgHom,fun p => ?_⟩
  simp only [chartMap,aeval_X,AlgEquiv.coe_toAlgHom]
  rw [h]
  congr 1
  have ha : (entryWeight f p : ℤ) = f p.1.2 - f p.1.1 := Int.toNat_of_nonneg (sub_nonneg.mpr (hf p.2).le)
  rw [div_eq_mul_inv,← _root_.zpow_sub,show -f p.1.1 - -f p.1.2 = _ from (by omega : -f p.1.1 - -f p.1.2 = (entryWeight f p : ℤ)),zpow_natCast]
  simp [t]

section Unitriangular

variable {R S : Type} [CommRing R] [CommRing S]

theorem upperMatrix_unit (x : Entry n → R) : UnitUpper (upperMatrix x) :=
  ⟨fun i => by simp [upperMatrix],fun i j h => by simp [upperMatrix,h.ne',h.asymm]⟩

private theorem generated_upper {A : Sq n R} (h : A ∈ adjacentGenerated n R) : UnitUpper A := by
  induction h using Submonoid.closure_induction_right with
  | one => exact ⟨fun _ => by simp, fun _ _ h => by simp [h.ne']⟩
  | mul_right B _ y hy ih =>
    obtain ⟨i,j,c,e,rfl⟩ := hy
    exact ih.transvection (by change i.val < j.val; omega) c

theorem upper_inverse {A : Sq n R} (h : UnitUpper A) :
    UnitUpper A⁻¹ ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  obtain ⟨B,hB,e⟩ := generated_inverse (unitUpper_generated A h)
  rw [Matrix.inv_eq_right_inv e]
  exact ⟨generated_upper hB,e,mul_eq_one_comm.mp e⟩

theorem map_upper_inverse (φ : R →+* S) (A : Sq n R) (h : UnitUpper A) :
    φ.mapMatrix A⁻¹ = (φ.mapMatrix A)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,(upper_inverse h).2.1,map_one]

def invSubst (n : ℕ) : MvPolynomial (Entry n) ℚ →ₐ[ℚ] MvPolynomial (Entry n) ℚ :=
  aeval (entries ((upperMatrix X : Sq n (MvPolynomial (Entry n) ℚ))⁻¹))

theorem invSubst_matrix [Algebra ℚ R] (φ : MvPolynomial (Entry n) ℚ →ₐ[ℚ] R) :
    φ.toRingHom.mapMatrix ((upperMatrix X : Sq n (MvPolynomial (Entry n) ℚ))⁻¹) =
      (upperMatrix (fun i => φ (X i)))⁻¹ := by
  rw [map_upper_inverse _ _ (upperMatrix_unit _)]
  congr 1
  ext i j
  change φ (if h : i < j then X ⟨(i,j),h⟩ else if i = j then 1 else 0) = _
  split <;> rename_i h <;> simp [upperMatrix,h,apply_ite φ]

private theorem invSubst_twice (n : ℕ) : (invSubst n).comp (invSubst n) = AlgHom.id ℚ _ := by
  apply algHom_ext
  intro i
  have E := invSubst_matrix (invSubst n)
  have he : upperMatrix (fun i : Entry n => invSubst n (X i)) = (upperMatrix X : Sq n (MvPolynomial (Entry n) ℚ))⁻¹ := by
    simp only [invSubst,aeval_X]
    exact upperMatrix_entries _ (upper_inverse (upperMatrix_unit _)).1
  rw [he,Matrix.inv_eq_right_inv (upper_inverse (upperMatrix_unit (X (R := ℚ) (σ := Entry n)))).2.2] at E
  simp only [AlgHom.comp_apply,invSubst,aeval_X,AlgHom.id_apply]
  exact
    (congrArg (fun M : Sq n (MvPolynomial (Entry n) ℚ) => entries M i) E).trans
      (by simp [entries,upperMatrix,i.2] : entries (upperMatrix X) i = X i)

def invMap (n : ℕ) : MvPolynomial (Entry n) ℚ ≃ₐ[ℚ] MvPolynomial (Entry n) ℚ :=
  AlgEquiv.ofAlgHom (invSubst n) (invSubst n) (invSubst_twice n) (invSubst_twice n)

theorem invMap_involutive (n : ℕ) : Function.Involutive (invMap n) :=
  fun p => DFunLike.congr_fun (invSubst_twice n) p

end Unitriangular

private theorem inverse_entry_weight (f : Fin n → ℤ) (hf : StrictMono f) (i j : Fin n) (hij : i ≤ j) :
    let U : Sq n (MvPolynomial (Entry n) ℚ) := upperMatrix X
    IsWeightedHomogeneous (entryWeight f) (U⁻¹ i j) (f j - f i).toNat := by
  let U : Sq n (MvPolynomial (Entry n) ℚ) := upperMatrix X
  have inv := upper_inverse (upperMatrix_unit (X (R := ℚ) (σ := Entry n)))
  change IsWeightedHomogeneous _ (U⁻¹ i j) _
  rcases hij.eq_or_lt with e | lt
  · subst j
    rw [show U⁻¹ i i = 1 from inv.1.1 i]; simpa using isWeightedHomogeneous_one ℚ (entryWeight f)
  · let T := Finset.univ.erase i
    have eq := congrArg (fun A : Sq n (MvPolynomial (Entry n) ℚ) => A i j) inv.2.1
    change (∑ k, U i k * U⁻¹ k j) = (1 : Sq n (MvPolynomial (Entry n) ℚ)) i j at eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show U i i = 1 from (upperMatrix_unit _).1 i,one_mul,Matrix.one_apply_ne lt.ne] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    apply IsWeightedHomogeneous.neg
    apply (weightedHomogeneousSubmodule ℚ (entryWeight f) _).sum_mem
    intro k hk
    have ne := Finset.ne_of_mem_erase hk
    rcases lt_or_gt_of_ne ne with low | high
    · simp [U,upperMatrix,low.asymm,low.ne']
    · by_cases hkj : k ≤ j
      · have hk' := inverse_entry_weight f hf k j hkj
        have hU : U i k = X ⟨(i,k),high⟩ := by simp [U,upperMatrix,high]
        rw [hU]
        have hh := (isWeightedHomogeneous_X ℚ (entryWeight f) ⟨(i,k),high⟩).mul hk'
        have e : entryWeight f ⟨(i,k),high⟩ + (f j - f k).toNat = (f j - f i).toNat := by
          have := hf high; have := hf.monotone hkj
          change (f k-f i).toNat + (f j-f k).toNat = _; omega
        exact e ▸ hh
      · rw [show U⁻¹ k j = 0 from inv.1.2 k j (lt_of_not_ge hkj),mul_zero]
        exact (weightedHomogeneousSubmodule _ _ _).zero_mem
termination_by j.val - i.val
decreasing_by change i.val < k.val at high; change k.val ≤ j.val at hkj; omega

theorem invMap_weight (f : Fin n → ℤ) (hf : StrictMono f)
    (p : MvPolynomial (Entry n) ℚ) (m : ℕ) (h : IsWeightedHomogeneous (entryWeight f) p m) :
    IsWeightedHomogeneous (entryWeight f) (invMap n p) m := by
  classical
  let wt := entryWeight f
  conv in invMap n p => rw [p.as_sum,map_sum]
  apply (weightedHomogeneousSubmodule ℚ wt m).sum_mem
  intro a ha
  change IsWeightedHomogeneous wt (aeval _ (monomial a (coeff a p))) m
  rw [aeval_monomial]
  apply IsWeightedHomogeneous.C_mul
  rw [← h (MvPolynomial.mem_support_iff.mp ha)]
  change IsWeightedHomogeneous wt (∏ i ∈ a.support, _ ^ a i) (∑ i ∈ a.support, a i • wt i)
  apply IsWeightedHomogeneous.prod
  intro i _
  exact (inverse_entry_weight f hf i.1.1 i.1.2 i.2.le).pow _

theorem swap_numerics (u v w : Perm n)
    (τ : ChartField (chartDim u v w) ≃ₐ[ℚ] ChartField (chartDim v u w))
    (square : ∀ p, τ (chartMap u v w p) = chartMap v u w (invMap n p))
    (f : Fin n → ℤ) (hf : StrictMono f) :
    codimImage u v w = codimImage v u w ∧
    genericDegree (chartMap u v w) = genericDegree (chartMap v u w) ∧
    imageWeight (chartMap u v w) _ (entryWeight_pos hf) = imageWeight (chartMap v u w) _ (entryWeight_pos hf) ∧
    M_geom Bruhat f hf u v w = M_geom Bruhat f hf v u w := by
  let φ := chartMap u v w
  let ψ := chartMap v u w
  let t := invMap n
  have ran : φ.range.map τ.toAlgHom = ψ.range := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩; exact ⟨t p,(square p).symm⟩
    · rintro ⟨p,rfl⟩; obtain ⟨q,rfl⟩ := t.surjective p
      exact ⟨φ q,⟨q,rfl⟩,square q⟩
  let iso := (Subalgebra.equivMapOfInjective φ.range τ.toAlgHom τ.injective).trans
    (Subalgebra.equivOfEq _ _ ran)
  have dim : imageDim φ = imageDim ψ := congrArg Cardinal.toNat iso.trdeg_eq
  have deg : genericDegree φ = genericDegree ψ := by
    let L := IntermediateField.adjoin ℚ (φ.range : Set (ChartField (chartDim u v w)))
    let L' := IntermediateField.adjoin ℚ (ψ.range : Set (ChartField (chartDim v u w)))
    have er : L.map τ.toAlgHom = L' := by
      rw [show L = _ from rfl,IntermediateField.adjoin_map]
      exact congrArg (IntermediateField.adjoin ℚ) (congrArg SetLike.coe ran)
    let g := (L.equivMap τ.toAlgHom).trans (IntermediateField.equivOfEq er)
    exact Algebra.finrank_eq_of_equiv_equiv g.toRingEquiv τ.toRingEquiv rfl
  refine ⟨congrArg (Fintype.card (Entry n) - ·) dim,deg,?_⟩
  let G := weightedHomogeneousSubmodule ℚ (entryWeight f)
  let P := RingHom.ker φ.toRingHom
  let Q := RingHom.ker ψ.toRingHom
  have eq (p) : p ∈ P ↔ t p ∈ Q := by
    change φ p = 0 ↔ ψ (t p) = 0
    rw [← square]; exact (map_eq_zero_iff _ τ.injective).symm
  have series : GradedDegree.quotientSeries G P = GradedDegree.quotientSeries G Q := by
    ext m
    simp only [GradedDegree.quotientSeries,PowerSeries.coeff_mk]
    congr 1
    let g : G m ≃ₗ[ℚ] G m := {
      toFun := fun p => ⟨t p,invMap_weight f hf p m p.2⟩
      invFun := fun p => ⟨t p,invMap_weight f hf p m p.2⟩
      left_inv := fun p => Subtype.ext (invMap_involutive n p)
      right_inv := fun p => Subtype.ext (invMap_involutive n p)
      map_add' := fun p q => Subtype.ext (map_add t p.val q.val)
      map_smul' := fun a p => Subtype.ext (map_smul t a p.val) }
    apply (Submodule.Quotient.equiv _ _ g _).finrank_eq
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (eq y.val).mp hy
    · intro hx
      exact ⟨g.symm x,(eq _).mpr (show (g (g.symm x)).val ∈ Q from by rw [g.apply_symm_apply]; exact hx),
        g.apply_symm_apply x⟩
  have pd (a b : Perm n) : GradedDegree.primeDimension ℚ (RingHom.ker (chartMap a b w).toRingHom) =
      imageDim (chartMap a b w) := congrArg Cardinal.toNat (Ideal.quotientKerEquivRange _).trdeg_eq
  obtain ⟨F,rep,lead⟩ := imageWeight_of_homogeneous φ _ (entryWeight_pos hf) (chartMap_ker_weightedHomogeneous f hf u v w)
  obtain ⟨H,rep',lead'⟩ := imageWeight_of_homogeneous ψ _ (entryWeight_pos hf) (chartMap_ker_weightedHomogeneous f hf v u w)
  have fe : F = H := GradedDegree.expansion.injective (rep.trans ((congrArg GradedDegree.seriesMap series).trans rep'.symm))
  rw [pd u v,fe] at lead
  rw [pd v u,← dim] at lead'
  have wt := lead.unique lead'
  exact ⟨wt,by simp only [M_geom,wt,deg,φ,ψ]; split_ifs <;> tauto⟩

private def Shape {R : Type} [CommRing R] (w : Perm n) (A : Sq n R) :=
  UnitUpper A ∧ UnitUpper (A.submatrix w w)

private theorem shape_inv {R : Type} [CommRing R] {w : Perm n} {A : Sq n R}
    (h : Shape w A) : Shape w A⁻¹ := by
  exact ⟨(upper_inverse h.1).1,Matrix.inv_submatrix_equiv A w w ▸ (upper_inverse h.2).1⟩

private theorem shape_eq {R : Type} [CommRing R] {w : Perm n} {A B : Sq n R}
    (ha : Shape w A) (hb : Shape w B) (h : ∀ i j, (i,j) ∈ freePairs w → A i j = B i j) :
    A = B := by
  ext i j
  rcases lt_trichotomy i j with ij|rfl|ji
  · rcases lt_or_gt_of_ne (w.symm.injective.ne ij.ne) with e|e
    · exact h i j ((mem_freePairs _ _).mpr ⟨ij,e⟩)
    · simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using (ha.2.2 _ _ e).trans (hb.2.2 _ _ e).symm
  · rw [ha.1.1,hb.1.1]
  · rw [ha.1.2 _ _ ji,hb.1.2 _ _ ji]

private def stabMatrix {R : Type} [CommRing R] (w : Perm n) (t : ℕ → R) : Sq n R := fun i j =>
  if (i,j) ∈ freePairs w then t ((freePairs w).idxOf (i,j)) else (1 : Sq n R) i j

private theorem stabShape {R : Type} [CommRing R] (w : Perm n) (t : ℕ → R) :
    Shape w (stabMatrix w t) := by
  constructor <;> constructor
  · intro i; simp [stabMatrix,mem_freePairs]
  · intro i j h; simp [stabMatrix,mem_freePairs,h.ne',h.asymm]
  · intro i; simp [Matrix.submatrix_apply,stabMatrix,mem_freePairs]
  · intro i j h; simp [Matrix.submatrix_apply,stabMatrix,mem_freePairs,h.ne',h.asymm]

private theorem map_stab {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (w : Perm n) (t : ℕ → R) :
    φ.mapMatrix (stabMatrix w t) = stabMatrix w (φ ∘ t) := by
  ext i j; simp [stabMatrix,apply_ite φ,Matrix.one_apply]

private theorem stab_chart (w : Perm n) (k : ℕ) :
    stabilizerChart d w k = stabMatrix w (fun x => parameter d (k+x)) := by
  ext i j
  rw [stabilizer_all_entries]
  by_cases h : (i,j) ∈ freePairs w
  · have ne := ((mem_freePairs _ _).mp h).1.ne
    simp [stabMatrix,h,ne]
  · simp [stabMatrix,h]

private def Xat (d k : ℕ) : MvPolynomial (Fin d) ℚ :=
  if h : k < d then X ⟨k,h⟩ else 0

private def swapPoly (w : Perm n) (d a b : ℕ) : MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin d) ℚ :=
  let l := freePairs w
  let S := stabMatrix w (fun k => Xat d (a+b+k))
  aeval fun i => if i.val < a then Xat d (b+i.val) else if i.val < a+b then Xat d (i.val-a) else
    if h : i.val-(a+b) < l.length then S⁻¹ (l[i.val-(a+b)]).1 (l[i.val-(a+b)]).2 else X i

private theorem swap_left (w : Perm n) {a b k : ℕ} (h : k < a) (hd : a+b ≤ d) :
    swapPoly w d a b (Xat d k) = Xat d (b+k) := by
  have hk : k < d := by omega
  simp [Xat,hk,swapPoly,h]

private theorem swap_right (w : Perm n) {a b k : ℕ} (h : k < b) (hd : a+b ≤ d) :
    swapPoly w d a b (Xat d (a+k)) = Xat d k := by
  have hk : a+k < d := by omega
  simp [Xat,hk,swapPoly,h]

private theorem swap_stab (w : Perm n) (d a b : ℕ) (hd : a+b+(freePairs w).length ≤ d) :
    (swapPoly w d a b).toRingHom.mapMatrix (stabMatrix w (fun k => Xat d (a+b+k))) =
      (stabMatrix w (fun k => Xat d (a+b+k)))⁻¹ := by
  rw [map_stab]
  apply shape_eq (stabShape ..) (shape_inv (stabShape ..))
  intro i j h
  let l := freePairs w
  let k := l.idxOf (i,j)
  have hk : k < l.length := List.idxOf_lt_length_of_mem h
  have hd' : a+b+k < d := by change a+b+l.length ≤ d at hd; omega
  have hl : l[k] = (i,j) := List.getElem_idxOf _
  simp only [stabMatrix,if_pos h,Function.comp_apply]
  change swapPoly w d a b (Xat d (a+b+k)) = _
  rw [Xat,dif_pos hd',swapPoly,aeval_X]
  simp only [show ¬ a+b+k < a by omega,show ¬ a+b+k < a+b by omega,if_false,Nat.add_sub_cancel_left]
  simp [l,k, List.getElem_idxOf, List.idxOf_lt_length_of_mem h]

private theorem swapPoly_inverse (w : Perm n) (d a b : ℕ) (hd : a+b+(freePairs w).length ≤ d) :
    (swapPoly w d b a).comp (swapPoly w d a b) = AlgHom.id ℚ _ := by
  apply algHom_ext
  intro i
  have x : X i = Xat d i.val := by simp [Xat]
  change swapPoly w d b a (swapPoly w d a b (X i)) = X i
  by_cases ha : i.val < a
  · rw [x,swap_left w ha (by omega),swap_right w ha (by omega)]
  by_cases hb : i.val < a+b
  · let k := i.val-a
    have e : i.val = a+k := by dsimp [k]; omega
    have hk : k < b := by dsimp [k]; omega
    rw [x,e,swap_right w hk (by omega),swap_left w hk (by omega)]
  let l := freePairs w
  let S := stabMatrix w (fun k => Xat d (a+b+k))
  let k := i.val-(a+b)
  have e : a+b+k = i.val := by dsimp [k]; omega
  by_cases hk : k < l.length
  · let p := l[k]
    have pm : p ∈ l := List.getElem_mem _
    have ix : l.idxOf p = k := (freePairs_nodup w).idxOf_getElem _ _
    have hvar : swapPoly w d a b (X i) = S⁻¹ p.1 p.2 := by simp [swapPoly,ha,hb,hk,k,l,S,p] at *
    rw [hvar]
    let φ := swapPoly w d b a
    have hs : φ.toRingHom.mapMatrix S = S⁻¹ := by
      simpa only [S,Nat.add_comm b a,φ] using swap_stab w d b a (by omega)
    have E := map_upper_inverse φ.toRingHom S (stabShape ..).1
    rw [hs,Matrix.inv_eq_right_inv (upper_inverse (stabShape ..).1).2.2] at E
    change φ.toRingHom.mapMatrix S⁻¹ p.1 p.2 = _
    rw [E]
    change (if (p.1,p.2) ∈ l then Xat d (a+b+l.idxOf (p.1,p.2)) else _) = _
    rw [Prod.mk.eta,if_pos pm,ix,e,← x]
  · simp [swapPoly,ha,hb,Nat.add_comm b a,show ¬ i.val < b by omega,show ¬ i.val-(a+b) < l.length from hk,l] at *

private def swapField (w : Perm n) (d a b : ℕ) (hd : a+b+(freePairs w).length ≤ d) :
    ChartField d ≃ₐ[ℚ] ChartField d :=
  IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.ofAlgHom (swapPoly w d a b) (swapPoly w d b a)
    (swapPoly_inverse w d b a (by omega)) (swapPoly_inverse w d a b hd))

private theorem run_count (l : List (Fin (n-1) × Bool)) (p : Sq n (ChartField d) × ℕ) :
    (l.foldl colStep p).2 = p.2 + skips l := by
  induction l generalizing p with
  | nil => simp [skips]
  | cons s l ih => obtain ⟨i,t⟩ := s; cases t <;> simp [colStep,ih,skips]; omega

private theorem col_count (l : List (Fin (n-1) × Bool)) (k : ℕ) :
    (chartColumns (d := d) l k).2 = k + skips l := run_count l _

private theorem col_translate {e : ℕ} (σ : ChartField d ≃ₐ[ℚ] ChartField e)
    (l : List (Fin (n-1) × Bool)) (i j : ℕ)
    (h : ∀ t < skips l, σ (parameter d (i+t)) = parameter e (j+t)) :
    σ.mapMatrix (chartColumns l i).1 = (chartColumns l j).1 := by
  have run (l : List (Fin (n-1) × Bool)) (A : Sq n (ChartField d)) (B : Sq n (ChartField e))
      (ab : σ.mapMatrix A = B) (i j : ℕ)
      (h : ∀ t < skips l, σ (parameter d (i+t)) = parameter e (j+t)) :
      σ.mapMatrix (l.foldl colStep (A,i)).1 = (l.foldl colStep (B,j)).1 := by
    subst B
    induction l generalizing A i j with
    | nil => rfl
    | cons s l ih =>
      obtain ⟨k,b⟩ := s
      cases b with
      | true =>
        apply ih _ i j
        simpa [skips] using h
      | false =>
        let a := (adjacentPositions k).1
        let b := (adjacentPositions k).2
        let C := A.updateCol a (fun x => A x a + parameter d i * A x b)
        have eq : σ.mapMatrix C = (σ.mapMatrix A).updateCol a
            (fun x => (σ.mapMatrix A) x a + parameter e j * (σ.mapMatrix A) x b) := by
          ext x y
          by_cases ey : y = a
          · subst y
            have hz := h 0 (by simp [skips])
            simpa [C] using congrArg (fun z => σ (A x a) + z * σ (A x b)) (by simpa using hz : σ (parameter d i) = parameter e j)
          · simp [C,ey]
        change σ.mapMatrix (l.foldl colStep (C,i+1)).1 = (l.foldl colStep (_,j+1)).1
        refine Eq.trans ?_ (congrArg (fun M => (l.foldl colStep (M,j+1)).1) eq)
        apply ih
        intro t ht
        simpa only [Nat.add_assoc,Nat.add_comm 1] using h (t+1) (by simpa [skips] using ht)
  exact run l 1 1 (map_one _) i j h

private theorem echelon_map {L : Type} [Field L] [Algebra ℚ L] (σ : K ≃ₐ[ℚ] L) (w : Perm n) (A : Sq n K) :
    σ.mapMatrix (echelon w A) = echelon w (σ.mapMatrix A) := by
  have elim (j : Fin n) (T : Sq n K) : σ.mapMatrix ((List.finRange n).foldl (elimStep w j) T) =
      (List.finRange n).foldl (elimStep w j) (σ.mapMatrix T) := by
    apply Eq.symm
    apply List.foldl_hom
    intro N k
    unfold elimStep
    split
    · ext i s; by_cases e : s = j <;> simp [e]
    · rfl
  have pivot (T : Sq n K) (j : Fin n) : σ.mapMatrix (pivotStep w T j) = pivotStep w (σ.mapMatrix T) j := by
    unfold pivotStep; rw [← elim]
    ext i s; by_cases e : s = j <;> simp [e]
  have eq := (List.foldl_hom (l := List.finRange n) (init := A) σ.mapMatrix (fun T j => (pivot T j).symm)).symm
  exact congrArg (fun M : Sq n L => M.submatrix id w.symm) eq

private theorem parameter_Xat (d k : ℕ) :
    parameter d k = algebraMap _ (ChartField d) (Xat d k) := by
  by_cases h : k < d <;> simp [parameter,Xat,h]

private theorem swapField_Xat (w : Perm n) (d a b : ℕ) (hd : a+b+(freePairs w).length ≤ d) (p : MvPolynomial (Fin d) ℚ) :
    swapField w d a b hd (algebraMap _ _ p) = algebraMap _ (ChartField d) (swapPoly w d a b p) := by
  rw [swapField,IsFractionRing.algEquivOfAlgEquiv_algebraMap]; rfl

private theorem swapField_stab (w : Perm n) (d a b : ℕ) (hd : a+b+(freePairs w).length ≤ d) :
    (swapField w d a b hd).mapMatrix (stabilizerChart d w (a+b)) = (stabilizerChart d w (a+b))⁻¹ := by
  let S := stabMatrix w (fun k => Xat d (a+b+k))
  let F := algebraMap (MvPolynomial (Fin d) ℚ) (ChartField d)
  have stab : stabilizerChart d w (a+b) = F.mapMatrix S := by
    rw [stab_chart,map_stab]; congr 1; funext i; exact parameter_Xat .. 
  rw [stab,← map_upper_inverse F S (stabShape ..).1,← swap_stab w d a b hd]
  ext i j
  exact swapField_Xat w d a b hd (S i j)

def flagAt (d : ℕ) (z w : Perm n) (k : ℕ) :=
  echelon w (chartColumns (d := d) (markedWord z (chartWord w)) k).1

private def tripleAt (d : ℕ) (u v w : Perm n) :=
  let a := skips (markedWord v (chartWord w))
  let b := skips (markedWord u (chartWord w))
  flagAt d v w 0 * stabilizerChart d w (a+b) * (flagAt d u w a)⁻¹

private theorem triple_chart (u v w : Perm n) : transporter u v w = tripleAt (chartDim u v w) u v w := by
  simp [transporter,tripleAt,flagAt,col_count]

private theorem upper_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {A : Sq n R}
    (h : UnitUpper A) : UnitUpper (φ.mapMatrix A) :=
  ⟨fun i => (congrArg φ (h.1 i)).trans (map_one φ),fun i j e => (congrArg φ (h.2 i j e)).trans (map_zero φ)⟩

private theorem upper_mul {R : Type} [CommRing R] {A B : Sq n R} (ha : UnitUpper A) (hb : UnitUpper B) :
    UnitUpper (A*B) := generated_upper (Submonoid.mul_mem _ (unitUpper_generated _ ha) (unitUpper_generated _ hb))

private theorem triple_swap (d : ℕ) (u v w : Perm n)
    (hu : Bruhat u w) (hv : Bruhat v w) (dim : d = chartDim u v w)
    (hA : UnitUpper (flagAt d v w 0)) (hB : UnitUpper (flagAt d u w (skips (markedWord v (chartWord w))))) :
    ∃ σ : ChartField d ≃ₐ[ℚ] ChartField d, σ.mapMatrix (tripleAt d u v w) = (tripleAt d v u w)⁻¹ ∧
      UnitUpper (tripleAt d v u w) := by
  let a := skips (markedWord v (chartWord w))
  let b := skips (markedWord u (chartWord w))
  have hd : a+b+(freePairs w).length ≤ d := by
    have e := skips_marked hu; have e' := skips_marked hv
    change b + _ = _ at e
    change a + _ = _ at e'
    rw [freePairs_length,dim]
    have bound := inversion_bound w
    unfold chartDim; omega
  let σ := swapField w d a b hd
  have ha : σ.mapMatrix (flagAt d v w 0) = flagAt d v w b := by
    rw [flagAt,echelon_map]
    congr 1
    apply col_translate
    intro k hk
    simp only [zero_add,parameter_Xat,swapField_Xat,σ,swap_left w (show k < a from hk) (show a+b ≤ d by omega)]
  have hb : σ.mapMatrix (flagAt d u w a) = flagAt d u w 0 := by
    rw [flagAt,echelon_map]
    congr 1
    apply col_translate
    intro k hk
    simp only [zero_add,parameter_Xat,swapField_Xat,σ,swap_right w (show k < b from hk) (show a+b ≤ d by omega)]
  have A := ha ▸ upper_map σ.toRingHom hA
  have B := hb ▸ upper_map σ.toRingHom hB
  have stab : UnitUpper (stabilizerChart d w (a+b)) := by rw [stab_chart]; exact (stabShape ..).1
  have st := swapField_stab w d a b hd
  refine ⟨σ,?_,?_⟩
  · change σ.mapMatrix (flagAt d v w 0 * stabilizerChart d w (a+b) * (flagAt d u w a)⁻¹) =
      (flagAt d u w 0 * stabilizerChart d w (b+a) * (flagAt d v w b)⁻¹)⁻¹
    rw [map_mul,map_mul,show σ.mapMatrix (flagAt d u w a)⁻¹ = (σ.mapMatrix (flagAt d u w a))⁻¹ from matrix_map_inverse σ.toRingEquiv _,
      ha,hb,show σ.mapMatrix (stabilizerChart d w (a+b)) = _ from st,Nat.add_comm b a,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv (upper_inverse A).2.2,Matrix.mul_assoc]
  · change UnitUpper (_ * stabilizerChart d w (b+a) * _)
    rw [Nat.add_comm b a]; exact upper_mul (upper_mul B stab) (upper_inverse A).1

abbrev firstFlag (u v w : Perm n) := flagAt (chartDim u v w) v w 0
abbrev secondFlag (u v w : Perm n) := flagAt (chartDim u v w) u w
  (chartColumns (d := chartDim u v w) (markedWord v (chartWord w)) 0).2

theorem swap_field_of_unitUpper (u v w : Perm n) (hu : Bruhat u w) (hv : Bruhat v w)
    (hA : UnitUpper (firstFlag u v w))
    (hB : UnitUpper (secondFlag u v w)) :
    ∃ τ : ChartField (chartDim u v w) ≃ₐ[ℚ] ChartField (chartDim v u w),
      ∀ p, τ (chartMap u v w p) = chartMap v u w (invMap n p) := by
  let atMap (d : ℕ) (u v : Perm n) := aeval (R := ℚ) (entries (tripleAt d u v w))
  have eq (u v : Perm n) : chartMap u v w = atMap (chartDim u v w) u v := by rw [chartMap,triple_chart]; rfl
  rw [eq,eq]
  rw [show chartDim v u w = chartDim u v w by simp [chartDim,Nat.add_comm (inversionLength v)]]
  simp only [secondFlag,col_count,zero_add] at hB
  obtain ⟨σ,h,upper⟩ := triple_swap _ u v w hu hv rfl hA hB
  refine ⟨σ,fun p => DFunLike.congr_fun (f := σ.toAlgHom.comp (atMap _ u v))
    (g := (atMap _ v u).comp (invMap n).toAlgHom) ?_ p⟩
  apply algHom_ext
  intro i
  have e := invSubst_matrix (atMap (chartDim u v w) v u)
  have restore : upperMatrix (fun i => atMap (chartDim u v w) v u (X i)) = tripleAt _ v u w := by
    simp only [atMap,aeval_X]; exact upperMatrix_entries _ upper
  rw [restore] at e
  change σ (atMap _ u v (X i)) = atMap _ v u (invSubst n (X i))
  simp only [atMap,aeval_X,invSubst]
  exact congrArg (fun M : Sq n (ChartField (chartDim u v w)) => entries M i) (h.trans e.symm)

theorem swap_of_unitUpper (f : Fin n → ℤ) (hf : StrictMono f) (u v w : Perm n)
    (hu : Bruhat u w) (hv : Bruhat v w)
    (hA : UnitUpper (firstFlag u v w))
    (hB : UnitUpper (secondFlag u v w)) :
    codimImage u v w = codimImage v u w ∧ genericDegree (chartMap u v w) = genericDegree (chartMap v u w) ∧
    imageWeight (chartMap u v w) _ (entryWeight_pos hf) = imageWeight (chartMap v u w) _ (entryWeight_pos hf) ∧
    M_geom Bruhat f hf u v w = M_geom Bruhat f hf v u w := by
  obtain ⟨σ,h⟩ := swap_field_of_unitUpper u v w hu hv hA hB
  exact swap_numerics u v w σ h f hf

theorem codimImage_swap (u v w : Perm n) (hu : Bruhat u w) (hv : Bruhat v w)
    (hA : UnitUpper (firstFlag u v w))
    (hB : UnitUpper (secondFlag u v w)) :
    codimImage u v w = codimImage v u w :=
  (swap_of_unitUpper (fun i => (i.val : ℤ)) (fun _ _ h => Int.ofNat_lt.mpr h) u v w hu hv hA hB).1

theorem M_geom_swap (f : Fin n → ℤ) (hf : StrictMono f) (u v w : Perm n)
    (hA : Bruhat u w → Bruhat v w → UnitUpper (firstFlag u v w))
    (hB : Bruhat u w → Bruhat v w → UnitUpper (secondFlag u v w)) :
    M_geom Bruhat f hf u v w = M_geom Bruhat f hf v u w := by
  by_cases hu : Bruhat u w
  · by_cases hv : Bruhat v w
    · exact (swap_of_unitUpper f hf u v w hu hv (hA hu hv) (hB hu hv)).2.2.2
    · simp [M_geom,hv]
  · simp [M_geom,hu]

end
end OMA.S_arxiv_2608_17378.Sweep.TorusSwap
