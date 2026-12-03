import SchubertGeom.RichardsonComplete
import SchubertGeom.IncidenceCore

namespace OMA.S_arxiv_2608_17378.CoverPatch

noncomputable section

open RichardsonIrred RichardsonComplete Sweep Matrix MvPolynomial SegreSlice

variable {n : ℕ} {ι K : Type} [Field K]

private def ratios (p : Perm n) (M : Sq n K) (e : Entry n) :=
  plucker M (e.val.1.val+1) (p * Equiv.swap e.val.1 e.val.2) / plucker M (e.val.1.val+1) p

private theorem flagChart_det {R : Type} [CommRing R] (p : Perm n) (x : Entry n → R) : IsUnit (flagChart p x).det := by
  let L := (flagChart p x).submatrix p id
  have hl : L.IsLowerTriangular := by
    intro i j h
    have hij : i < j := h
    simp [L,flagChart,hij.ne,hij.asymm]
  have d : L.det = 1 := by rw [det_of_isLowerTriangular L hl]; simp [L,flagChart]
  have u : IsUnit L.det := d ▸ isUnit_one
  rw [show L.det = _ from det_permute p (flagChart p x), IsUnit.mul_iff] at u
  exact u.2

private theorem upper_tri {R : Type} [CommRing R] {G : Sq n R} (h : UnitUpper G) :
    G.IsUpperTriangular := fun {i j} hj => h.2 i j hj

private theorem upper_det {R : Type} [CommRing R] {G : Sq n R} (h : UnitUpper G) :
    IsUnit G.det := by
  rw [det_of_isUpperTriangular (upper_tri h)]
  simp [h.1]

private theorem map_plucker {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Sq n R) (k : ℕ) (p : Perm n) :
    plucker (f.mapMatrix M) k p = f (plucker M k p) :=
  (f.map_det (M.submatrix (fun j : Prefix n k => p j.val) Subtype.val)).symm

private theorem genericFlag {v w : Perm n} (hv : Bruhat v w) (d k : ℕ)
    (budget : k + (inversionLength w - inversionLength v) ≤ d) :
    let A := (chartColumns (d := d) (markedWord v (chartWord w)) k).1
    Richardson v w ((echelon w A).submatrix id w) := by
  dsimp only
  obtain ⟨B,hb,bd,e⟩ := chartCell_right_equivalent (chartColumns_cell hv d k budget)
  exact (richardson_mul_upper_iff _ _ hb bd.isUnit _ _).mp
    (e ▸ (richardson_iff_sweep _ _ _).mpr (chartColumns_richardson hv d k budget))

private theorem canonical {v w : Perm n} (hv : Bruhat v w) (d k : ℕ)
    (budget : k + (inversionLength w - inversionLength v) ≤ d) :
    let A := (chartColumns (d := d) (markedWord v (chartWord w)) k).1
    let V := (echelon w A).submatrix id w
    V = flagChart w (fun e => V (w e.val.2) e.val.1) := by
  obtain ⟨C,B,hc,hB,det,eq⟩ := chartColumns_cell hv d k budget
  dsimp only
  rw [eq,echelon_of_cellFrame hc hB det]
  ext i j
  obtain ⟨l,rfl⟩ := w.surjective i
  rcases lt_trichotomy j l with h|h|h
  · simp [flagChart,h]
  · subst l; simp [flagChart,hc.1]
  · simp [flagChart,h.asymm,h.ne,hc.2.2 _ _ h]

private theorem plucker_large {M : Sq n K} {k : ℕ} (h : n ≤ k) (p : Perm n)
    (hm : IsUnit M.det) : plucker M k p ≠ 0 := by
  let e : Prefix n k ≃ Fin n := ⟨Subtype.val, fun i => ⟨i,lt_of_lt_of_le i.isLt h⟩,fun _ => rfl,fun _ => rfl⟩
  change ((M.submatrix p id).submatrix e e).det ≠ 0
  rw [det_submatrix_equiv_self, det_permute]
  exact (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm).ne_zero

private theorem minor_eq {R : Type} [CommRing R] {k : ℕ} (h : k ≤ n) (M : Sq n R) (q : Perm n) :
    pluckerMinor M h (fun i => q (Fin.castLE h i)) = plucker M k q := by
  let e : Fin k ≃ Prefix n k := ⟨fun i => ⟨Fin.castLE h i,i.isLt⟩,
    fun j => ⟨j.val.val,j.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e (M.submatrix (fun j : Prefix n k => q j.val) Subtype.val)

private theorem genericData {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    ∃ b : Entry n → ChartField (chartDim u v w),
      incidencePoint u v w (transporter u v w) (flagChart w b) ∧
      (∀ k, plucker (flagChart w b) k u ≠ 0) ∧
      ∃ x D, (targetSection u v w).submatrix id w = flagChart w x ∧ D.IsUpperTriangular ∧ IsUnit D.det ∧
        transporter u v w * flagChart w b = flagChart w x * D := by
  let d := chartDim u v w
  let A := chartColumns (d := d) (markedWord v (chartWord w)) 0
  let B := chartColumns (d := d) (markedWord u (chartWord w)) A.2
  let V := echelon w A.1
  let U := echelon w B.1
  let H := stabilizerChart d w B.2
  have count : B.2 + stabilizerParameters w = d := chart_parameter_count hu hv
  have e1 : A.2 = 0 + (inversionLength w - inversionLength v) := chartColumns_offset hv 0
  have e2 : B.2 = A.2 + (inversionLength w - inversionLength u) := chartColumns_offset hu A.2
  have bu : A.2 + (inversionLength w - inversionLength u) ≤ d := by omega
  have bv : 0 + (inversionLength w - inversionLength v) ≤ d := by omega
  let Y := U.submatrix id w
  let b := fun (e : Entry n) => Y (w e.val.2) e.val.1
  have yb : Y = flagChart w b := canonical hu d A.2 bu
  have unit := echelon_unitUpper hu d A.2 bu
  have z : transporter u v w * Y = V.submatrix id w * H.submatrix w w := by
    change (V * H * U⁻¹) * U.submatrix id w = _
    rw [Matrix.submatrix_mul_equiv]
    have eq := congrArg (fun M : Sq n (ChartField d) => M.submatrix id w)
      (U.nonsing_inv_mul_cancel_right (V*H) (upper_det unit))
    exact (Matrix.submatrix_mul_equiv (V*H*U⁻¹) U id (Equiv.refl _) w).trans eq
  have hU : UnitUpper (H.submatrix w w) := by
    refine ⟨fun i => (stabilizerChart_unitUpper d w B.2).1 _,?_⟩
    intro i j h
    change stabilizerChart d w B.2 (w i) (w j) = 0
    rw [StabilizerDiag.stabilizer_all_entries]
    simp [StabilizerDiag.mem_freePairs,w.injective.ne h.ne',h.asymm]
  have can := canonical hv d 0 bv
  refine ⟨b,⟨transporter_unitUpper hu hv,flagChart_det _ _,yb ▸ genericFlag hu d A.2 bu,?_⟩,
    ?_,_,H.submatrix w w,can,fun {i j} hij => hU.2 i j hij,upper_det hU,?_⟩
  · rw [← yb,z]
    exact (richardson_mul_upper_iff _ _ (fun {i j} hij => hU.2 i j hij) (upper_det hU) v w).mpr
      (genericFlag hv d 0 bv)
  · intro j
    by_cases hj : j ≤ n
    · obtain ⟨D,hd,_,eq⟩ := chartCell_right_equivalent (chartColumns_cell hu d A.2 bu)
      have nz := (lowerPivots_minor (chartColumns_lowerPivots hu d A.2) hj).trans_ne one_ne_zero
      rw [eq,pluckerMinor_mul_upper _ _ hd] at nz
      rw [← yb,← minor_eq hj]
      exact (mul_ne_zero_iff.mp nz).1
    · exact plucker_large (by omega) _ (flagChart_det _ _)
  · rw [← yb,z]; exact congrArg (fun M => M * H.submatrix w w) can

private abbrev Over (E : Subfield K) (M : Sq n K) := ∀ i j, M i j ∈ E

private theorem overMul {E : Subfield K} {M N : Sq n K} (h : Over E M) (l : Over E N) : Over E (M*N) :=
  fun i j => by rw [mul_apply]; exact E.sum_mem fun t _ => E.mul_mem (h i t) (l t j)

private theorem overRatios {E : Subfield K} {M : Sq n K} (h : Over E M) (p : Perm n) (e : Entry n) :
    ratios p M e ∈ E := by
  have minor (q : Perm n) (k : ℕ) : plucker M k q ∈ E := by
    let B : Sq n E := fun i j => ⟨_,h i j⟩
    exact (map_plucker E.subtype B k q) ▸ (plucker B k q).property
  exact E.div_mem (minor _ _) (minor _ _)

private theorem overChart {p : Perm n} {y : Entry n → K} {E : Subfield K} (h : ∀ i, y i ∈ E) :
    Over E (flagChart p y) := by
  intro i j
  simp only [flagChart]
  split <;> first | exact h _ | split <;> simp

private theorem fullKernel {u v w p : Perm n} (c : PairVars n → ChartField (chartDim u v w))
    (inc : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)))
    (gen : ∀ E : IntermediateField ℚ (ChartField (chartDim u v w)), (∀ j, c j ∈ E) → E = ⊤) :
    RingHom.ker (aeval (R := ℚ) c).toRingHom = incidenceChartIdeal ℚ p u v w := by
  let ψ := aeval (R := ℚ) c
  have le := incidence_specialize inc
  have meet : incidenceChartIdeal ℚ p u v w ≠ ⊤ := by
    intro ht
    rw [ht,top_le_iff] at le
    exact (RingHom.ker_isPrime ψ.toRingHom).ne_top le
  let prime := incidenceChartIdeal_prime meet
  obtain ⟨hu,hv⟩ := incidence_order inc
  apply kernel_eq_of_dimension _ ψ le _ (incidenceChart_trdeg_rat hu hv meet)
  let S : Set (ChartField (chartDim u v w)) := ψ.range
  have full : IntermediateField.adjoin ℚ S = ⊤ := gen _ (fun j =>
    IntermediateField.subset_adjoin ℚ S ⟨X j,by simp [ψ]⟩)
  have dim := adjoin_field_dimension (K := ℚ) S
  rw [full,IntermediateField.topEquiv.trdeg_eq,chart_trdeg,Algebra.adjoin_eq] at dim
  exact dim.le

private theorem mapChart {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Perm n) (x : Entry n → R) :
    f.mapMatrix (flagChart p x) = flagChart p (f ∘ x) := by
  ext i j
  by_cases a : j < p.symm i <;> by_cases b : p.symm i = j <;> simp [flagChart,a,b]

private theorem mapUpper {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Entry n → R) :
    f.mapMatrix (upperMatrix x) = upperMatrix (f ∘ x) := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [upperMatrix,h]
  · subst j; simp [upperMatrix]
  · simp [upperMatrix,h.asymm,h.ne']

private def flagProduct {R : Type} [CommRing R] (M : Sq n R) (I : FlagMinorIndex n) :=
  ∏ j : Fin n, pluckerMinor M j.isLt (I j)

private theorem mapProduct {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Sq n R) (I : FlagMinorIndex n) :
    f (flagProduct M I) = flagProduct (f.mapMatrix M) I := by
  simp only [flagProduct, map_prod, pluckerMinor, RingHom.map_det]
  rfl

private theorem product_upper {K : Type} [Field K] {D : Sq n K} (tri : D.IsUpperTriangular)
    (unit : IsUnit D.det) : ∃ c : K, c ≠ 0 ∧ ∀ (M : Sq n K) I,
      flagProduct (M * D) I = c * flagProduct M I := by
  rw [det_of_isUpperTriangular tri] at unit
  let c := ∏ j : Fin n, ∏ i : Fin (j.val+1),
    D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i)
  refine ⟨c,Finset.prod_ne_zero_iff.mpr (fun _ _ => Finset.prod_ne_zero_iff.mpr
    (fun _ _ => Finset.prod_ne_zero_iff.mp unit.ne_zero _ (Finset.mem_univ _))),?_⟩
  intro M I
  simp only [flagProduct,pluckerMinor_mul_upper M D tri,Finset.prod_mul_distrib]
  exact mul_comm _ _

private def chartPull (p : Perm n) (t : ℚ) : IncidenceAmbient n →ₐ[ℚ] MvPolynomial (PairVars n) ℚ :=
  aeval (Sum.elim (fun e => X (Sum.inl e)) (fun I => C t * flagProduct
    (upperMatrix (fun e => X (Sum.inl e)) * flagChart p (fun e => X (Sum.inr e))) I))

private theorem chartPull_eval {F : Type} [Field F] [Algebra ℚ F]
    (p : Perm n) (t : ℚ) (a b : Entry n → F) (f : IncidenceAmbient n) :
    aeval (Sum.elim a b) (chartPull p t f) =
    aeval (Sum.elim a (fun I => algebraMap ℚ F t *
      flagProduct (upperMatrix a * flagChart p b) I)) f := by
  rw [chartPull,comp_aeval_apply]
  apply congrArg (fun h : Entry n ⊕ FlagMinorIndex n → F => aeval h f)
  funext j
  cases j with
  | inl e => simp
  | inr I =>
    simp only [Sum.elim_inr,map_mul,aeval_C]
    congr 1
    let ψ := (aeval (R := ℚ) (Sum.elim a b)).toRingHom
    change ψ _ = _
    rw [mapProduct,map_mul,mapUpper,mapChart]
    congr 3 <;> funext e <;> simp [ψ]

private abbrev coneAlgebra (k F : Type) [Field k] [Field F] [Algebra k F] :
    Algebra k (ConeField F) := inferInstance

private theorem cone_test {α β F : Type} [Field F] [Algebra ℚ F] [CharZero F]
    (φ : Base ℚ α →ₐ[ℚ] F) (v : β → F) (c : F) (nc : c ≠ 0) (f : Ambient ℚ α β) :
    f ∈ coneKernel φ v ↔ ∀ t : ℚ, aeval (Sum.elim (fun i => φ (X i))
      (fun j => algebraMap ℚ F t * c * v j)) f = 0 := by
  let _ : Algebra ℚ (ConeField F) := coneAlgebra ℚ F
  let a := fun i => φ (X i)
  let poly : Polynomial F := aeval (Sum.elim (fun i => Polynomial.C (a i))
    (fun j => Polynomial.X * Polynomial.C (v j))) f
  let ρ := IsScalarTower.toAlgHom ℚ (Polynomial F) (ConeField F)
  have cone : ρ poly = (coneMap φ v) f := by
    dsimp only [poly,coneMap]
    rw [comp_aeval_apply]
    apply congrArg (fun h : α ⊕ β → ConeField F => aeval h f)
    funext j
    cases j with
    | inl i => exact IsScalarTower.algebraMap_apply F (Polynomial F) (ConeField F) (a i) |>.symm
    | inr j =>
      simp only [Sum.elim_inr,map_mul]
      congr 1
  have ev (t : ℚ) :
      poly.eval (algebraMap ℚ F t * c) = aeval (Sum.elim a
        (fun j => algebraMap ℚ F t * c * v j)) f := by
    let ψ := (Polynomial.aeval (R := F) (algebraMap ℚ F t * c)).restrictScalars ℚ
    change ψ poly = _
    dsimp only [poly]
    rw [comp_aeval_apply]
    apply congrArg (fun h : α ⊕ β → F => aeval h f)
    funext j
    cases j <;> simp [ψ]
    ring
  change coneMap φ v f = 0 ↔ _
  rw [← cone, map_eq_zero_iff ρ (IsFractionRing.injective (Polynomial F) (ConeField F))]
  constructor
  · intro h t
    rw [← ev,h,Polynomial.eval_zero]
  · intro h
    apply poly.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (f := fun t : ℚ => algebraMap ℚ F t * c)
      (fun _ _ eq => (algebraMap ℚ F).injective (mul_right_cancel₀ nc eq))).mono
    rintro _ ⟨t,rfl⟩
    exact (ev t).trans (h t)

private def visible (p u w : Perm n) : Prop :=
  ∃ x : Entry n → ℚ, Richardson u w (flagChart w x) ∧ ∀ k, plucker (flagChart w x) k p ≠ 0

private theorem visible_self {u w : Perm n} (uw : Bruhat u w) : visible w u w :=
  ⟨0,(fixed_richardson w u w).2 ⟨uw,.refl _⟩,fun k => (flagChart_pivot w _ k).trans_ne one_ne_zero⟩

private theorem visible_cover {u w z : Perm n} {a b : Fin n} (ab : a < b)
    (eq : w = z * Equiv.swap a b) (len : inversionLength w = inversionLength z + 1)
    (uz : Bruhat u z) : visible z u w := by
  let M := rootLine w a b (1 : ℚ)
  let x (e : Entry n) : ℚ := if e.val.1 = a ∧ e.val.2 = b then 1 else 0
  have mx : M = flagChart w x := by
    ext i j
    obtain ⟨l,rfl⟩ := w.surjective i
    rcases lt_trichotomy j l with h|h|h
    · simp [M,rootLine,flagChart,h,h.ne,x,eq_comm]
    · subst l
      simp [M,rootLine,flagChart,show ¬(j = a ∧ b = j) from fun e => ab.ne (e.1 ▸ e.2.symm)]
    · simp [M,rootLine,flagChart,h.asymm,h.ne,h.ne',
        show ¬(j = a ∧ b = l) from fun e => (e.1 ▸ e.2 ▸ ab).asymm h]
  have zw : Bruhat z w := .single ⟨a,b,ab,eq,len⟩
  have sw : w * Equiv.swap a b = z := by simp [eq,mul_assoc]
  have desc : w b < w a := by simpa [eq] using BruhatCover.ascending ab eq len
  have unit : UnitUpper ((1 : Sq n ℚ).transpose) := by
    refine ⟨by simp,fun _ _ h => ?_⟩
    simpa using Matrix.one_apply_ne' (α := ℚ) h.ne'
  have piv := cover_patch_pivot_product w ab (1 : Sq n ℚ) (Or.inr ⟨unit,desc⟩) 1
  rw [sw,one_mul,one_pow] at piv
  have nz := Finset.prod_ne_zero_iff.mp (piv.ne_zero_iff.mp one_ne_zero)
  refine ⟨x,mx ▸ (richardson_iff_sweep _ _ _).mpr ⟨rootLine_mem_schubert (.refl w) (sw ▸ zw) _,
    rootLine_mem_opposite (uz.trans zw) (sw ▸ uz) _⟩,?_⟩
  intro k
  by_cases hk : k ≤ n
  · cases k with
    | zero =>
      rw [← minor_eq hk]
      simp [pluckerMinor]
    | succ k =>
      rw [← mx,← minor_eq hk]
      exact nz ⟨k,hk⟩ (Finset.mem_univ _)
  · exact plucker_large (by omega) _ (flagChart_det _ _)

private theorem cone_on_chart {u v w p : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (vis : visible p u w) (f : IncidenceAmbient n) : f ∈ incidenceCone u v w ↔
      ∀ t : ℚ, chartPull p t f ∈ incidenceChartIdeal ℚ p u v w := by
  obtain ⟨b,inc,_,x₀,D,can,td,dd,frame⟩ := genericData hu hv
  let G := transporter u v w
  let a := entries G
  let c := Sum.elim a b
  have ge : upperMatrix a = G := upperMatrix_entries _ inc.1
  have pg : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart w (c ∘ Sum.inr)) := ge ▸ inc
  have grow (E : IntermediateField ℚ (ChartField (chartDim u v w))) (ha : ∀ i, a i ∈ E)
      (hb : ∀ i, b i ∈ E) : E = ⊤ := by
    have hg : Over E.toSubfield G := by
      intro i j
      change transporter u v w i j ∈ E
      rcases lt_trichotomy i j with l|l|l
      · exact ha ⟨(i,j),l⟩
      · subst j; rw [inc.1.1]; exact E.one_mem
      · rw [inc.1.2 _ _ l]; exact E.zero_mem
    apply incidence_chart_generates hu hv E ?_ hg
    let := invertibleOfIsUnitDet D dd
    have back : (transporter u v w * flagChart w b) * D⁻¹ = flagChart w x₀ := by
      rw [frame,mul_nonsing_inv_cancel_right _ _ dd]
    have hx (j) := flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular td) back j
    have h (j) : x₀ j ∈ E.toSubfield := (hx j) ▸ overRatios (overMul hg (overChart hb)) w j
    intro i j
    obtain ⟨l,rfl⟩ := w.surjective j
    change (targetSection u v w).submatrix id w i l ∈ E
    rw [can]; exact overChart h i l
  have ker := fullKernel c pg (fun E h => grow E (fun j => h (.inl j)) (fun j => h (.inr j)))
  rw [← can] at frame
  have piv (k) : plucker (flagChart w b) k p ≠ 0 := by
    let m := plucker (flagChart w (X (R := ℚ))) k p
    have ev {F : Type} [Field F] [Algebra ℚ F] (y : Entry n → F) :
        aeval y m = plucker (flagChart w y) k p := by
      let g := (aeval (R := ℚ) y).toRingHom
      change g _ = _
      rw [← map_plucker,mapChart]
      simp [g,Function.comp_def]
    obtain ⟨x,hx,nz⟩ := vis
    have hm : m ∉ chartIdeal ℚ w u w := fun mem => nz k ((ev x).symm.trans (mem x hx))
    rw [← source_projection_ideal (v := v) hu hv] at hm
    change rename Sum.inr m ∉ incidenceChartIdeal ℚ w u v w at hm
    rw [← ker] at hm
    change aeval c (rename Sum.inr m) ≠ 0 at hm
    rw [aeval_rename] at hm
    exact ev b ▸ hm
  obtain ⟨x,A,ua,da,eq⟩ := (flagChart_open_iff _ inc.2.1 p).mp piv
  let c' := Sum.elim a x
  have pt : incidencePoint u v w G (flagChart p x) := ⟨inc.1,flagChart_det _ _,
    eq ▸ (richardson_mul_upper_iff _ _ ua da u w).mpr inc.2.2.1,by
      rw [← eq,← mul_assoc]; exact (richardson_mul_upper_iff _ _ ua da v w).mpr inc.2.2.2⟩
  have kp := fullKernel c' (show incidencePoint u v w (upperMatrix (c' ∘ Sum.inl))
    (flagChart p (c' ∘ Sum.inr)) from ge ▸ pt) (by
      intro E h
      apply grow E (fun j => h (.inl j))
      let := invertibleOfIsUnitDet A da
      have back : flagChart p x * A⁻¹ = flagChart w b := by rw [← eq,mul_nonsing_inv_cancel_right _ _ da]
      intro j
      exact flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular ua) back j ▸
        overRatios (overChart (E := E.toSubfield) (p := p) (fun j => h (.inr j))) w j)
  obtain ⟨s,ns,mul⟩ := product_upper (td.mul ua) (by rw [det_mul]; exact dd.mul da)
  have targ (I) : flagProduct (upperMatrix a * flagChart p x) I = s * incidenceSegre u v w I := by
    rw [ge,← eq,← Matrix.mul_assoc]
    change flagProduct (transporter u v w * flagChart w b * A) I = _
    rw [frame,Matrix.mul_assoc]
    apply mul
  rw [incidenceCone,cone_test _ _ s ns,← kp]
  apply forall_congr'
  intro t
  change _ ↔ aeval (Sum.elim a x) (chartPull p t f) = 0
  rw [chartPull_eval]
  simp only [targ,← mul_assoc]
  simp only [chartMap,aeval_X]
  rfl

private theorem chart_mono {u v v' w w' p : Perm n} (vv : Bruhat v v') (ww : Bruhat w' w) :
    incidenceChartIdeal ℚ p u v w ≤ incidenceChartIdeal ℚ p u v' w' := by
  intro f hf
  apply (mem_incidenceChartIdeal _ _ _ _ _).mpr
  intro a b h
  have restrict {i j : Perm n} {M : Sq n ℚ} (ij : Bruhat i j) (rich : Richardson j w' M) :
      Richardson i w M := by
    obtain ⟨s,o⟩ := (richardson_iff_sweep _ _ _).mp rich
    exact (richardson_iff_sweep _ _ _).mpr ⟨schubertLocus_mono ww s,oppositeLocus_anti ij o⟩
  exact (mem_incidenceChartIdeal _ _ _ _ _).mp hf a b
    ⟨h.1,h.2.1,restrict (.refl _) h.2.2.1,restrict vv h.2.2.2⟩

theorem incidenceCone_output_le {u v w z : Perm n} {a b : Fin n} (ab : a < b)
    (eq : w = z * Equiv.swap a b) (len : inversionLength w = inversionLength z + 1)
    (uz : Bruhat u z) (vz : Bruhat v z) : incidenceCone u v w ≤ incidenceCone u v z := by
  have zw : Bruhat z w := .single ⟨a,b,ab,eq,len⟩
  intro f hf
  apply (cone_on_chart uz vz (visible_self uz) f).mpr
  intro t
  exact chart_mono (.refl v) zw ((cone_on_chart (uz.trans zw) (vz.trans zw) (visible_cover ab eq len uz) f).mp hf t)

theorem incidenceCone_input_le {u v z w : Perm n} (vz : Bruhat v z) (uw : Bruhat u w)
    (zw : Bruhat z w) : incidenceCone u v w ≤ incidenceCone u z w := by
  intro f hf
  apply (cone_on_chart uw zw (visible_self uw) f).mpr
  intro t
  exact chart_mono vz (.refl _) ((cone_on_chart uw (vz.trans zw) (visible_self uw) f).mp hf t)

private theorem patch_rows (z : Perm n) {a b : Fin n} (ab : a < b) :
    pivotEntryRows z a (z b) = segrePivot (z * Equiv.swap a b) a := by
  funext l
  let i := Fin.castLE a.isLt l
  have ia : i ≤ a := Nat.le_of_lt_succ l.isLt
  have ib : i ≠ b := (ia.trans_lt ab).ne
  by_cases eq : i = a
  · have h : l.val = a.val := congrArg Fin.val eq
    simp [pivotEntryRows,segrePivot,h,show Fin.castLE a.isLt l = a from eq]
  · have h : l.val ≠ a.val := fun e => eq (Fin.ext e)
    simp [pivotEntryRows,segrePivot,h,Equiv.swap_apply_of_ne_of_ne eq ib,i]

private theorem segreMinor {R : Type} [Field R] (A : Sq n R) (z : Perm n) (j : Fin n) :
    pluckerMinor A j.isLt (segrePivot z j) = plucker A (j.val+1) z := minor_eq j.isLt A z

private def flagEval {F : Type} [CommRing F] [Algebra ℚ F]
    (G M : Sq n F) (s : F) : IncidenceAmbient n →ₐ[ℚ] F :=
  aeval (Sum.elim (entries G) (fun I => s * flagProduct M I))

private theorem scalar_extension {F : Type} [Field F] [Algebra ℚ F] [CharZero F]
    (G M : Sq n F) (f : IncidenceAmbient n)
    (h : ∀ t : ℚ, flagEval G M (algebraMap ℚ F t) f = 0) : ∀ s : F, flagEval G M s f = 0 := by
  let φ := aeval (R := ℚ) (entries G)
  have test (c : F) (nc : c ≠ 0) := cone_test φ (flagProduct M) c nc f
  simp only [φ,aeval_X] at test
  intro s
  by_cases ns : s = 0
  · simpa only [ns,map_zero] using h 0
  have zero := (test 1 one_ne_zero).2 (by simpa only [flagEval,mul_one] using h)
  simpa only [flagEval,map_one,one_mul] using (test s ns).1 zero 1

theorem vanishes_on_rational_frame {u v w : Perm n} {d : ℕ} {G Y : Sq n (ChartField d)}
    (inc : incidencePoint u v w G Y) (piv : ∀ k, plucker Y k w ≠ 0)
    {f : IncidenceAmbient n} (hf : f ∈ incidenceCone u v w) (s : ChartField d) :
    flagEval G (G * Y) s f = 0 := by
  obtain ⟨hu,hv⟩ := incidence_order inc
  obtain ⟨b,A,tri,det,eq⟩ := (flagChart_open_iff Y inc.2.1 w).mp piv
  let a := entries G
  let c := Sum.elim a b
  have ge : upperMatrix a = G := upperMatrix_entries _ inc.1
  have pt : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart w (c ∘ Sum.inr)) := by
    change incidencePoint u v w (upperMatrix a) (flagChart w b)
    rw [ge,← eq]
    exact ⟨inc.1,(det_mul Y A) ▸ inc.2.1.mul det,(richardson_mul_upper_iff _ _ tri det _ _).mpr inc.2.2.1,
      (Matrix.mul_assoc G Y A) ▸ (richardson_mul_upper_iff _ _ tri det _ _).mpr inc.2.2.2⟩
  have van (t : ℚ) := incidence_specialize pt ((cone_on_chart hu hv (visible_self hu) f).mp hf t)
  obtain ⟨r,nr,scale⟩ := product_upper tri det
  have allv := scalar_extension G (G * flagChart w b) f (fun t => by
    have e := van t
    change aeval (Sum.elim a b) (chartPull w t f) = 0 at e
    rw [chartPull_eval,ge] at e
    exact e)
  specialize allv (s / r)
  rw [← eq,← Matrix.mul_assoc] at allv
  simpa only [flagEval,scale,← mul_assoc,div_mul_cancel₀ _ nr] using allv

private theorem upper_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {G : Sq n R} (h : UnitUpper G) : UnitUpper (f.mapMatrix G) :=
  ⟨fun i => (congrArg f (h.1 i)).trans f.map_one,fun i j l => (congrArg f (h.2 i j l)).trans f.map_zero⟩

private theorem map_inverse {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Sq n R) (unit : IsUnit M.det) : f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,M.mul_nonsing_inv unit,map_one]

/-- Lift the upper factor of a matrix across a local homomorphism when
the specialized matrix is already upper unitriangular. -/
private theorem lift_upper {R S : Type} [CommRing R] [CommRing S]
    (e : S →+* R) [IsLocalHom e] (D : Sq n S) (gu : UnitUpper (e.mapMatrix D)) :
    ∃ U L : Sq n S, UnitUpper U ∧ L.IsLowerTriangular ∧ IsUnit L.det ∧ D = L * U ∧
      e.mapMatrix U = e.mapMatrix D := by
  let G := e.mapMatrix D
  have inv := TorusSwap.upper_inverse gu
  have od : IsUnit (oppositeDelta D 1) := by
    apply (isUnit_map_iff e _).mp
    rw [map_oppositeDelta,map_one]
    apply (oppositeDelta_iff_common_frame G 1).2
    exact ⟨1,G⁻¹,1,by simp,upper_tri inv.1,Matrix.blockTriangular_one,upper_det inv.1,
      by simp,inv.2.1,one_mul _⟩
  let V := upperChange D 1
  let L := lowerChange D 1
  have vu : UnitUpper V := upperChange_shape _ _
  have low : L.IsLowerTriangular := lowerChange_shape _ _
  have eq : D * V = L := by simpa [adaptedFrame,L,V] using adaptedFrame_eq_lower D 1 od
  refine ⟨V⁻¹,L,(TorusSwap.upper_inverse vu).1,low,(opposite_straightening D 1 od).2.2.2.1,?_,?_⟩
  · rw [← eq,Matrix.mul_assoc,(TorusSwap.upper_inverse vu).2.1,mul_one]
  · have P := congrArg e.mapMatrix eq
    rw [map_mul] at P
    have hu := gu.mul (upper_map e vu)
    have one : e.mapMatrix L = 1 := by
      ext i j
      rcases lt_trichotomy i j with l|l|l
      · change e (L i j) = _
        rw [low l,map_zero,Matrix.one_apply_ne' l.ne']
      · subst j
        rw [← P]
        exact (hu.1 i).trans (Matrix.one_apply_eq _).symm
      · rw [← P,hu.2 i j l,Matrix.one_apply_ne' l.ne]
    rw [TorusSwap.map_upper_inverse e V vu]
    exact Matrix.inv_eq_left_inv (P.trans one)

private theorem lift_incidence {R S : Type} [CommRing R] [CommRing S]
    (e : S →+* R) [IsLocalHom e] {u v w : Perm n} {G Y : Sq n R}
    (gu : UnitUpper G) (dy : IsUnit Y.det)
    {M N T : Sq n S} (m : e.mapMatrix M = Y) (l : e.mapMatrix N = Y) (t : e.mapMatrix T = G * Y)
    (sw : Schubert w M) (ou : OppSchubert u N) (ov : OppSchubert v T) :
    ∃ H Z : Sq n S, incidencePoint u v w H Z ∧ e.mapMatrix H = G ∧ e.mapMatrix Z = Y := by
  have dm : IsUnit M.det := (isUnit_map_iff e _).mp (by rw [RingHom.map_det,m]; exact dy)
  have first : e.mapMatrix (N * M⁻¹) = 1 := by
    rw [map_mul,map_inverse e M dm,l,m,Y.mul_nonsing_inv dy]
  have uu : UnitUpper (1 : Sq n R) := ⟨by simp,fun _ _ lt => Matrix.one_apply_ne' lt.ne⟩
  obtain ⟨U,L,uh,lh,dl,f,eu⟩ := lift_upper e _ (first ▸ uu)
  let Z := U * M
  have ez : e.mapMatrix Z = Y := by simp only [Z,map_mul,eu,first,m,one_mul]
  have dz : IsUnit Z.det := (isUnit_map_iff e _).mp (by rw [RingHom.map_det,ez]; exact dy)
  have nZ : L * Z = N := by
    dsimp only [Z]
    rw [← Matrix.mul_assoc,← f,M.nonsing_inv_mul_cancel_right _ dm]
  let := Matrix.invertibleOfIsUnitDet L dl
  have rs : Richardson u w Z := ⟨schubert_mul_upper (upper_tri uh) sw,by
    have h := oppSchubert_mul_lower (blockTriangular_inv_of_blockTriangular lh) ou
    rwa [← nZ,L.nonsing_inv_mul_cancel_left _ dl] at h⟩
  have second : e.mapMatrix (T * Z⁻¹) = G := by
    rw [map_mul,map_inverse e Z dz,t,ez,Y.mul_nonsing_inv_cancel_right _ dy]
  obtain ⟨H,B,hh,lb,db,f',eh⟩ := lift_upper e _ (second ▸ gu)
  let := Matrix.invertibleOfIsUnitDet B db
  have tZ : B * (H * Z) = T := by rw [← Matrix.mul_assoc,← f',Z.nonsing_inv_mul_cancel_right _ dz]
  refine ⟨H,Z,⟨hh,dz,rs,schubert_mul_upper (upper_tri hh) rs.1,?_⟩,eh.trans second,ez⟩
  have h := oppSchubert_mul_lower (blockTriangular_inv_of_blockTriangular lb) ov
  rwa [← tZ,B.nonsing_inv_mul_cancel_left _ db] at h

private theorem opp_orbit {R : Type} [CommRing R] (p : Perm n) {H V : Sq n R}
    (l : H.IsLowerTriangular) (r : V.IsUpperTriangular) : OppSchubert p (orbitMatrix p H V) := by
  have hh := oppSchubert_of_column_support p (H.submatrix id p) fun i j ne =>
    le_of_not_gt (fun h => ne (l h))
  intro k q nz
  apply hh k q
  exact fun z => nz (by rw [orbitMatrix,plucker_mul_upper _ _ r,z,zero_mul])

private theorem map_orbit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Perm n) (H V : Sq n R) : f.mapMatrix (orbitMatrix p H V) =
      orbitMatrix p (f.mapMatrix H) (f.mapMatrix V) := by
  rw [orbitMatrix,map_mul]
  rfl

private theorem local_lift {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R) :
    let q := (IsLocalRing.maximalIdeal R).comap φ
    ∃ e : Localization.AtPrime q →+* R, IsLocalHom e ∧ ∀ x, e (algebraMap A _ x) = φ x := by
  let q := (IsLocalRing.maximalIdeal R).comap φ
  have h (s : q.primeCompl) : IsUnit (φ s) := not_not.mp s.2
  let e : Localization.AtPrime q →+* R := IsLocalization.lift h
  refine ⟨e,⟨fun x hx => ?_⟩,IsLocalization.lift_eq h⟩
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
  apply (IsLocalization.AtPrime.isUnit_mk'_iff _ q _ _).mpr
  change ¬ ¬ IsUnit (φ a)
  apply not_not.mpr
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime q) h a,
    ← IsLocalization.mk'_spec _ a b,map_mul]
  exact hx.mul ((IsLocalization.map_units _ b).map e)

private theorem map_rich {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    {i j : Perm n} {M : Sq n R} (h : Richardson i j M) : Richardson i j (e.mapMatrix M) :=
  ⟨fun k p hn => h.1 k p (fun z => hn (by rw [map_plucker,z,map_zero])),
    fun k p hn => h.2 k p (fun z => hn (by rw [map_plucker,z,map_zero]))⟩

private theorem map_flagEval {R F : Type} [CommRing R] [CommRing F] [Algebra ℚ R] [Algebra ℚ F]
    (e : R →+* F) (G Y : Sq n R) (s : R) (f : IncidenceAmbient n) :
    e (flagEval G Y s f) = flagEval (e.mapMatrix G) (e.mapMatrix Y) (e s) f := by
  change e.toRatAlgHom _ = _
  rw [flagEval,comp_aeval_apply]
  apply congrArg (fun h : Entry n ⊕ FlagMinorIndex n → F => aeval h f)
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact (map_mul e _ _).trans (congrArg ((e s) * ·) (mapProduct e Y j))

private theorem vanish_lift {S R : Type} [CommRing S] [CommRing R] [Algebra ℚ S] [Algebra ℚ R]
    [Nontrivial R] {d : ℕ} (e : S →+* R) (ι : S →+* ChartField d) (inj : Function.Injective ι)
    {u v w : Perm n} {H Z : Sq n S} (inc : incidencePoint u v w H Z)
    (piv : ∀ k, IsUnit (plucker (e.mapMatrix Z) k w)) (s : S)
    {f : IncidenceAmbient n} (hf : f ∈ incidenceCone u v w) :
    flagEval (e.mapMatrix H) (e.mapMatrix (H * Z)) (e s) f = 0 := by
  have pt : incidencePoint u v w (ι.mapMatrix H) (ι.mapMatrix Z) :=
    ⟨upper_map ι inc.1,(ι.map_det Z) ▸ inc.2.1.map ι,map_rich ι inc.2.2.1,map_mul ι.mapMatrix H Z ▸ map_rich ι inc.2.2.2⟩
  have pv (k) : plucker (ι.mapMatrix Z) k w ≠ 0 := by
    rw [map_plucker]
    apply (map_ne_zero_iff ι inj).mpr
    intro hz
    exact (piv k).ne_zero (by rw [map_plucker,hz,map_zero])
  have out := vanishes_on_rational_frame pt pv hf (ι s)
  rw [← map_mul,← map_flagEval] at out
  rw [← map_flagEval,(map_eq_zero_iff ι inj).mp out,map_zero]

/-- Orbit factorizations at a point let us lift each of the three flags
independently to polynomial matrices. Simultaneous straightening then gives
an incidence point over a rational function field specializing to the original
ring, even when that ring has nilpotent elements. -/
theorem vanishes_on_local_orbits {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
    {u v w : Perm n} {G Y : Sq n R} (gu : UnitUpper G) (dy : IsUnit Y.det)
    (piv : ∀ k, IsUnit (plucker Y k w))
    (ordinary : ∃ H V : Sq n R, H.IsUpperTriangular ∧ V.IsUpperTriangular ∧ orbitMatrix w H V = Y)
    (source : ∃ H V : Sq n R, H.IsLowerTriangular ∧ V.IsUpperTriangular ∧ orbitMatrix u H V = Y)
    (target : ∃ H V : Sq n R, H.IsLowerTriangular ∧ V.IsUpperTriangular ∧ orbitMatrix v H V = G * Y)
    {f : IncidenceAmbient n} (hf : f ∈ incidenceCone u v w) (s : R) :
    flagEval G (G * Y) s f = 0 := by
  classical
  obtain ⟨H₀,V₀,h₀,v₀,e₀⟩ := ordinary
  obtain ⟨H₁,V₁,h₁,v₁,e₁⟩ := source
  obtain ⟨H₂,V₂,h₂,v₂,e₂⟩ := target
  let I := Option (Fin 6 × Fin n × Fin n)
  let d := Fintype.card I
  let A := MvPolynomial (Fin d) ℚ
  let ix := Fintype.equivFin I
  let mat : Fin 6 → Sq n R := ![H₀,V₀,H₁,V₁,H₂,V₂]
  let c : I → R := fun x => x.elim s (fun j => mat j.1 j.2.1 j.2.2)
  let φ := (aeval (R := ℚ) (c ∘ ix.symm)).toRingHom
  let q := (IsLocalRing.maximalIdeal R).comap φ
  let S := Localization.AtPrime q
  obtain ⟨e,hl,ev⟩ := local_lift φ
  let h := q.primeCompl_le_nonZeroDivisors
  have units (s : q.primeCompl) : IsUnit (algebraMap A (ChartField d) s) :=
    IsLocalization.map_units (ChartField d) (⟨s.1,h s.2⟩ : nonZeroDivisors A)
  let j : S →+* ChartField d := IsLocalization.lift units
  have inj : Function.Injective j := (IsLocalization.lift_injective_iff units).mpr fun a b =>
    (IsLocalization.injective S h).eq_iff.trans (IsFractionRing.injective A (ChartField d)).eq_iff.symm
  let F (i : I) := algebraMap A S (X (ix i))
  have sp (i : I) : e (F i) = c i := by
    exact (ev (X (ix i))).trans (by simp [φ])
  let W (b : Fin 6) : Sq n S := fun i l => if mat b i l = 0 then 0 else F (some (b,i,l))
  have Wmap (b) : e.mapMatrix (W b) = mat b := by
    ext i l
    change e (if mat b i l = 0 then 0 else F _) = _
    split
    · rename_i h; rw [map_zero,h]
    · exact sp _
  have wu (b) (h : (mat b).IsUpperTriangular) : (W b).IsUpperTriangular := fun _ _ ht => if_pos (h ht)
  have wl (b) (h : (mat b).IsLowerTriangular) : (W b).IsLowerTriangular := fun _ _ ht => if_pos (h ht)
  let M := orbitMatrix w (W 0) (W 1)
  let N := orbitMatrix u (W 2) (W 3)
  let T := orbitMatrix v (W 4) (W 5)
  have m : e.mapMatrix M = Y := by dsimp only [M]; rw [map_orbit,Wmap,Wmap]; exact e₀
  have l : e.mapMatrix N = Y := by dsimp only [N]; rw [map_orbit,Wmap,Wmap]; exact e₁
  have t : e.mapMatrix T = G * Y := by dsimp only [T]; rw [map_orbit,Wmap,Wmap]; exact e₂
  obtain ⟨H,Z,pt,hg,hz⟩ := lift_incidence e gu dy m l t
    (orbit_schubert _ _ _ (wu 0 h₀) (wu 1 v₀)) (opp_orbit _ (wl 2 h₁) (wu 3 v₁))
    (opp_orbit _ (wl 4 h₂) (wu 5 v₂))
  let _ : Algebra ℚ S := inferInstanceAs (Algebra ℚ (Localization.AtPrime q))
  have out := vanish_lift e j inj pt (hz ▸ piv) (F none) hf
  rwa [map_mul,hg,hz,sp] at out
private theorem mixed_one_det {R : Type} [CommRing R] (M : Sq n R) (p : Perm n) (k : ℕ) :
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

private theorem orbit_factors {R : Type} [CommRing R] (p : Perm n) (M : Sq n R)
    (det : IsUnit M.det) (piv : ∀ k, IsUnit (plucker M k p)) :
    ∃ H V : Sq n R, orbitMatrix p H V = M ∧ V.IsUpperTriangular ∧
      (Schubert p M → H.IsUpperTriangular) ∧ (OppSchubert p M → H.IsLowerTriangular) := by
  let N := M.submatrix p id
  have hn : IsUnit N.det := by
    rw [show N = _ from rfl,det_permute]
    exact ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom R)).mul det
  have op : IsUnit (oppositeDelta N 1) := (oppositeDelta_unit _ _).mpr
    ⟨hn,fun j => (mixed_one_det M p j.val) ▸ piv j.val⟩
  let U := upperChange N 1
  let L := lowerChange N 1
  have eq : N * U = L := by simpa [adaptedFrame,L,U] using adaptedFrame_eq_lower N 1 op
  have lu : L.IsLowerTriangular := lowerChange_shape _ _
  have du : IsUnit L.det := (opposite_straightening N 1 op).2.2.2.1
  have di : ∀ i, IsUnit (L i i) := by simpa [det_of_isLowerTriangular L lu] using du
  let D : Sq n R := Matrix.diagonal fun i => ↑(di i).unit⁻¹
  have dD : IsUnit D.det := by simp [D,Matrix.det_diagonal]
  let B := U * D
  have tb : B.IsUpperTriangular := (upper_tri (upperChange_shape N 1)).mul (blockTriangular_diagonal _)
  have db : IsUnit B.det := by rw [show B = U * D from rfl,det_mul]; exact (upper_det (upperChange_shape N 1)).mul dD
  let := invertibleOfIsUnitDet B db
  let x (e : Entry n) := (L * D) e.val.2 e.val.1
  have normalized : M * B = flagChart p x := by
    have mat : N * B = L * D := by rw [show B = U * D from rfl,← mul_assoc,eq]
    ext i j
    have e : (M * B) i j = (L * D) (p.symm i) j := by
      simpa [mul_apply,N] using congrFun (congrFun mat (p.symm i)) j
    rw [e]
    rcases lt_trichotomy j (p.symm i) with h|h|h
    · simp [flagChart,h,x]
    · subst j
      simp [flagChart,D]
    · simp [flagChart,h.asymm,h.ne,D]
      exact lu h
  let H := (flagChart p x).submatrix id p.symm
  have std : H.submatrix id p = flagChart p x := by ext; simp [H]
  have support (k : ℕ) (q : Perm n) (z : plucker (flagChart p x) k q ≠ 0) : plucker M k q ≠ 0 :=
    fun h => z (by rw [← normalized,plucker_mul_upper _ _ tb,h,zero_mul])
  refine ⟨H,B⁻¹,?_,blockTriangular_inv_of_blockTriangular tb,?_,?_⟩
  · rw [orbitMatrix,std,← normalized,mul_nonsing_inv_cancel_right _ _ db]
  · intro sch i j hij
    have van := (schubert_pivot_iff p x).mp (fun k q z => sch k q (support k q z))
    by_cases h : p.symm j < p.symm i
    · have h0 := van ⟨(_, _),h⟩ (by simpa using hij)
      simp [H,flagChart,h,h0]
    · simp [H,flagChart,h,show i ≠ j from hij.ne']
  · intro opp i j hij
    have van := (oppSchubert_pivot_iff p x).mp (fun k q z => opp k q (support k q z))
    by_cases h : p.symm j < p.symm i
    · have h0 := van ⟨(_, _),h⟩ (by simpa using hij)
      simp [H,flagChart,h,h0]
    · simp [H,flagChart,h,show i ≠ j from (show i < j from hij).ne]

private theorem vanish_local {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
    {u v w : Perm n} {G Y : Sq n R} (inc : incidencePoint u v w G Y)
    (ow : ∀ k, IsUnit (plucker Y k w)) (ou : ∀ k, IsUnit (plucker Y k u))
    (ov : ∀ k, IsUnit (plucker (G * Y) k v)) {f : IncidenceAmbient n} (hf : f ∈ incidenceCone u v w) (s : R) :
    flagEval G (G * Y) s f = 0 := by
  obtain ⟨H,V,eq,t,h,_⟩ := orbit_factors w Y inc.2.1 ow
  obtain ⟨L,B,e,b,_,l⟩ := orbit_factors u Y inc.2.1 ou
  obtain ⟨N,C,nc,c,_,o⟩ := orbit_factors v (G*Y) ((det_mul G Y) ▸ (upper_det inc.1).mul inc.2.1) ov
  exact vanishes_on_local_orbits inc.1 inc.2.1 ow ⟨H,V,h inc.2.2.1.1,t,eq⟩
    ⟨L,B,l inc.2.2.1.2,b,e⟩ ⟨N,C,o inc.2.2.2.2,c,nc⟩ hf s

private abbrev fieldOf (u v w : Perm n) := ConeField (ChartField (chartDim u v w))

private def coneHom (u v w : Perm n) : IncidenceAmbient n →+* fieldOf u v w :=
  let _ : Algebra ℚ (fieldOf u v w) := coneAlgebra ℚ (ChartField (chartDim u v w))
  (coneMap (chartMap u v w) (incidenceSegre u v w)).toRingHom

private theorem piv_iff {K : Type} [Field K] (M : Sq n K) (hm : IsUnit M.det) (p : Perm n) :
    flagProduct M (segrePivot p) ≠ 0 ↔ ∀ k, plucker M k p ≠ 0 := by
  refine ⟨fun h k => ?_,fun h => Finset.prod_ne_zero_iff.mpr (fun j _ => segreMinor M p j ▸ h _)⟩
  by_cases hk : k ≤ n
  · cases k with
    | zero => rw [← minor_eq hk]; simp [pluckerMinor]
    | succ k => exact segreMinor M p ⟨k,hk⟩ ▸ Finset.prod_ne_zero_iff.mp h ⟨k,hk⟩ (Finset.mem_univ _)
  · exact plucker_large (by omega) _ hm

private theorem upper_pivot {K : Type} [Field K] {B : Sq n K} (tri : B.IsUpperTriangular)
    (det : IsUnit B.det) (M : Sq n K) (k : ℕ) (p : Perm n) :
    plucker (M * B) k p ≠ 0 ↔ plucker M k p ≠ 0 := by
  have d : ∀ i, IsUnit (B i i) := by simpa [det_of_isUpperTriangular tri,Finset.prod_ne_zero_iff] using det
  rw [plucker_mul_upper _ _ tri]
  exact mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.mpr fun i _ => (d i.val).ne_zero)

set_option maxHeartbeats 1500000 in
private theorem field_patch {u v w z : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (openZ : pivotForm z ∉ incidenceCone u v w) :
    let K := ChartField (chartDim u v w)
    let ι := algebraMap K (fieldOf u v w)
    let φ := coneHom u v w
    let G := transporter u v w
    ∃ x : Entry n → K, let M := flagChart z x
      let Y := G⁻¹ * M
      incidencePoint u v w G Y ∧ (∀ k, plucker Y k w ≠ 0 ∧ plucker Y k u ≠ 0 ∧ plucker M k v ≠ 0) ∧
      (∀ j : Entry n, φ (patchVariable z (z j.val.2) j.val.1) = φ (pivotForm z) * ι (x j)) ∧
      ∀ I, φ (X (Sum.inr I)) = φ (pivotForm z) * ι (flagProduct M I) := by
  dsimp only
  let K := ChartField (chartDim u v w)
  let A := (targetSection u v w).submatrix id w
  let G := transporter u v w
  obtain ⟨b,inc,op,y,D,can,td,dd,frame⟩ := genericData hu hv
  change A = flagChart w y at can
  have da : IsUnit A.det := can ▸ flagChart_det w y
  obtain ⟨x,B,tb,db,eq⟩ := (flagChart_open_iff A da z).mp
    ((piv_iff A da z).mp ((pivotForm_notMem_iff ..).mp openZ))
  let M := flagChart z x
  let Y := G⁻¹ * M
  let := invertibleOfIsUnitDet D dd
  let C := D⁻¹ * B
  have tc : C.IsUpperTriangular := (blockTriangular_inv_of_blockTriangular td).mul tb
  have dc : IsUnit C.det := by rw [show C = D⁻¹ * B from rfl,det_mul]; exact (D.isUnit_nonsing_inv_det dd).mul db
  change A * B = M at eq
  change G * flagChart w b = _ at frame
  have gy : G * Y = M := G.mul_nonsing_inv_cancel_left _ (upper_det inc.1)
  have ys : Y = flagChart w b * C := by
    have back : G * (flagChart w b * C) = M := by
      change G * (flagChart w b * (D⁻¹ * B)) = _
      rw [← mul_assoc,frame,Matrix.mul_assoc,D.mul_nonsing_inv_cancel_left _ dd,← can,eq]
    exact (congrArg (G⁻¹ * ·) back.symm).trans (G.nonsing_inv_mul_cancel_left _ (upper_det inc.1))
  have target : Richardson v w M := eq ▸ (richardson_mul_upper_iff _ _ tb db _ _).mpr ((richardson_mul_upper_iff A D td dd v w).mp (by rw [can,← frame]; exact inc.2.2.2))
  have pt : incidencePoint u v w G Y := by
    refine ⟨inc.1,?_,?_,gy ▸ target⟩
    · rw [ys,det_mul]; exact inc.2.1.mul dc
    · rw [ys,richardson_mul_upper_iff _ _ tc dc]; exact inc.2.2.1
  refine ⟨x,pt,?_,?_⟩
  · intro k
    change plucker Y k w ≠ 0 ∧ plucker Y k u ≠ 0 ∧ plucker M k v ≠ 0
    rw [ys,upper_pivot tc dc,upper_pivot tc dc,← eq,upper_pivot tb db]
    exact ⟨(flagChart_pivot ..).trans_ne one_ne_zero,op k,
      (piv_iff A da v).mp ((pivotForm_notMem_iff ..).mp (incidenceCone_input_nonzero (u := u) hv)) k⟩
  · obtain ⟨r,nr,scale⟩ := product_upper tb db
    have pivot (j : Fin n) : pluckerMinor M j.isLt (segrePivot z j) = 1 :=
      (segreMinor M z j).trans (flagChart_pivot ..)
    have h1 : flagProduct M (segrePivot z) = 1 := Finset.prod_eq_one fun j _ => pivot j
    have same (I) : flagProduct A I = flagProduct A (segrePivot z) * flagProduct M I := by
      have h := scale A (segrePivot z)
      have h' := scale A I
      rw [eq] at h h'
      change flagProduct M _ = _ at h h'
      rw [h1] at h
      rw [h',← mul_assoc,mul_comm _ r,← h,one_mul]
    have evalI (I) : coneHom u v w (X (.inr I)) = coneHom u v w (pivotForm z) *
        algebraMap K (fieldOf u v w) (flagProduct M I) := by
      simp only [coneHom,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,coneMap,pivotForm,aeval_X,Sum.elim_inr]
      change coneX K * algebraMap K _ (flagProduct A I) =
        (coneX K * algebraMap K _ (flagProduct A (segrePivot z))) * _
      rw [same I,map_mul,mul_assoc]
    refine ⟨fun j => ?_,evalI⟩
    let I := Function.update (segrePivot z) j.val.1 (pivotEntryRows z j.val.1 (z j.val.2))
    have hj : flagProduct M I = x j := by
      unfold flagProduct
      rw [Finset.prod_eq_single_of_mem j.val.1 (Finset.mem_univ _)]
      · simp only [I,Function.update_self,patch_rows z j.property,segreMinor]
        exact one_swap_plucker z x j.property
      · intro l _ hl
        simpa only [I,Function.update_of_ne hl] using pivot l
    exact hj ▸ evalI I

private def baseMatrix {S : Type} [CommRing S] (ρ : IncidenceAmbient n →+* S) :=
  upperMatrix fun j : Entry n => ρ (X (.inl j))

private def normalCoords {S : Type} [CommRing S] (ρ : IncidenceAmbient n →+* S) (z : Perm n) (c : Sˣ)
    (j : Entry n) := ↑c⁻¹ * ρ (patchVariable z (z j.val.2) j.val.1)

private theorem checked_chart {S : Type} [CommRing S] {u v w z : Perm n}
    (hu : Bruhat u w) (hv : Bruhat v w) (hz : pivotForm z ∉ incidenceCone u v w)
    (ρ : IncidenceAmbient n →+* S) (e : S →+* fieldOf u v w)
    (comm : ∀ a, e (ρ a) = coneHom u v w a) (c : Sˣ) (hc : ↑c = ρ (pivotForm z)) :
    let G := baseMatrix ρ
    let M := flagChart z (normalCoords ρ z c)
    let Y := G⁻¹ * M
    incidencePoint u v w (e.mapMatrix G) (e.mapMatrix Y) ∧
    (∀ k, e (plucker Y k w) ≠ 0 ∧ e (plucker Y k u) ≠ 0 ∧ e (plucker M k v) ≠ 0) ∧
    ∀ I, e (ρ (X (Sum.inr I))) = e (↑c * flagProduct M I) := by
  dsimp only
  let K := ChartField (chartDim u v w)
  let ι := algebraMap K (fieldOf u v w)
  let G := baseMatrix ρ
  let M := flagChart z (normalCoords ρ z c)
  let Y := G⁻¹ * M
  obtain ⟨x,pt,piv,coord,allI⟩ := field_patch hu hv hz
  let T := transporter u v w
  let B := flagChart z x
  have eg : e.mapMatrix G = ι.mapMatrix T := by
    rw [show G = upperMatrix _ from rfl,mapUpper,← upperMatrix_entries T pt.1,mapUpper]
    apply congrArg upperMatrix
    funext l
    exact (comm _).trans (by simp [coneHom,coneMap,chartMap,T,entries,ι]; rfl)
  have em : e.mapMatrix M = ι.mapMatrix B := by
    rw [show M = flagChart z _ from rfl,show B = flagChart z x from rfl,mapChart,mapChart]
    congr 1
    funext l
    change e (↑c⁻¹ * ρ _) = _
    rw [map_mul,comm,coord,← comm,← hc,← mul_assoc,← map_mul,c.inv_mul,map_one,one_mul]
    rfl
  have ey : e.mapMatrix Y = ι.mapMatrix (T⁻¹ * B) := by
    change e.mapMatrix (G⁻¹ * M) = _
    rw [map_mul,map_inverse e G (upper_det (TorusSwap.upperMatrix_unit _)),eg,em,map_mul,map_inverse ι _ (upper_det pt.1)]
  have ep : incidencePoint u v w (e.mapMatrix G) (e.mapMatrix Y) := by
    rw [eg,ey]
    exact ⟨upper_map ι pt.1,(ι.map_det (T⁻¹ * B)) ▸ pt.2.1.map ι,map_rich ι pt.2.2.1,
      (map_mul ι.mapMatrix T (T⁻¹ * B)) ▸ map_rich ι pt.2.2.2⟩
  refine ⟨ep,fun k => ?_,fun I => ?_⟩
  · change e (plucker Y k w) ≠ 0 ∧ e (plucker Y k u) ≠ 0 ∧ e (plucker M k v) ≠ 0
    simp only [← map_plucker e,ey,em,map_plucker ι,map_ne_zero_iff ι ι.injective]
    exact piv k
  · change e (ρ (X (.inr I))) = e (↑c * flagProduct M I)
    rw [comm,allI,map_mul,hc,comm,mapProduct e M,em,← mapProduct ι B]

private theorem at_cone {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime] (le : incidenceCone u v w ≤ Q) :
    let S := Localization.AtPrime Q
    ∃ e : S →+* fieldOf u v w, (∀ a, e (algebraMap _ S a) = coneHom u v w a) ∧
      RingHom.ker e = (incidenceCone u v w).map (algebraMap _ S) := by
  let φ := coneHom u v w
  have units (s : Q.primeCompl) : IsUnit (φ s) := isUnit_iff_ne_zero.mpr (fun z => s.2 (le z))
  let S := Localization.AtPrime Q
  let e : S →+* _ := IsLocalization.lift units
  have h : (RingHom.ker e).under (IncidenceAmbient n) = incidenceCone u v w := by
    ext x
    change e (algebraMap _ S x) = 0 ↔ φ x = 0
    rw [IsLocalization.lift_eq]
  exact ⟨e,IsLocalization.lift_eq units,h ▸ (IsLocalization.map_under Q.primeCompl S _).symm⟩

private theorem descend_rich {R S F : Type} [CommRing R] [CommRing S] [CommRing F]
    (e : S →+* F) (f : S →+* R) (sub : RingHom.ker e ≤ RingHom.ker f)
    {u w : Perm n} {M : Sq n S} (p : Richardson u w (e.mapMatrix M)) : Richardson u w (f.mapMatrix M) := by
  have test (k q) (ne : plucker (f.mapMatrix M) k q ≠ 0) : plucker (e.mapMatrix M) k q ≠ 0 := by
    rw [map_plucker] at ne ⊢
    exact fun h => ne (sub h)
  exact ⟨fun k q ne => p.1 k q (test k q ne),fun k q ne => p.2 k q (test k q ne)⟩

private theorem apply_slice {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [IsLocalRing R]
    {u v w v' w' z : Perm n} {a b : Fin n} (ab : a < b)
    (hu : Bruhat u w) (hv : Bruhat v w) (hu' : Bruhat u w') (hv' : Bruhat v' w')
    (openP : pivotForm z ∉ incidenceCone u v w) (openZ : pivotForm z ∉ incidenceCone u v' w')
    (ρ : IncidenceAmbient n →+* S) (π : S →+* R)
    (ep : S →+* fieldOf u v w) (eq : S →+* fieldOf u v' w')
    (cp : ∀ a, ep (ρ a) = coneHom u v w a) (cq : ∀ a, eq (ρ a) = coneHom u v' w' a)
    (sub : RingHom.ker ep ≤ RingHom.ker π) (unit : ∀ {y : S}, eq y ≠ 0 → IsUnit (π y))
    (c : Sˣ) (hc : ↑c = ρ (pivotForm z)) (zero : π (ρ (patchVariable z (z b) a)) = 0)
    {f : IncidenceAmbient n} (hf : f ∈ incidenceCone u v' w')
    (cut : ∀ {R : Type} [CommRing R] (x : Entry n → R), Richardson v w (flagChart z x) →
      x ⟨(a,b),ab⟩ = 0 → Richardson v' w' (flagChart z x)) : π (ρ f) = 0 := by
  let t := patchVariable z (z b) a
  let x := normalCoords ρ z c
  let G := baseMatrix ρ
  let M := flagChart z x
  let Y := G⁻¹ * M
  have gu : UnitUpper G := TorusSwap.upperMatrix_unit _
  have gy : G * Y = M := G.mul_nonsing_inv_cancel_left _ (upper_det gu)
  obtain ⟨pp,_,vals⟩ := checked_chart hu hv (openP) ρ ep cp c hc
  obtain ⟨_,pv,_⟩ := checked_chart hu' hv' openZ ρ eq cq c hc
  have r1 : Richardson u w (π.mapMatrix Y) := descend_rich ep π sub pp.2.2.1
  have r2 : Richardson v w (π.mapMatrix M) := by
    apply descend_rich ep π sub
    rw [← gy,map_mul]; exact pp.2.2.2
  have coord : π.mapMatrix M = flagChart z (π ∘ x) := mapChart π z x
  have xt : (π ∘ x) ⟨(a,b),ab⟩ = 0 := by
    change π (↑c⁻¹ * ρ t) = 0
    rw [map_mul,zero,mul_zero]
  have rich : Richardson v' w' (π.mapMatrix M) := coord ▸ cut _ (coord ▸ r2) xt
  have gm : π.mapMatrix G * π.mapMatrix Y = π.mapMatrix M := (map_mul π.mapMatrix G Y).symm.trans (congrArg π.mapMatrix gy)
  have unitG := upper_map π gu
  have pt : incidencePoint u v' w' (π.mapMatrix G) (π.mapMatrix Y) := by
    have dM : IsUnit M.det := flagChart_det _ _
    have dY : IsUnit Y.det := (det_mul G⁻¹ M) ▸ (upper_det (TorusSwap.upper_inverse gu).1).mul dM
    refine ⟨unitG,(π.map_det Y) ▸ dY.map π,⟨?_,r1.2⟩,gm ▸ rich⟩
    have h := schubert_mul_upper (upper_tri (TorusSwap.upper_inverse unitG).1) rich.1
    rwa [← gm,nonsing_inv_mul_cancel_left _ _ (upper_det unitG)] at h
  have pw (k) : IsUnit (plucker (π.mapMatrix Y) k w') := (map_plucker π Y k w') ▸ unit (pv k).1
  have pu (k) : IsUnit (plucker (π.mapMatrix Y) k u) := (map_plucker π Y k u) ▸ unit (pv k).2.1
  have pv' (k) : IsUnit (plucker (π.mapMatrix G * π.mapMatrix Y) k v') := by
    rw [gm,map_plucker]; exact unit (pv k).2.2
  have van := vanish_local pt pw pu pv' hf (π c)
  rw [gm] at van
  have same : flagEval (π.mapMatrix G) (π.mapMatrix M) (π c) = (π.comp ρ).toRatAlgHom := by
    apply algHom_ext
    rintro (j|I)
    · simp only [flagEval,aeval_X,Sum.elim_inl]
      change π (upperMatrix (fun j => ρ (X (.inl j))) j.val.1 j.val.2) = π (ρ _)
      simp [upperMatrix,j.property]
    · simp only [flagEval,aeval_X,Sum.elim_inr,← mapProduct,← map_mul]
      apply eq_of_sub_eq_zero
      change π _ - π _ = 0
      rw [← map_sub]
      exact sub (show ep _ = 0 from (map_sub ..).trans (sub_eq_zero.mpr (vals I).symm))
  exact DFunLike.congr_fun same f ▸ van

set_option maxHeartbeats 2500000 in
private theorem generate_on_slice {u v w v' w' z : Perm n} {a b : Fin n} (ab : a < b)
    (hu : Bruhat u w) (hv : Bruhat v w) (hu' : Bruhat u w') (hv' : Bruhat v' w')
    (le : incidenceCone u v w ≤ incidenceCone u v' w')
    (openZ : pivotForm z ∉ incidenceCone u v' w')
    (cut : ∀ {R : Type} [CommRing R] (x : Entry n → R), Richardson v w (flagChart z x) →
      x ⟨(a,b),ab⟩ = 0 → Richardson v' w' (flagChart z x)) :
    coverKernelContains (incidenceCone u v w) (incidenceCone u v' w') z a b := by
  let P := incidenceCone u v w
  let Q := incidenceCone u v' w'
  let t := patchVariable z (z b) a
  let S := Localization.AtPrime Q
  let ρ := algebraMap (IncidenceAmbient n) S
  let J := (P ⊔ Ideal.span {t}).map ρ
  let R := S ⧸ J
  let π : S →+* R := Ideal.Quotient.mk J
  refine ⟨le,fun f hf => (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl S _ f).mp ?_⟩
  change ρ f ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (ρ f) = 0
  rcases subsingleton_or_nontrivial R with zero|nt
  · exact Subsingleton.elim _ _
  let localR : IsLocalRing R := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let _ : Algebra ℚ R := inferInstanceAs (Algebra ℚ (S ⧸ J))
  obtain ⟨ep,cp,kp⟩ := at_cone (Q := Q) le
  obtain ⟨eq,cq,kq⟩ := at_cone (u := u) (v := v') (w := w') (Q := Q) (le_refl Q)
  have sub : RingHom.ker ep ≤ RingHom.ker π := by
    rw [kp,Ideal.mk_ker]
    exact Ideal.map_mono le_sup_left
  have ez := (IsLocalization.AtPrime.isUnit_to_map_iff S Q (pivotForm z)).2 openZ
  let c := ez.unit
  have unit {y : S} (nonzero : eq y ≠ 0) : IsUnit (π y) := by
    apply IsUnit.map π
    by_contra hn
    have mem : y ∈ IsLocalRing.maximalIdeal S := hn
    rw [← Localization.AtPrime.map_eq_maximalIdeal,← kq] at mem
    exact nonzero mem
  refine apply_slice (R := R) (S := S) ab hu hv hu' hv' (fun h => openZ (le h)) openZ ρ π ep eq cp cq sub (fun h => unit h) c ez.unit_spec ?_ hf cut
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ρ
    ((le_sup_right : Ideal.span {t} ≤ P ⊔ _) (Ideal.subset_span (Set.mem_singleton t))))

private theorem sweep_of_rich {R : Type} [CommRing R] {u w : Perm n} {M : Sq n R}
    (hm : Richardson u w M) : M ∈ richardsonLocus u w := by
  have both (k : ℕ) (h : k ≤ n) (I : Fin k → Fin n) (nz : pluckerMinor M h I ≠ 0) (r : ℕ) :
      prefixRank w k r ≤ rowCount I r ∧ rowCount I r ≤ prefixRank u k r := by
    have inj : Function.Injective I := by
      intro i j eq
      by_contra ne
      exact nz (det_zero_of_row_eq ne (funext fun _ => by simp [eq]))
    obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) I (Fin.castLE_injective _) inj
    have e : (fun i => q (Fin.castLE h i)) = I := funext hq
    rw [← e,minor_eq] at nz
    rw [← e,rowCount_pivot]
    exact ⟨hm.1 k q nz r,hm.2 k q nz r⟩
  exact ⟨fun k h I z r => (both k h I z r).1,fun k h I z r => (both k h I z r).2⟩

private theorem cut_shape {R : Type} [CommRing R] (z : Perm n) {a b : Fin n} (ab : a < b)
    (x : Entry n → R) (zero : x ⟨(a,b),ab⟩ = 0) :
    let M := flagChart z x
    let L := M.submatrix z id
    (∀ i, L i i = 1) ∧ L.IsLowerTriangular ∧ L.submatrix z.symm id = M ∧
      (removeCoverEntry L a b).submatrix z.symm z.symm = M.submatrix id z.symm := by
  let M := flagChart z x
  let L := M.submatrix z id
  have t : L b a = 0 := by simp [L,M,flagChart,ab,zero]
  refine ⟨fun i => by simp [flagChart],fun i j h => ?_,by ext; simp,?_⟩
  · have l : i < j := h
    simp [flagChart,l.ne,l.asymm]
  · change (removeCoverEntry L a b).submatrix z.symm z.symm = _
    rw [removeCoverEntry,t,neg_zero,Matrix.transvection_zero,mul_one]
    ext; simp [L,M]

theorem incidencePatchContains_proved (n : ℕ) : Sweep.incidencePatchContains n := by
  intro u v w z a b ab
  constructor
  · intro eq len uz vz
    have zw : Bruhat z w := .single ⟨a,b,ab,eq,len⟩
    apply generate_on_slice ab (uz.trans zw) (vz.trans zw) uz vz (incidenceCone_output_le ab eq len uz vz)
      (incidenceCone_output_nonzero uz vz)
    intro R _ x rich zero
    obtain ⟨diag,low,raw,rm⟩ := cut_shape z ab x zero
    have s := (schubert_cover_patch ab eq len _ diag low).mp (by rw [raw]; exact (sweep_of_rich rich).1)
    rw [rm] at s
    exact ⟨schubert_of_column_support z _ fun i j ne => le_of_not_gt
      (fun lt => ne (by simpa using s.2 i (z j) lt)),rich.2⟩
  · intro eq len uw zw
    have vz : Bruhat v z := .single ⟨a,b,ab,eq,len⟩
    apply generate_on_slice ab uw (vz.trans zw) uw zw (incidenceCone_input_le vz uw zw)
      (incidenceCone_input_nonzero (u := u) zw)
    intro R _ x rich zero
    obtain ⟨diag,low,raw,rm⟩ := cut_shape z ab x zero
    have s := (opposite_cover_patch ab eq len _ diag low).mp (by rw [raw]; exact (sweep_of_rich rich).2)
    rw [rm] at s
    exact ⟨rich.1,oppSchubert_of_column_support z _ fun i j ne => le_of_not_gt
      (fun lt => ne (by simpa using s.2 (z j) i lt))⟩

end

end OMA.S_arxiv_2608_17378.CoverPatch
