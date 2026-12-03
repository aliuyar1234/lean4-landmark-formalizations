import SchubertGeom.RichardsonComplete
import SchubertGeom.IncidenceCore

namespace OMA.S_arxiv_2608_17378.Sweep

open MvPolynomial SegreSlice GradedDegree RichardsonIrred RichardsonComplete

noncomputable section

variable {n : ℕ}

private theorem exchangeMinor {R : Type} [CommRing R] (A : Sq n R)
    {k : ℕ} (h : k < n) (S : Fin k → Fin n) (J : Fin (k+1) → Fin n) :
    pluckerMinor A h.le S * pluckerMinor A h J =
      ∑ i : Fin (k+1), (-1 : R)^(i.val+k) *
        pluckerMinor A h (Fin.lastCases (J i) S) * pluckerMinor A h.le (J ∘ i.succAbove) := by
  classical
  let l := Fin.last k
  let D := A.submatrix J (Fin.castLE h)
  let B (r : Fin n) := A.submatrix (Fin.lastCases r S) (Fin.castLE h)
  let c (j : Fin (k+1)) := (-1 : R)^(k+j.val) * ((B (J l)).submatrix l.succAbove j.succAbove).det
  have cofactor (r : Fin n) : (B r).det = ∑ j, c j * A r (Fin.castLE h j) := by
    rw [Matrix.det_succ_row _ l]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (B r).submatrix l.succAbove j.succAbove = (B (J l)).submatrix l.succAbove j.succAbove := by
      ext a b
      simp [B,l]
    rw [e]
    simp [B,c,l,mul_right_comm]
  have cl : c l = pluckerMinor A h.le S := by
    have e : (B (J l)).submatrix l.succAbove l.succAbove = A.submatrix S (Fin.castLE h.le) := by
      ext a b
      simp [B,l]
    unfold c
    rw [e]
    simp [l,pow_add,pluckerMinor,← mul_pow]
  let E := D.updateCol l (fun i => (B (J i)).det)
  have ed : E.det = c l * D.det := by
    simpa only [E,cofactor,smul_eq_mul,D,Matrix.submatrix_apply] using Matrix.det_updateCol_sum D l c
  rw [← cl]
  change c l * D.det = _
  rw [← ed,Matrix.det_succ_column _ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : E.submatrix i.succAbove l.succAbove = A.submatrix (J ∘ i.succAbove) (Fin.castLE h.le) := by
    ext a b
    simp [E,l,D,Matrix.updateCol_ne,Fin.castSucc_ne_last]
  rw [e]
  simp [E,B,l,pluckerMinor]

private abbrev Z (I : FlagMinorIndex n) : IncidenceAmbient n := X (Sum.inr I)

private theorem nextMinor {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime]
    (le : incidenceCone u v w ≤ Q) (I : FlagMinorIndex n) (nz : Z I ∉ Q)
    {k : ℕ} (h : k+1 < n) :
    let a : Fin n := ⟨k,by omega⟩
    let b : Fin n := ⟨k+1,h⟩
    ∃ i : Fin (k+2), Z (Function.update I b (Fin.lastCases (I b i) (I a))) ∉ Q := by
  classical
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,h⟩
  let V (i : Fin (k+2)) := Function.update I b (Fin.lastCases (I b i) (I a))
  let U (i : Fin (k+2)) := Function.update I a (I b ∘ i.succAbove)
  let c (i : Fin (k+2)) : IncidenceAmbient n := (-1)^(i.val+(k+1))
  have rel : Z I * Z I - ∑ i, c i * Z (V i) * Z (U i) ∈ incidenceCone u v w := by
    let A := (targetSection u v w).submatrix id w
    let m (j : Fin n) (s : Fin (j.val+1) → Fin n) := pluckerMinor A j.isLt s
    let prod (j : Fin n) := ∏ l ∈ Finset.univ.erase j, m l (I l)
    have one (j : Fin n) (x : Fin (j.val+1) → Fin n) :
        incidenceSegre u v w (Function.update I j x) = prod j * m j x := by
      unfold incidenceSegre
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have raw (j : Fin n) : incidenceSegre u v w I = prod j * m j (I j) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    let K := ChartField (chartDim u v w)
    let e := algebraMap K (ConeField K)
    let φ := coneMap (chartMap u v w) (incidenceSegre u v w)
    have act (J : FlagMinorIndex n) : φ (Z J) = coneX K * e (incidenceSegre u v w J) := by
      simp [φ,Z,coneMap,e,K]
    change φ _ = 0
    simp only [map_sub,map_sum,map_mul,act,c,map_pow,map_neg,map_one,sub_eq_zero]
    have ex := congrArg e (exchangeMinor A h (I a) (I b))
    change e (m a (I a) * m b (I b)) = e _ at ex
    simp only [map_sum,map_mul,map_pow,map_neg,map_one] at ex
    calc
      _ = ((coneX K)^2 * e (prod b) * e (prod a)) * (e (m a (I a)) * e (m b (I b))) := by
        conv_lhs => lhs; rw [raw a,map_mul]
        conv_lhs => rhs; rw [raw b,map_mul]
        ring
      _ = _ := by
        rw [ex,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [V,U]
        rw [one,one,map_mul,map_mul]
        change _ = (-1 : ConeField K) ^ _ * (coneX K * (e (prod b) * e _)) * (coneX K * (e (prod a) * e _))
        ring
  change ∃ i, Z (V i) ∉ Q
  by_contra! no
  apply nz
  apply (Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime) (x := Z I) (y := Z I) ?_).elim id id
  apply (Q.sub_mem_iff_left ?_).mp (le rel)
  apply Q.sum_mem
  intro i _
  exact Q.mul_mem_right _ (Q.mul_mem_left _ (no i))

private theorem rows_injective {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)}
    (le : incidenceCone u v w ≤ Q) {I : FlagMinorIndex n} (nz : Z I ∉ Q) (j : Fin n) :
    Function.Injective (I j) := by
  intro l s eq
  by_contra ne
  apply nz
  apply le
  have zero : pluckerMinor ((targetSection u v w).submatrix id w) j.isLt (I j) = 0 :=
    Matrix.det_zero_of_row_eq ne (funext fun i => congrArg
      (fun r => targetSection u v w r (w (Fin.castLE j.isLt i))) eq)
  have z : incidenceSegre u v w I = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) zero
  change coneMap _ _ (X _) = 0
  simp [coneMap,z]

private theorem alignRows {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime]
    (le : incidenceCone u v w ≤ Q) (I : FlagMinorIndex n) (nz : Z I ∉ Q) (k : ℕ) :
    ∃ (p : Perm n) (J : FlagMinorIndex n), Z J ∉ Q ∧
      ∀ j : Fin n, j.val < k → J j = segrePivot p j := by
  classical
  induction k with
  | zero => exact ⟨1,I,nz,fun j h => by omega⟩
  | succ k ih =>
    obtain ⟨p,J,hJ,prev⟩ := ih
    by_cases hn : k < n
    · let j : Fin n := ⟨k,hn⟩
      obtain ⟨J',good,old,rows⟩ : ∃ J' : FlagMinorIndex n, Z J' ∉ Q ∧
          (∀ t : Fin n, t.val < k → J' t = segrePivot p t) ∧
          ∀ l : Fin k, J' j l.castSucc = p (Fin.castLE hn.le l) := by
        cases k with
        | zero => exact ⟨J,hJ,prev,fun l => l.elim0⟩
        | succ k =>
          let a : Fin n := ⟨k,by omega⟩
          obtain ⟨i,hi⟩ := nextMinor le J hJ hn
          refine ⟨_,hi,fun t ht => ?_,fun l => ?_⟩
          · rw [Function.update_of_ne (show t ≠ j from fun e => by subst t; exact (Nat.lt_irrefl (k+1)) ht)]; exact prev _ ht
          · change Function.update J j (Fin.lastCases (J j i) (J a)) j l.castSucc = _
            simp only [Function.update_self,Fin.lastCases_castSucc]
            exact congrFun (prev a (Nat.lt_succ_self k)) l
      let r := J' j (Fin.last k)
      let b := p.symm r
      have unused : j ≤ b := by
        by_contra! lt
        let l : Fin k := ⟨b.val,lt⟩
        have eq : J' j l.castSucc = J' j (Fin.last k) := (rows l).trans (p.apply_symm_apply r)
        exact Fin.castSucc_ne_last l (rows_injective le good j eq)
      let q := p * Equiv.swap j b
      have qj : q j = r := by simp [q,b]
      have before (t : Fin n) (ht : t < j) : q t = p t := by
        simp [q,Equiv.swap_apply_of_ne_of_ne ht.ne (ht.trans_le unused).ne]
      refine ⟨q,J',good,fun t ht => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|eq
      · rw [old t lt]
        funext l
        exact (before _ (show (Fin.castLE t.isLt l).val < j.val from
          lt_of_le_of_lt (Nat.le_of_lt_succ l.isLt) lt)).symm
      · obtain rfl : t = j := Fin.ext eq
        funext l
        refine Fin.lastCases ?_ (fun s => ?_) l
        · exact qj.symm
        · exact (rows s).trans (before _ s.isLt).symm
    · exact ⟨p,J,hJ,fun j _ => prev j (lt_of_lt_of_le j.isLt (Nat.le_of_not_gt hn))⟩

theorem exists_pivot_outside_prime {u v w : Perm n} {Q : Ideal (IncidenceAmbient n)} [Q.IsPrime]
    (le : incidenceCone u v w ≤ Q) (rel : ¬ irrelevant ℚ ≤ Q) :
    ∃ p : Perm n, pivotForm p ∉ Q := by
  classical
  obtain ⟨I,hI⟩ : ∃ I : FlagMinorIndex n, Z I ∉ Q := by
    by_contra! all
    exact rel (Ideal.span_le.mpr (by rintro _ ⟨I,rfl⟩; exact all I))
  obtain ⟨p,J,hJ,eq⟩ := alignRows le I hI n
  have e : J = segrePivot p := funext fun j => eq j j.isLt
  rw [e] at hJ
  exact ⟨p,hJ⟩


open Matrix
open private coneAlgebra from SchubertGeom.IncidenceCore
open private genericData fullKernel overMul overChart overRatios overlap_minor evalMinor
  meeting_iff flagChart_det mapChart rich_map mapUpper upperGood from SchubertGeom.RichardsonComplete

private theorem genericChart {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (mp : incidenceChartIdeal ℚ p u v w ≠ ⊤) :
    let G := transporter u v w
    let N := (targetSection u v w).submatrix id w
    ∃ b D, D.IsUpperTriangular ∧ IsUnit D.det ∧ G * flagChart p b = N * D ∧
      RingHom.ker (aeval (R := ℚ) (Sum.elim (entries G) b)).toRingHom = incidenceChartIdeal ℚ p u v w := by
  let G := transporter u v w
  let a := entries G
  obtain ⟨b,inc,x,D,can,tri,det,eq⟩ := genericData hu hv
  have ge : upperMatrix a = G := upperMatrix_entries _ inc.1
  have grow (q : Perm n) (y : Entry n → ChartField (chartDim u v w)) (C : Sq n _)
      (uc : C.IsUpperTriangular) (dc : IsUnit C.det) (ec : G * flagChart q y = flagChart w x * C)
      (E : IntermediateField ℚ _) (h : ∀ i, Sum.elim a y i ∈ E) : E = ⊤ := by
    have hg : ∀ i j, G i j ∈ E := by
      intro i j
      change transporter u v w i j ∈ E
      rcases lt_trichotomy i j with l|l|l
      · exact h (.inl ⟨(i,j),l⟩)
      · subst j; rw [inc.1.1]; exact E.one_mem
      · rw [inc.1.2 _ _ l]; exact E.zero_mem
    apply incidence_chart_generates hu hv E _ hg
    let := invertibleOfIsUnitDet C dc
    have back : (G * flagChart q y) * C⁻¹ = flagChart w x := by rw [ec,mul_nonsing_inv_cancel_right _ _ dc]
    have hx (j) : x j ∈ E.toSubfield := (flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular uc) back j) ▸
      overRatios (overMul (E := E.toSubfield) hg (overChart (fun i => h (.inr i)))) w j
    intro i j
    obtain ⟨l,rfl⟩ := w.surjective j
    change (targetSection u v w).submatrix id w i l ∈ E
    rw [can]
    exact overChart hx i l
  let c := Sum.elim a b
  have ker := (fullKernel c (show incidencePoint u v w (upperMatrix (c ∘ Sum.inl))
    (flagChart w (c ∘ Sum.inr)) from ge ▸ inc) (grow w b D tri det eq)).1
  have mw : incidenceChartIdeal ℚ w u v w ≠ ⊤ := ker ▸ (RingHom.ker_isPrime _).ne_top
  have piv (k) : plucker (flagChart w b) k p ≠ 0 := by
    have nz := overlap_minor mp mw k
    rw [← ker] at nz
    change aeval c _ ≠ 0 at nz
    rwa [evalMinor] at nz
  obtain ⟨y,A,ua,da,ey⟩ := (flagChart_open_iff _ inc.2.1 p).mp piv
  let c' := Sum.elim a y
  have pt : incidencePoint u v w (upperMatrix (c' ∘ Sum.inl)) (flagChart p (c' ∘ Sum.inr)) := by
    change incidencePoint u v w (upperMatrix a) (flagChart p y)
    rw [ge,← ey]
    exact ⟨inc.1,(det_mul (flagChart w b) A) ▸ inc.2.1.mul da,(richardson_mul_upper_iff _ _ ua da _ _).mpr inc.2.2.1,
      (mul_assoc G (flagChart w b) A) ▸ (richardson_mul_upper_iff _ _ ua da _ _).mpr inc.2.2.2⟩
  have ec : G * flagChart p y = flagChart w x * (D*A) := by rw [← ey,← mul_assoc,eq,mul_assoc]
  have uc := Matrix.BlockTriangular.mul tri ua
  have dc : IsUnit (D*A).det := (det_mul D A) ▸ det.mul da
  exact ⟨y,D*A,uc,dc,can ▸ ec,(fullKernel c' pt (grow p y (D*A) uc dc ec)).1⟩

private theorem chartScalar {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (mp : incidenceChartIdeal F p u v w ≠ ⊤) :
    let J := incidenceChartIdeal F p u v w
    RingHom.ker (aeval (R := ℚ) (fun j => Ideal.Quotient.mk J (X j))).toRingHom =
      incidenceChartIdeal ℚ p u v w := by
  let J := incidenceChartIdeal F p u v w
  let B := MvPolynomial (PairVars n) F ⧸ J
  let ψ := aeval (R := ℚ) (fun j => Ideal.Quotient.mk J (X j))
  obtain ⟨pj,dim⟩ := incidenceChart_prime_dimension hu hv mp
  let : J.IsPrime := pj
  have low : RingHom.ker ψ.toRingHom ≤ incidenceChartIdeal ℚ p u v w := by
    intro f hf x hx
    let g := algebraMap ℚ F
    have hit : incidencePoint u v w (upperMatrix (g ∘ x ∘ Sum.inl)) (flagChart p (g ∘ x ∘ Sum.inr)) := by
      refine ⟨upperGood _,flagChart_det _ _,mapChart g p _ ▸ rich_map g hx.2.2.1,?_⟩
      have hh := rich_map g hx.2.2.2
      rwa [map_mul,mapUpper,mapChart] at hh
    let ev := Ideal.Quotient.liftₐ J (aeval (g ∘ x)) (fun b hb => hb _ hit)
    have comp : (ev.restrictScalars ℚ).comp ψ = (Algebra.ofId ℚ F).comp (aeval x) := by ext; simp [ψ,ev,g]
    apply g.injective
    change ((Algebra.ofId ℚ F).comp (aeval x)) f = _
    rw [← comp,AlgHom.comp_apply,show ψ f = 0 from hf,map_zero,map_zero]
  have rat := (meeting_iff (K := ℚ) hu hv).mpr ((meeting_iff hu hv).mp mp)
  have pd := incidenceChart_trdeg_rat hu hv rat
  have bound : Algebra.trdeg ℚ (MvPolynomial (PairVars n) ℚ ⧸ RingHom.ker ψ.toRingHom) ≤ chartDim u v w := by
    apply (Ideal.quotientKerEquivRange ψ).trdeg_eq.trans_le
    have tow := trdeg_add_eq ℚ F (A := B)
    rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic ℚ F),zero_add,dim] at tow
    exact (trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans_eq tow.symm
  apply low.antisymm
  by_contra no
  have lt := prime_dimension_lt (K := ℚ) (RingHom.ker_isPrime _) (incidenceChartIdeal_prime rat) (lt_of_le_not_ge low no)
  have small := Cardinal.toNat_le_toNat bound Cardinal.natCast_lt_aleph0
  simp only [primeDimension,pd,Cardinal.toNat_natCast] at lt small
  omega


private def flagProduct {R : Type} [CommRing R] (M : Sq n R) (I : FlagMinorIndex n) :=
  ∏ j : Fin n, pluckerMinor M j.isLt (I j)

private def trial {R : Type} [CommRing R] [Algebra ℚ R] (a : Entry n → R) (M : Sq n R) :
    IncidenceAmbient n →ₐ[ℚ] Polynomial R := aeval (Sum.elim (Polynomial.C ∘ a)
      (fun I => Polynomial.X * Polynomial.C (flagProduct M I)))

private theorem trial_eval {F : Type} [Field F] [Algebra ℚ F] (a : Entry n → F) (M : Sq n F)
    (t : F) (f : IncidenceAmbient n) : (trial a M f).eval t =
      aeval (Sum.elim a (fun I => t * flagProduct M I)) f := by
  let e := (Polynomial.aeval (R := F) t).restrictScalars ℚ
  have cmp : e.comp (trial a M) = aeval (Sum.elim a (fun I => t * flagProduct M I)) := by
    ext j
    cases j <;> simp [e,trial]
    ring
  exact DFunLike.congr_fun cmp f

private theorem trial_mul {F : Type} [Field F] [Algebra ℚ F] [Infinite F]
    (a : Entry n → F) (M D : Sq n F) (up : D.IsUpperTriangular) (d : IsUnit D.det)
    (f : IncidenceAmbient n) : trial a (M*D) f = 0 ↔ trial a M f = 0 := by
  let c := ∏ j : Fin n, ∏ i : Fin (j.val+1), D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i)
  have diag (i : Fin n) : D i i ≠ 0 := by
    rw [det_of_isUpperTriangular up] at d
    exact Finset.prod_ne_zero_iff.mp d.ne_zero i (Finset.mem_univ _)
  have nz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ => diag _
  have act (I : FlagMinorIndex n) : flagProduct (M*D) I = flagProduct M I * c := by
    simp [flagProduct,pluckerMinor_mul_upper _ _ up,c,Finset.prod_mul_distrib]
  have ev (t : F) : (trial a (M*D) f).eval t = (trial a M f).eval (t*c) := by
    simp only [trial_eval,act]
    congr 2
    funext I
    cases I <;> simp [mul_left_comm,mul_comm]
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    have H := ev (t/c)
    simpa [nz,h] using H.symm
  · intro h
    apply Polynomial.funext
    intro t
    simp [ev,h]

private theorem cone_trial (u v w : Perm n) (f : IncidenceAmbient n) :
    f ∈ incidenceCone u v w ↔
      trial (entries (transporter u v w)) ((targetSection u v w).submatrix id w) f = 0 := by
  let K := ChartField (chartDim u v w)
  let a := entries (transporter u v w)
  let M := (targetSection u v w).submatrix id w
  let _ : Algebra ℚ (ConeField K) := coneAlgebra ℚ K
  let e := IsScalarTower.toAlgHom ℚ (Polynomial K) (ConeField K)
  have constant (x : K) : algebraMap (Polynomial K) (ConeField K) (Polynomial.C x) = algebraMap K _ x :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) (ConeField K) x).symm
  have cmp : e.comp (trial a M) = coneMap (chartMap u v w) (incidenceSegre u v w) := by
    ext j
    cases j with
    | inl i =>
      simp [e,trial,coneMap,chartMap,a,entries,constant]
      rfl
    | inr i =>
      simp [e,trial,coneMap,coneX,M,flagProduct,incidenceSegre,constant]
      rfl
  change coneMap _ _ f = 0 ↔ _
  rw [← cmp,AlgHom.comp_apply]
  exact map_eq_zero_iff e (IsFractionRing.injective (Polynomial K) (ConeField K))

private def chartTrial (p : Perm n) :=
  let a := fun e : Entry n => X (R := ℚ) (Sum.inl e : PairVars n)
  let b := fun e : Entry n => X (R := ℚ) (Sum.inr e : PairVars n)
  trial a (upperMatrix a * flagChart p b)

private theorem chartTrial_map {R : Type} [CommRing R] [Algebra ℚ R] (p : Perm n)
    (c : PairVars n → R) (f : IncidenceAmbient n) :
    ((chartTrial p f).map (aeval (R := ℚ) c).toRingHom) =
      trial (c ∘ Sum.inl) (upperMatrix (c ∘ Sum.inl) * flagChart p (c ∘ Sum.inr)) f := by
  let e := aeval (R := ℚ) c
  have flags {M : Sq n (MvPolynomial (PairVars n) ℚ)} (I : FlagMinorIndex n) :
      e (flagProduct M I) = flagProduct (e.toRingHom.mapMatrix M) I := by
    simp only [flagProduct,map_prod,pluckerMinor]
    exact Finset.prod_congr rfl fun j _ => e.toRingHom.map_det _
  have cmp : (Polynomial.mapAlgHom e).comp (chartTrial p) =
      trial (c ∘ Sum.inl) (upperMatrix (c ∘ Sum.inl) * flagChart p (c ∘ Sum.inr)) := by
    ext1 j
    cases j with
    | inl i => simp [chartTrial,trial,e]
    | inr i =>
      simp only [AlgHom.comp_apply,chartTrial,trial,aeval_X,Sum.elim_inr,Polynomial.coe_mapAlgHom,Polynomial.map_mul,
        Polynomial.map_X,Polynomial.map_C]
      apply congrArg (fun t => Polynomial.X * Polynomial.C t)
      change e (flagProduct _ i) = _
      rw [flags,map_mul,mapChart,mapUpper]
      have xyz (g : Entry n → PairVars n) : e.toRingHom ∘ (fun i => X (g i)) = c ∘ g := by
        funext i; simp [e]
      rw [xyz,xyz]
  exact DFunLike.congr_fun cmp f


private theorem scalarMem {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (mp : incidenceChartIdeal F p u v w ≠ ⊤) (g : MvPolynomial (PairVars n) ℚ) :
    g ∈ incidenceChartIdeal ℚ p u v w ↔
      ∀ c : PairVars n → F, incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)) →
        aeval c g = 0 := by
  let J := incidenceChartIdeal F p u v w
  have cmp : (Ideal.Quotient.mkₐ F J).toRingHom.comp (MvPolynomial.map (algebraMap ℚ F)) =
      (aeval (R := ℚ) (fun j => Ideal.Quotient.mk J (X j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
      simpa using DFunLike.congr_fun (Subsingleton.elim ((Ideal.Quotient.mk J).comp (C.comp (algebraMap ℚ F))) (algebraMap ℚ _)) r
    · intro i; simp
  rw [← chartScalar hu hv mp]
  change (aeval (R := ℚ) _) g = 0 ↔ _
  rw [show (aeval (R := ℚ) (fun j => Ideal.Quotient.mk J (X j))) g = Ideal.Quotient.mk J (map (algebraMap ℚ F) g)
    from (DFunLike.congr_fun cmp g).symm,Ideal.Quotient.eq_zero_iff_mem]
  change (∀ x, _ → aeval x (map (algebraMap ℚ F) g) = 0) ↔ _
  simp only [aeval_map_algebraMap]
  rfl

private theorem cone_chart {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (mp : incidenceChartIdeal F p u v w ≠ ⊤) (f : IncidenceAmbient n) :
    f ∈ incidenceCone u v w ↔ ∀ c : PairVars n → F,
      incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)) →
        trial (c ∘ Sum.inl) (upperMatrix (c ∘ Sum.inl) * flagChart p (c ∘ Sum.inr)) f = 0 := by
  let G := transporter u v w
  let a := entries G
  obtain ⟨b,D,up,det,he,ker⟩ := genericChart hu hv ((meeting_iff hu hv).mpr ((meeting_iff hu hv).mp mp))
  let c := Sum.elim a b
  have ge : upperMatrix (c ∘ Sum.inl) = G := upperMatrix_entries _ (transporter_unitUpper hu hv)
  have gen : trial (c ∘ Sum.inl) (upperMatrix (c ∘ Sum.inl) * flagChart p (c ∘ Sum.inr)) f =
      trial a (((targetSection u v w).submatrix id w)*D) f := by
    rw [ge]
    exact congrArg (fun N => trial a N f) he
  rw [cone_trial,← trial_mul _ _ D up det,← gen,← chartTrial_map]
  have zero {T : Type} [CommRing T] [Algebra ℚ T] (x : PairVars n → T) :
      ((chartTrial p f).map (aeval x).toRingHom) = 0 ↔ ∀ j, aeval x ((chartTrial p f).coeff j) = 0 := by
    rw [Polynomial.ext_iff]; simp only [Polynomial.coeff_map,Polynomial.coeff_zero,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  rw [zero]
  have mem (j : ℕ) : aeval c ((chartTrial p f).coeff j) = 0 ↔
      (chartTrial p f).coeff j ∈ incidenceChartIdeal ℚ p u v w := by rw [← ker]; rfl
  simp_rw [mem,scalarMem hu hv mp,← chartTrial_map,zero]
  exact ⟨fun h x hx j => h j x hx,fun h j x hx => h x hx j⟩

def segrePoint (F : Type) [Field F] (u v w : Perm n) : Set ((Entry n ⊕ FlagMinorIndex n) → F) :=
  {x | ∃ (G Y : Sq n F) (t : F), incidencePoint u v w G Y ∧
    x = Sum.elim (entries G) (fun I => t * flagProduct (G*Y) I)}

private theorem cone_points {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) (f : IncidenceAmbient n) :
    f ∈ incidenceCone u v w ↔ f ∈ vanishingIdeal ℚ (segrePoint F u v w) := by
  constructor
  · rintro hf _ ⟨G,Y,t,pt,rfl⟩
    obtain ⟨p,b,A,ua,da,eq,_⟩ := exists_pivot_chart 1 Y pt.2.1
    let c := Sum.elim (entries G) b
    have ge : upperMatrix (c ∘ Sum.inl) = G := upperMatrix_entries _ pt.1
    have hit : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)) := by
      rw [ge]; change incidencePoint u v w G (flagChart p b)
      rw [← eq]
      exact ⟨pt.1,(det_mul Y A) ▸ pt.2.1.mul da,(richardson_mul_upper_iff _ _ ua da _ _).mpr pt.2.2.1,
        (mul_assoc G Y A) ▸ (richardson_mul_upper_iff _ _ ua da _ _).mpr pt.2.2.2⟩
    have mp : incidenceChartIdeal F p u v w ≠ ⊤ := by
      intro ht
      have zero := (show (1 : MvPolynomial (PairVars n) F) ∈ incidenceChartIdeal F p u v w
        from ht ▸ Submodule.mem_top) c hit
      simp at zero
    have z := (cone_chart hu hv mp f).mp hf c hit
    rw [ge] at z
    change trial (entries G) (G*flagChart p b) f = 0 at z
    rw [← eq,← mul_assoc,trial_mul _ _ _ ua da] at z
    rw [← trial_eval,z,Polynomial.eval_zero]
  · intro h
    have meet := (meeting_iff (K := F) (p := w) hu hv).mpr ⟨hu,Bruhat.refl _⟩
    apply (cone_chart hu hv meet f).mpr
    intro c pt
    let G := upperMatrix (c ∘ Sum.inl)
    have ent : entries G = c ∘ Sum.inl := by funext i; simp [G,entries,upperMatrix,i.property]
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero,trial_eval]
    change aeval (Sum.elim _ (fun I => t * flagProduct (G * _) I)) f = 0
    rw [← ent]
    exact h _ ⟨G,flagChart w (c ∘ Sum.inr),t,pt,rfl⟩

private abbrev Kbar := AlgebraicClosure ℚ

local instance : Algebra ℚ Kbar := AlgebraicClosure.instAlgebra ℚ

theorem incidenceCone_eq_geom {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (f : IncidenceAmbient n) : f ∈ incidenceCone u v w ↔
      map (algebraMap ℚ (AlgebraicClosure ℚ)) f ∈
        vanishingIdeal (AlgebraicClosure ℚ) (segrePoint (AlgebraicClosure ℚ) u v w) := by
  rw [cone_points (F := AlgebraicClosure ℚ) hu hv]
  change (∀ x, _ → aeval x f = 0) ↔ ∀ x, _ → aeval x _ = 0
  simp only [aeval_map_algebraMap]


theorem incidenceCone_le_of_output {u v z w : Perm n} (zw : Bruhat z w) (uz : Bruhat u z)
    (vz : Bruhat v z) : incidenceCone u v w ≤ incidenceCone u v z := by
  intro f hf
  apply (cone_points (F := ℚ) uz vz f).mpr
  intro x hx
  obtain ⟨G,Y,t,pt,eq⟩ := hx
  have up {M : Sq n ℚ} (h : Schubert z M) : Schubert w M :=
    fun k q ne r => ((bruhat_iff_rankBelow ..).mp zw k r).trans (h k q ne r)
  apply (cone_points (F := ℚ) (uz.trans zw) (vz.trans zw) f).mp hf x
  exact ⟨G,Y,t,⟨pt.1,pt.2.1,⟨up pt.2.2.1.1,pt.2.2.1.2⟩,up pt.2.2.2.1,pt.2.2.2.2⟩,eq⟩

theorem incidenceCone_le_of_input {u v z w : Perm n} (vz : Bruhat v z) (zw : Bruhat z w)
    (uw : Bruhat u w) : incidenceCone u v w ≤ incidenceCone u z w := by
  intro f hf
  apply (cone_points (F := ℚ) uw zw f).mpr
  rintro x ⟨G,Y,t,pt,eq⟩
  apply (cone_points (F := ℚ) uw (vz.trans zw) f).mp hf x
  exact ⟨G,Y,t,⟨pt.1,pt.2.1,pt.2.2.1,pt.2.2.2.1,fun k q ne r =>
    (pt.2.2.2.2 k q ne r).trans ((bruhat_iff_rankBelow ..).mp vz k r)⟩,eq⟩

open private cramer_columns patchVariable_action patchVariable_diag patchVariable_zero from SchubertGeom.IncidenceCore
open private map_plucker from SchubertGeom.RichardsonComplete

private theorem weak_upper {R : Type} [CommRing R] {M D : Sq n R} (up : D.IsUpperTriangular)
    {v w : Perm n} (h : Richardson v w M) : Richardson v w (M*D) := by
  have nz (k q) (ne : plucker (M*D) k q ≠ 0) : plucker M k q ≠ 0 := by
    intro hz; exact ne (by rw [plucker_mul_upper _ _ up,hz,zero_mul])
  exact ⟨fun k q ne => h.1 k q (nz k q ne),fun k q ne => h.2 k q (nz k q ne)⟩

private theorem flagProduct_mul {R : Type} [CommRing R] (M D : Sq n R) (up : D.IsUpperTriangular)
    (I : FlagMinorIndex n) : flagProduct (M*D) I = flagProduct M I *
      ∏ j : Fin n, ∏ i : Fin (j.val+1), D (Fin.castLE j.isLt i) (Fin.castLE j.isLt i) := by
  simp [flagProduct,pluckerMinor_mul_upper _ _ up,Finset.prod_mul_distrib]

private theorem flagProduct_map {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (M : Sq n R) (I : FlagMinorIndex n) : e (flagProduct M I) = flagProduct (e.mapMatrix M) I := by
  simp only [flagProduct,map_prod,pluckerMinor]
  exact Finset.prod_congr rfl fun j _ => e.map_det _

private theorem upper_det {R : Type} [CommRing R] {G : Sq n R} (h : UnitUpper G) : G.det = 1 := by
  rw [det_of_isUpperTriangular (fun {i j} hij => h.2 i j hij)]
  simp [h.1]

private theorem reconstructed {F : Type} [Field F] [Algebra ℚ F]
    {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (x : Entry n ⊕ FlagMinorIndex n → F) (z : Perm n)
    (le : incidenceCone u v w ≤ RingHom.ker (aeval (R := ℚ) x).toRingHom)
    (nz : x (.inr (segrePivot z)) ≠ 0) : x ∈ segrePoint F u v w := by
  classical
  let K := ChartField (chartDim u v w)
  let _ : Algebra ℚ (ConeField K) := coneAlgebra ℚ K
  let φ := (coneMap (chartMap u v w) (incidenceSegre u v w)).toRingHom
  let e := (aeval (R := ℚ) x).toRingHom
  let ι := algebraMap K (ConeField K)
  let A := (targetSection u v w).submatrix id w
  let G := upperMatrix (fun i : Entry n => X (R := ℚ) (Sum.inl i : Entry n ⊕ FlagMinorIndex n))
  let N : Sq n (IncidenceAmbient n) := patchVariable z
  let Y := G.adjugate * N
  have ug := upperGood (fun i : Entry n => X (R := ℚ) (Sum.inl i : Entry n ⊕ FlagMinorIndex n))
  have gy : G*Y = N := by rw [← mul_assoc,Matrix.mul_adjugate,upper_det ug,one_smul,one_mul]
  let g := transporter u v w
  have φg : φ.mapMatrix G = ι.mapMatrix g := by
    ext i j
    rw [show G = upperMatrix _ from rfl,mapUpper]
    have eq : φ ∘ (fun i : Entry n => X (R := ℚ) (Sum.inl i : Entry n ⊕ FlagMinorIndex n)) = ι ∘ entries g := by
      funext i; simp [φ,ι,coneMap,chartMap,g,entries,K]
    rw [eq,← mapUpper,upperMatrix_entries _ (transporter_unitUpper hu hv)]
  let m (j : Fin n) := pluckerMinor A j.isLt (segrePivot z j)
  obtain ⟨B,ub,eb⟩ := cramer_columns A z (fun j => ∏ i ∈ Finset.univ.erase j, m i)
  let B' : Sq n (ConeField K) := coneX K • ι.mapMatrix B
  have ub' : B'.IsUpperTriangular := by
    intro i j h
    change coneX K * ι (B i j) = 0
    rw [ub h,map_zero,mul_zero]
  have φn : φ.mapMatrix N = ι.mapMatrix A * B' := by
    rw [Matrix.mul_smul,← map_mul]
    ext r j
    change coneMap _ _ (patchVariable z r j) = coneX K * ι ((A*B) r j)
    rw [patchVariable_action,eb]
  obtain ⟨b,inc,_,D,can,ud,dd,eq⟩ := genericData hu hv
  have inv := invertibleOfIsUnitDet D dd
  have back : g * flagChart w b * D⁻¹ = A := by rw [eq,mul_nonsing_inv_cancel_right _ _ dd,← can]
  have ug' := transporter_unitUpper hu hv
  have sg : g.adjugate * A = flagChart w b * D⁻¹ := by
    rw [← back,← mul_assoc,← mul_assoc,Matrix.adjugate_mul,upper_det ug',one_smul,one_mul]
  have src : Richardson u w (φ.mapMatrix Y) := by
    change Richardson u w (φ.mapMatrix (G.adjugate * N))
    rw [map_mul,RingHom.map_adjugate,φg,φn,← mul_assoc,← RingHom.map_adjugate,← map_mul,sg]
    exact weak_upper ub' (rich_map ι (weak_upper (blockTriangular_inv_of_blockTriangular ud) inc.2.2.1))
  have tgt : Richardson v w (φ.mapMatrix N) := by
    rw [φn]
    exact weak_upper ub' (rich_map ι (back ▸ weak_upper (blockTriangular_inv_of_blockTriangular ud) inc.2.2.2))
  have reflect {d : Perm n} (M : Sq n (IncidenceAmbient n)) (h : Richardson d w (φ.mapMatrix M)) :
      Richardson d w (e.mapMatrix M) := by
    have ne (k q) (good : plucker (e.mapMatrix M) k q ≠ 0) : plucker (φ.mapMatrix M) k q ≠ 0 := by
      rw [map_plucker] at good ⊢
      exact fun zero => good (le zero)
    exact ⟨fun k q r => h.1 k q (ne k q r),fun k q r => h.2 k q (ne k q r)⟩
  have base : e.mapMatrix G = upperMatrix (x ∘ Sum.inl) := by
    rw [show G = upperMatrix _ from rfl,mapUpper]
    congr 1; funext i; simp [e]
  have diag (j : Fin n) : (e.mapMatrix N) (z j) j = x (.inr (segrePivot z)) := by
    change e (patchVariable z (z j) j) = _
    rw [patchVariable_diag]; simp [e,pivotForm]
  have low {i j : Fin n} (lt : i < j) : (e.mapMatrix N) (z i) j = 0 := le (patchVariable_zero z lt)
  have non (j : Fin n) : pluckerMinor (e.mapMatrix N) j.isLt (segrePivot z j) ≠ 0 := by
    let M := (e.mapMatrix N).submatrix (segrePivot z j) (Fin.castLE j.isLt)
    have l : M.IsLowerTriangular := fun _ _ h => low (show Fin.castLE j.isLt _ < Fin.castLE j.isLt _ from h)
    change M.det ≠ 0
    rw [det_of_isLowerTriangular _ l]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (diag (Fin.castLE j.isLt i)).trans_ne nz
  have unit : IsUnit (e.mapMatrix N).det := by
    have l : ((e.mapMatrix N).submatrix z id).IsLowerTriangular := fun _ _ h => low h
    have d := det_of_isLowerTriangular _ l
    rw [det_permute] at d
    have ne : (∏ i : Fin n, (e.mapMatrix N) (z i) i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (diag i).trans_ne nz
    exact (mul_ne_zero_iff.mp (d.trans_ne ne)).2.isUnit
  have prod := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => non j)
  change flagProduct (e.mapMatrix N) (segrePivot z) ≠ 0 at prod
  have rel (I : FlagMinorIndex n) : Z I * flagProduct N (segrePivot z) -
      pivotForm z * flagProduct N I ∈ incidenceCone u v w := by
    change φ _ = 0
    have act (J) : φ (Z J) = coneX K * ι (flagProduct A J) := by simp [φ,Z,coneMap,ι,K,flagProduct,A,incidenceSegre]
    change φ (Z I * _ - Z (segrePivot z) * _) = _
    simp only [map_sub,map_mul,act,flagProduct_map φ N,φn,flagProduct_mul _ _ ub',flagProduct_map ι A]
    ring
  have eGY : e.mapMatrix G * e.mapMatrix Y = e.mapMatrix N := by rw [← map_mul,gy]
  have pt : incidencePoint u v w (e.mapMatrix G) (e.mapMatrix Y) := by
    refine ⟨base ▸ upperGood _,?_,reflect Y src,eGY ▸ reflect N tgt⟩
    rw [← eGY,det_mul] at unit
    exact (IsUnit.mul_iff.mp unit).2
  refine ⟨_,_,x (.inr (segrePivot z)) / flagProduct (e.mapMatrix N) (segrePivot z),pt,?_⟩
  funext j
  cases j with
  | inl i => simp [base,entries,upperMatrix,i.property]
  | inr I =>
    have r : e _ = 0 := le (rel I)
    rw [map_sub,map_mul,map_mul,flagProduct_map,flagProduct_map,sub_eq_zero] at r
    simp only [e,Z,pivotForm,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] at r
    change x (.inr I) * flagProduct (e.mapMatrix N) (segrePivot z) =
      x (.inr (segrePivot z)) * flagProduct (e.mapMatrix N) I at r
    simp only [Sum.elim_inr,eGY]
    field_simp [prod]
    linear_combination r


open private minor_eq from SchubertGeom.RichardsonComplete

private theorem targetBoundary {F : Type} [Field F] {u v w : Perm n} {G Y : Sq n F}
    (pt : incidencePoint u v w G Y) :
    (flagProduct (G*Y) (segrePivot v) = 0 →
      ∃ z ∈ inputBoundary v w, incidencePoint u z w G Y) ∧
    (flagProduct (G*Y) (segrePivot w) = 0 →
      ∃ z ∈ outputBoundary u v w, incidencePoint u v z G Y) := by
  classical
  let M := G*Y
  have gd : IsUnit G.det := (upper_det pt.1) ▸ isUnit_one
  have md : IsUnit M.det := (det_mul G Y) ▸ gd.mul pt.2.1
  have pivot (p : Perm n) (h : ∀ k, plucker M k p ≠ 0) : flagProduct M (segrePivot p) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (minor_eq j.isLt M p).trans_ne (h _)
  constructor
  · intro h
    obtain ⟨q,b,D,ud,dd,eq,supp⟩ := exists_pivot_chart Fin.revPerm M md
    have ne := (flagChart_open_iff M md q).mpr ⟨b,D,ud,dd,eq⟩
    have vq : Bruhat v q := (bruhat_iff_rankBelow ..).mpr fun k => pt.2.2.2.2 k q (ne k)
    have qw : Bruhat q w := (bruhat_iff_rankBelow ..).mpr fun k => pt.2.2.2.1 k q (ne k)
    obtain ⟨z,edge,zq⟩ := vq.cases_head.resolve_left (fun e => pivot q ne (e ▸ h))
    have opp := oppSchubert_of_column_support q (flagChart q b) (fun i j nz => by
      have s : i.rev ≤ (q j).rev := supp i j nz
      simpa using s)
    have orig := ((richardson_mul_upper_iff M D ud dd q w).mp ⟨by
      exact ((richardson_mul_upper_iff M D ud dd v w).mpr pt.2.2.2).1,eq ▸ opp⟩).2
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,Bruhat.trans zq qw⟩,
      pt.1,pt.2.1,pt.2.2.1,pt.2.2.2.1,fun k p hn r =>
        (orig k p hn r).trans ((bruhat_iff_rankBelow ..).mp zq k r)⟩
  · intro h
    obtain ⟨q,b,D,ud,dd,eq,supp⟩ := exists_pivot_chart 1 M md
    have ne := (flagChart_open_iff M md q).mpr ⟨b,D,ud,dd,eq⟩
    have qw : Bruhat q w := (bruhat_iff_rankBelow ..).mpr fun k => pt.2.2.2.1 k q (ne k)
    obtain ⟨z,qz,edge⟩ := qw.cases_tail.resolve_left (fun e => pivot q ne (e ▸ h))
    have ord := schubert_of_column_support q (flagChart q b) (fun i j nz => supp i j nz)
    have mQ := ((richardson_mul_upper_iff M D ud dd v q).mp ⟨eq ▸ ord,
      ((richardson_mul_upper_iff M D ud dd v w).mpr pt.2.2.2).2⟩).1
    have mz : Schubert z M := fun k p hn r => ((bruhat_iff_rankBelow ..).mp qz k r).trans (mQ k p hn r)
    have source := schubert_mul_upper (fun {i j} hij => pt.1.inv.2 i j hij) mz
    have yz : Schubert z Y := by simpa [M,Matrix.nonsing_inv_mul_cancel_left G Y gd] using source
    have newPt : incidencePoint u v z G Y := ⟨pt.1,pt.2.1,⟨yz,pt.2.2.1.2⟩,mz,pt.2.2.2.2⟩
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,incidence_order newPt⟩,newPt⟩

private theorem prime_union {T : Type} (s : Finset T) (J : T → Ideal (IncidenceAmbient n))
    {Q : Ideal (IncidenceAmbient n)} (pq : Q.IsPrime) {p : Perm n} (outside : pivotForm p ∉ Q)
    (points : ∀ x ∈ zeroLocus Kbar Q, x (.inr (segrePivot p)) ≠ 0 → ∃ z ∈ s, x ∈ zeroLocus Kbar (J z)) :
    ∃ z ∈ s, J z ≤ Q := by
  apply pq.inf_le'.mp
  intro f hf
  suffices prod : pivotForm p * f ∈ Q from (pq.mem_or_mem prod).resolve_left outside
  rw [← pq.radical,← vanishingIdeal_zeroLocus_eq_radical (K := Kbar)]
  intro x hx
  rw [map_mul]
  simp only [pivotForm,aeval_X]
  by_cases h : x (.inr (segrePivot p)) = 0
  · simp [h]
  obtain ⟨z,hz,pt⟩ := points x hx h
  exact mul_eq_zero_of_right _ (pt f ((show s.inf J ≤ J z from Finset.inf_le hz) hf))

theorem topPrimeCover_proved (n : ℕ) : topPrimeCover n := by
  classical
  intro u v w hu hv _ Q pq rel high
  let _ : Q.IsPrime := pq
  have get {p : Perm n} (h : incidenceCone u v w ⊔ Ideal.span {pivotForm p} ≤ Q) :
      ∃ q : Perm n, pivotForm q ∉ Q ∧
        ∀ x ∈ zeroLocus Kbar Q, x (.inr (segrePivot q)) ≠ 0 →
        ∃ (G Y : Sq n Kbar) (t : Kbar), incidencePoint u v w G Y ∧
          x = Sum.elim (entries G) (fun I => t * flagProduct (G*Y) I) ∧ flagProduct (G*Y) (segrePivot p) = 0 := by
    have incl : incidenceCone u v w ≤ Q := le_sup_left.trans h
    obtain ⟨q,hq⟩ := exists_pivot_outside_prime incl rel
    refine ⟨q,hq,fun x hx nx => ?_⟩
    have spec : incidenceCone u v w ≤ RingHom.ker (aeval (R := ℚ) x).toRingHom := fun g hg => hx g (incl hg)
    obtain ⟨G,Y,t,pt,eq⟩ := reconstructed hu hv x q spec nx
    have v0 : x (.inr (segrePivot p)) = 0 := by
      have cut : Ideal.span {pivotForm p} ≤ Q := le_sup_right.trans h
      have van := hx _ (cut (Ideal.subset_span (by simp : pivotForm p ∈ ({pivotForm p} : Set _))))
      simpa [pivotForm] using van
    rw [eq] at v0 nx
    exact ⟨G,Y,t,pt,eq,(mul_eq_zero.mp v0).resolve_left (left_ne_zero_of_mul nx)⟩
  have same {a b : Perm n} (ha : Bruhat u b) (hb : Bruhat a b) (dim : chartDim u a b + 1 = chartDim u v w)
      (sub : incidenceCone u a b ≤ Q) : incidenceCone u a b = Q := by
    apply sub.antisymm
    by_contra no
    have lt := prime_dimension_lt (K := ℚ) (incidenceCone_isPrime u a b) pq (lt_of_le_not_ge sub no)
    rw [incidenceCone_primeDimension ha hb,dim] at lt
    omega
  have bound := inversion_bound u
  constructor
  · intro cut
    obtain ⟨q,nq,pts⟩ := get cut
    obtain ⟨z,hz,sub⟩ := prime_union (inputBoundary v w) (fun z => incidenceCone u z w) pq nq (by
      intro x hx nx
      obtain ⟨G,Y,t,pt,eq,van⟩ := pts x hx nx
      obtain ⟨z,hz,newPt⟩ := (targetBoundary pt).1 van
      have zw : Bruhat z w := (Finset.mem_filter.mp hz).2
      exact ⟨z,hz,fun f hf => (cone_points (F := Kbar) hu zw f).mp hf x ⟨G,Y,t,newPt,eq⟩⟩)
    obtain ⟨cover,zw⟩ := Finset.mem_filter.mp (show z ∈ (higherCovers v).filter _ from hz)
    obtain ⟨_,_,_,_,len⟩ := (Finset.mem_filter.mp cover).2
    refine ⟨z,hz,same hu zw ?_ sub⟩
    have := zw.length_le
    unfold chartDim
    omega
  · intro cut
    obtain ⟨q,nq,pts⟩ := get cut
    obtain ⟨z,hz,sub⟩ := prime_union (outputBoundary u v w) (fun z => incidenceCone u v z) pq nq (by
      intro x hx nx
      obtain ⟨G,Y,t,pt,eq,van⟩ := pts x hx nx
      obtain ⟨z,hz,newPt⟩ := (targetBoundary pt).2 van
      obtain ⟨uz,vz⟩ := incidence_order newPt
      exact ⟨z,hz,fun f hf => (cone_points (F := Kbar) uz vz f).mp hf x ⟨G,Y,t,newPt,eq⟩⟩)
    obtain ⟨cover,uz,vz⟩ := Finset.mem_filter.mp (show z ∈ (lowerCovers w).filter _ from hz)
    obtain ⟨_,_,_,_,len⟩ := (Finset.mem_filter.mp cover).2
    refine ⟨z,hz,same uz vz ?_ sub⟩
    have := vz.length_le
    unfold chartDim
    omega

end

end OMA.S_arxiv_2608_17378.Sweep
