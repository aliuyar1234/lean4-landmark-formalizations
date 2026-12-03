import SchubertGeom.RichardsonIrred
import SchubertGeom.Sweep
import SchubertGeom.SegreSlice

namespace OMA.S_arxiv_2608_17378.RichardsonComplete

noncomputable section

open RichardsonIrred Matrix Sweep MvPolynomial

variable {ι κ K : Type} [Field K] {n : ℕ}

private abbrev Pt (ι K : Type) := ι → K

/-- Functions represented by a polynomial fraction on a principal open containing the point. -/
private def regular (a : Pt ι K) : Subalgebra K (Pt ι K → K) where
  carrier := {f | ∃ p q : MvPolynomial ι K, aeval a q ≠ 0 ∧
    ∀ x, aeval x q ≠ 0 → f x = aeval x p / aeval x q}
  algebraMap_mem' c := ⟨C c, 1, by simp, by simp⟩
  mul_mem' := by
    rintro f g ⟨p,q,hq,F⟩ ⟨r,s,hs,G⟩
    refine ⟨p*r,q*s, by simpa using And.intro hq hs, ?_⟩
    intro x h
    rw [map_mul, mul_ne_zero_iff] at h
    simp [F x h.1,G x h.2,div_mul_div_comm]
  add_mem' := by
    rintro f g ⟨p,q,hq,F⟩ ⟨r,s,hs,G⟩
    refine ⟨p*s+r*q,q*s, by simpa using And.intro hq hs, ?_⟩
    intro x h
    rw [map_mul, mul_ne_zero_iff] at h
    simp only [Pi.add_apply,F x h.1,G x h.2,map_add,map_mul]
    rw [div_add_div _ _ h.1 h.2]
    ring
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩

private theorem regVar (a : Pt ι K) (j : ι) : (fun x => x j) ∈ regular a :=
  ⟨X j,1,by simp,by simp⟩

private theorem regInv {a : Pt ι K} {f : Pt ι K → K} (h : f ∈ regular a) (nz : f a ≠ 0) :
    (fun x => (f x)⁻¹) ∈ regular a := by
  obtain ⟨p,q,hq,F⟩ := h
  have hp : aeval a p ≠ 0 := by
    intro z
    simp [F a hq,z] at nz
  refine ⟨q*q,p*q,by simpa using And.intro hp hq,?_⟩
  intro x h
  rw [map_mul,mul_ne_zero_iff] at h
  simp only [F x h.2,map_mul,inv_div]
  field_simp [h.1,h.2]

private theorem regOpen {a : Pt ι K} {f : Pt ι K → K} (h : f ∈ regular a) (nz : f a ≠ 0) :
    ∃ p : MvPolynomial ι K, aeval a p ≠ 0 ∧
      ∀ x, aeval x p ≠ 0 → f x ≠ 0 := by
  obtain ⟨p,q,hq,F⟩ := h
  rw [F a hq, div_ne_zero_iff] at nz
  refine ⟨p*q,by simpa using nz,?_⟩
  intro x h
  rw [map_mul,mul_ne_zero_iff] at h
  exact F x h.2 ▸ div_ne_zero h.1 h.2

private def atPt (a x : Pt ι K) : regular a →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : Pt ι K => K) x).comp (regular a).val

private theorem regEval {a : Pt ι K} {v : Pt ι K → κ → K} (h : ∀ i, (fun x => v x i) ∈ regular a)
    (p : MvPolynomial κ K) : (fun x => aeval (v x) p) ∈ regular a := by
  let V (i : κ) : regular a := ⟨_,h i⟩
  have e (x : Pt ι K) : (atPt a x).comp (aeval V) = aeval (v x) := by
    ext i
    simp [V,atPt]
  convert (aeval V p).property using 1
  funext x
  exact (DFunLike.congr_fun (e x) p).symm

private abbrev RegMat {n : ℕ} (a : Pt ι K) (M : Pt ι K → Sq n K) :=
  ∀ i j, (fun x => M x i j) ∈ regular a

section
variable {a : Pt ι K} {M N : Pt ι K → Sq n K}

private def regLift (h : RegMat a M) :
    Sq n (regular a) := fun i j => ⟨_,h i j⟩

private theorem regMul 
    (m : RegMat a M) (l : RegMat a N) : RegMat a (fun x => M x * N x) := by
  intro i j
  convert ((regLift m * regLift l) i j).property using 1
  funext x
  exact ((atPt a x).toRingHom.map_matrix_mul (regLift m) (regLift l) i j).symm

private theorem regDet (m : RegMat a M) :
    (fun x => (M x).det) ∈ regular a := by
  convert (regLift m).det.property using 1
  funext x
  exact ((atPt a x).toRingHom.map_det (regLift m)).symm

private theorem regMatInv (m : RegMat a M)
    (nz : IsUnit (M a).det) : RegMat a (fun x => (M x)⁻¹) := by
  intro i j
  have adj : (fun x => (M x).adjugate i j) ∈ regular a := by
    convert ((regLift m).adjugate i j).property using 1
    funext x
    exact (congrFun (congrFun ((atPt a x).toRingHom.map_adjugate (regLift m)) i) j).symm
  convert (regular a).mul_mem (regInv (regDet m) nz.ne_zero) adj using 1
  funext x
  simp [Matrix.inv_def, Ring.inverse_eq_inv]

private theorem regMixed 
    (m : RegMat a M) (l : RegMat a N) (k : ℕ) : RegMat a (fun x => mixed (M x) (N x) k) := by
  intro i j
  by_cases h : j.val < k <;> simp only [mixed,h,↓reduceIte]
  · exact m i j
  · exact l i j

private theorem regDelta 
    (m : RegMat a M) (l : RegMat a N) : (fun x => oppositeDelta (M x) (N x)) ∈ regular a := by
  convert (oppositeDelta (regLift m) (regLift l)).property using 1
  funext x
  exact (map_oppositeDelta (atPt a x).toRingHom (regLift m) (regLift l)).symm

private theorem regSplit 
    (m : RegMat a M) (l : RegMat a N) (hm : IsUnit (M a).det) (hn : IsUnit (N a).det)
    (good : IsUnit (oppositeDelta (M a)⁻¹ (N a)⁻¹)) :
    RegMat a (fun x => splitFrame (M x) (N x)) := by
  have F := regMatInv m hm
  have G := regMatInv l hn
  apply regMatInv
  · apply regMul F
    intro i j
    have coeff := regMul (regMatInv (regMixed F G j.val) (((oppositeDelta_unit _ _).mp good).2 j)) F
    apply (regular a).sub_mem ((regular a).algebraMap_mem ((1 : Sq n K) i j))
    by_cases h : i < j
    · simpa only [of_apply,h,↓reduceIte,mixedCoeff] using coeff i j
    · simp [of_apply,h]
      exact (regular a).zero_mem
  · rw [adaptedFrame_det]
    exact (M a).isUnit_nonsing_inv_det hm

private theorem regPlucker 
    (m : RegMat a M) (k : ℕ) (p : Perm n) : (fun x => plucker (M x) k p) ∈ regular a := by
  convert (plucker (regLift m) k p).property using 1
  funext x
  exact ((atPt a x).toRingHom.map_det ((regLift m).submatrix (fun i : Prefix n k => p i.val) Subtype.val)).symm

end

private def ratios (p : Perm n) (M : Sq n K) (e : Entry n) :=
  plucker M (e.val.1.val+1) (p * Equiv.swap e.val.1 e.val.2) / plucker M (e.val.1.val+1) p

private theorem ratios_chart (p : Perm n) (x : Entry n → K) : ratios p (flagChart p x) = x := by
  funext e
  simp [ratios,one_swap_plucker _ _ e.property,flagChart_pivot]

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

private theorem plucker_large {M : Sq n K} {k : ℕ} (h : n ≤ k) (p : Perm n)
    (hm : IsUnit M.det) : plucker M k p ≠ 0 := by
  let e : Prefix n k ≃ Fin n := ⟨Subtype.val, fun i => ⟨i,lt_of_lt_of_le i.isLt h⟩,fun _ => rfl,fun _ => rfl⟩
  change ((M.submatrix p id).submatrix e e).det ≠ 0
  rw [det_submatrix_equiv_self, det_permute]
  exact (((Equiv.Perm.sign p).isUnit.map (Int.castRingHom K)).mul hm).ne_zero

private def fstM (t : OrbitVars n → K) : Sq n K := Function.curry (t ∘ Sum.inl)
private def sndM (t : OrbitVars n → K) : Sq n K := Function.curry (t ∘ Sum.inr)
private def frames (w v : Perm n) : Set (OrbitVars n → K) :=
  {t | (IsUnit (fstM t).det ∧ Schubert w (fstM t)) ∧ (IsUnit (sndM t).det ∧ OppSchubert v (sndM t))}

private abbrev Triple (n : ℕ) := OrbitVars n ⊕ FrameVars n
private def leftF (t : Triple n → K) := fstM (t ∘ Sum.inl)
private def middleF (t : Triple n → K) := sndM (t ∘ Sum.inl)
private def rightF (t : Triple n → K) : Sq n K := Function.curry (t ∘ Sum.inr)
private def source (t : Triple n → K) := splitFrame (leftF t) (middleF t)
private def rel (t : Triple n → K) := rightF t * (source t)⁻¹
private def groupF (t : Triple n → K) := splitFrame 1 (rel t)
private def triples (u v w : Perm n) : Set (Triple n → K) :=
  {t | t ∘ Sum.inl ∈ frames w u ∧ IsUnit (rightF t).det ∧ OppSchubert v (rightF t)}

private theorem triples_prime [Infinite K] (u v w : Perm n) :
    (vanishingIdeal K (triples (K := K) u v w)).IsPrime :=
  product_locus_prime _ _ (independent_frames_prime w u) (oppFrameIdeal_prime v)

private theorem unitUpper_det {G : Sq n K} (h : UnitUpper G) : IsUnit G.det := by
  rw [det_of_isUpperTriangular (fun {i j} hij => h.2 i j hij)]
  simp [h.1]

private theorem split_lower_upper {D G : Sq n K} (l : D.IsLowerTriangular) (d : IsUnit D.det)
    (u : UnitUpper G) :
    IsUnit (oppositeDelta (1 : Sq n K)⁻¹ (D*G)⁻¹) ∧ splitFrame 1 (D*G) = G := by
  have du := unitUpper_det u
  have e : (1 : Sq n K)⁻¹ * G⁻¹ = (D*G)⁻¹ * D := by
    simp [Matrix.mul_inv_rev,mul_assoc,Matrix.nonsing_inv_mul _ d]
  have h := (oppositeDelta_iff_common_frame (1 : Sq n K)⁻¹ (D*G)⁻¹).mpr ⟨G⁻¹,G⁻¹,D,G.isUnit_nonsing_inv_det du,
    fun {i j} hij => u.inv.2 i j hij,l,G.isUnit_nonsing_inv_det du,d,by simp,by simpa using e.symm⟩
  have a := adaptedFrame_unique _ _ _ _ h u.inv l e
  refine ⟨h,?_⟩
  rw [splitFrame,a]
  simp [nonsing_inv_nonsing_inv _ du]

private def coords (p : Perm n) (t : Triple n → K) : PairVars n → K :=
  Sum.elim (entries (groupF t)) (ratios p (source t))

private def incTest (p : Perm n) (f : MvPolynomial (PairVars n) K) (t : Triple n → K) :=
  oppositeDelta (leftF t)⁻¹ (middleF t)⁻¹ * oppositeDelta (1 : Sq n K)⁻¹ (rel t)⁻¹ *
    (∏ j : Fin n, plucker (source t) j.val p) * aeval (coords p t) f

private theorem incRegular {a : Triple n → K} {u v w p : Perm n} {f : MvPolynomial (PairVars n) K}
    (ht : a ∈ triples u v w) (g : IsUnit (oppositeDelta (leftF a)⁻¹ (middleF a)⁻¹))
    (h : IsUnit (oppositeDelta (1 : Sq n K)⁻¹ (rel a)⁻¹)) (piv : ∀ k, plucker (source a) k p ≠ 0) :
    incTest p f ∈ regular a := by
  have F : RegMat a leftF := fun i j => regVar a (Sum.inl (Sum.inl (i,j)))
  have G : RegMat a middleF := fun i j => regVar a (Sum.inl (Sum.inr (i,j)))
  have T : RegMat a rightF := fun i j => regVar a (Sum.inr (i,j))
  have J : RegMat a source := regSplit F G ht.1.1.1 ht.1.2.1 g
  have d := (splitFrame_coordinates ht.1.1.1 ht.1.2.1 ht.1.1.2 ht.1.2.2 g).1
  have B : RegMat a rel := regMul T (regMatInv J d)
  have bd : IsUnit (rel a).det := by rw [rel,det_mul]; exact ht.2.1.mul ((source a).isUnit_nonsing_inv_det d)
  have O : RegMat a (fun _ => (1 : Sq n K)) := fun i j => (regular a).algebraMap_mem _
  have od : IsUnit (1 : Sq n K).det := by simp
  have U : RegMat a groupF := regSplit O B od bd h
  apply (regular a).mul_mem
  · apply (regular a).mul_mem
    · exact (regular a).mul_mem (regDelta (regMatInv F ht.1.1.1) (regMatInv G ht.1.2.1))
        (regDelta (regMatInv O od) (regMatInv B bd))
    · have hp := (regular a).prod_mem (t := Finset.univ) (f := fun (j : Fin n) x => plucker (source x) j.val p)
        (fun j _ => regPlucker J j.val p)
      convert hp using 1
      funext x
      rw [Finset.prod_apply]
  · apply regEval _ f
    rintro (e|e)
    · exact U e.val.1 e.val.2
    · simp only [coords,Sum.elim_inr,ratios,div_eq_mul_inv]
      exact (regular a).mul_mem (regPlucker J _ _) (regInv (regPlucker J _ _) (piv _))

private theorem group_sound {t : Triple n → K} {u v w : Perm n} (ht : t ∈ triples u v w)
    (g : IsUnit (oppositeDelta (leftF t)⁻¹ (middleF t)⁻¹))
    (h : IsUnit (oppositeDelta (1 : Sq n K)⁻¹ (rel t)⁻¹)) :
    incidencePoint u v w (groupF t) (source t) := by
  obtain ⟨d,r,_⟩ := splitFrame_coordinates ht.1.1.1 ht.1.2.1 ht.1.1.2 ht.1.2.2 g
  let L := lowerChange (1 : Sq n K)⁻¹ (rel t)⁻¹
  have a := adaptedFrame_eq_lower _ _ h
  have dl : IsUnit L.det := (opposite_straightening _ _ h).2.2.2.1
  let := invertibleOfIsUnitDet L dl
  have b : groupF t = L⁻¹ * rel t := by
    have bd : IsUnit (rel t).det := by rw [rel,det_mul]; exact ht.2.1.mul ((source t).isUnit_nonsing_inv_det d)
    simp only [groupF,splitFrame,a,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ bd,L]
  have gu : UnitUpper (groupF t) := by
    simpa [groupF,splitFrame,adaptedFrame] using (upperChange_shape (1 : Sq n K) (rel t)⁻¹).inv
  have eq : groupF t * source t = L⁻¹ * rightF t := by
    rw [b,rel,mul_assoc,(source t).nonsing_inv_mul_cancel_right (rightF t) d]
  refine ⟨gu,d,r,schubert_mul_upper (fun {i j} hij => gu.2 i j hij) r.1,?_⟩
  rw [eq]
  exact oppSchubert_mul_lower (blockTriangular_inv_of_blockTriangular (lowerChange_shape _ _)) ht.2.2

private theorem incNormal {u v w p : Perm n} {t : Triple n → K} {f : MvPolynomial (PairVars n) K}
    (ht : t ∈ triples u v w) (ne : incTest p f t ≠ 0) :
    ∃ A : Sq n K, A.IsUpperTriangular ∧ IsUnit A.det ∧ source t * A = flagChart p (ratios p (source t)) := by
  obtain ⟨⟨⟨g,b⟩,pivot⟩,_⟩ := (mul_ne_zero_iff.mp ne).imp_left
    (fun h => (mul_ne_zero_iff.mp h).imp_left mul_ne_zero_iff.mp)
  have d := (group_sound ht g.isUnit b.isUnit).2.1
  obtain ⟨x,A,ua,da,eq⟩ := (flagChart_open_iff _ d p).mp (fun k => by
    by_cases h : k < n
    · exact Finset.prod_ne_zero_iff.mp pivot ⟨k,h⟩ (Finset.mem_univ _)
    · exact plucker_large (Nat.le_of_not_gt h) p d)
  have e : x = ratios p (source t) := funext (flagChart_extract _ A p x ua eq)
  exact ⟨A,ua,da,e ▸ eq⟩

private theorem incSound {p u v w : Perm n} {t : Triple n → K} {f : MvPolynomial (PairVars n) K}
    (ht : t ∈ triples u v w) (ne : incTest p f t ≠ 0) :
    incidencePoint u v w (upperMatrix (coords p t ∘ Sum.inl)) (flagChart p (coords p t ∘ Sum.inr)) ∧
      aeval (coords p t) f ≠ 0 := by
  obtain ⟨⟨⟨g,b⟩,pivot⟩,nz⟩ := (mul_ne_zero_iff.mp ne).imp_left
    (fun h => (mul_ne_zero_iff.mp h).imp_left mul_ne_zero_iff.mp)
  have inc := group_sound ht g.isUnit b.isUnit
  obtain ⟨A,ua,da,eq⟩ := incNormal ht ne
  refine ⟨?_,nz⟩
  change incidencePoint u v w (upperMatrix (entries (groupF t))) (flagChart p (ratios p (source t)))
  rw [upperMatrix_entries _ inc.1,← eq]
  exact ⟨inc.1,(det_mul (source t) A) ▸ inc.2.1.mul da,(richardson_mul_upper_iff _ _ ua da u w).mpr inc.2.2.1,
    (mul_assoc (groupF t) (source t) A) ▸ (richardson_mul_upper_iff _ _ ua da v w).mpr inc.2.2.2⟩

private theorem incBasic {p u v w : Perm n} {f : MvPolynomial (PairVars n) K}
    (hf : f ∉ incidenceChartIdeal K p u v w) : ∃ q : MvPolynomial (Triple n) K,
      q ∉ vanishingIdeal K (triples (K := K) u v w) ∧
      ∀ t, aeval t q ≠ 0 → incTest p f t ≠ 0 := by
  classical
  rw [mem_incidenceChartIdeal] at hf
  push Not at hf
  obtain ⟨a,b,inc,nz⟩ := hf
  let G := upperMatrix a
  let Z := flagChart p b
  let t : Triple n → K := Sum.elim (Sum.elim (Function.uncurry Z) (Function.uncurry Z)) (Function.uncurry (G*Z))
  have r : rightF t = G*Z := rfl
  have oneU : UnitUpper (1 : Sq n K) := ⟨by simp,fun _ _ h => Matrix.one_apply_ne' h.ne⟩
  have recon := splitFrame_reconstruct oneU (Matrix.blockTriangular_one (b := OrderDual.toDual))
    (show IsUnit (1 : Sq n K).det by simp) inc.2.1 inc.2.2.1
  simp only [one_mul] at recon
  have d : IsUnit (oppositeDelta (leftF t)⁻¹ (middleF t)⁻¹) := recon.2.2.2.2.1
  have eq : source t = Z := recon.2.2.2.2.2
  have gr := split_lower_upper (D := (1 : Sq n K)) Matrix.blockTriangular_one (by simp) inc.1
  simp only [one_mul] at gr
  have he : rel t = G := by rw [rel,r,eq,Z.mul_nonsing_inv_cancel_right _ inc.2.1]
  have h : IsUnit (oppositeDelta (1 : Sq n K)⁻¹ (rel t)⁻¹) := he ▸ gr.1
  have ge : groupF t = G := by rw [groupF,he]; exact gr.2
  have ht : t ∈ triples u v w := ⟨⟨⟨inc.2.1,inc.2.2.1.1⟩,⟨inc.2.1,inc.2.2.1.2⟩⟩,
    by rw [r,det_mul]; exact (unitUpper_det inc.1).mul inc.2.1,inc.2.2.2.2⟩
  have piv (k : ℕ) : plucker (source t) k p ≠ 0 := by rw [eq,flagChart_pivot]; exact one_ne_zero
  have coord : coords p t = Sum.elim a b := by
    funext j
    cases j with
    | inl e => simp [coords,ge,G,entries,upperMatrix,e.property]
    | inr e => simp [coords,eq,Z,ratios_chart]
  have ne : incTest p f t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero d.ne_zero h.ne_zero)
    (Finset.prod_ne_zero_iff.mpr (fun j _ => piv j.val))) (coord ▸ nz)
  obtain ⟨q,hq,H⟩ := regOpen (incRegular ht d h piv) ne
  exact ⟨q,fun mem => hq (mem t ht),H⟩

private theorem incJointOpen [Infinite K] {p b u v w : Perm n} {f g : MvPolynomial (PairVars n) K}
    (hf : f ∉ incidenceChartIdeal K p u v w) (hg : g ∉ incidenceChartIdeal K b u v w) :
    ∃ t ∈ triples (K := K) u v w, incTest p f t ≠ 0 ∧ incTest b g t ≠ 0 := by
  classical
  obtain ⟨a,ha,A⟩ := incBasic hf
  obtain ⟨c,hc,C⟩ := incBasic hg
  by_contra! contra
  exact ((triples_prime (K := K) u v w).mem_or_mem (x := a) (y := c) (by
    intro t ht
    rw [map_mul]
    by_contra ne
    obtain ⟨m,l⟩ := mul_ne_zero_iff.mp ne
    exact C t l (contra t ht (A t m)))).elim ha hc

theorem incidenceChartIdeal_prime [Infinite K] {p u v w : Perm n}
    (meeting : incidenceChartIdeal K p u v w ≠ ⊤) : (incidenceChartIdeal K p u v w).IsPrime := by
  classical
  refine ⟨meeting,?_⟩
  intro f g h
  by_contra! contra
  obtain ⟨t,ht,F,G⟩ := incJointOpen contra.1 contra.2
  obtain ⟨point,nf⟩ := incSound ht F
  exact (mul_ne_zero nf (incSound ht G).2) ((map_mul _ _ _).symm.trans (h _ point))

private theorem prefix_full (p q : Perm n) {k : ℕ} (h : n ≤ k) (r : ℕ) :
    prefixRank p k r = prefixRank q k r := by
  have b (i : Fin n) : i.val < k := lt_of_lt_of_le i.isLt h
  simp only [prefixRank,b,true_and]
  exact (Equiv.sum_comp p (fun i : Fin n => if i.val < r then (1:ℤ) else 0)).trans
    (Equiv.sum_comp q (fun i : Fin n => if i.val < r then (1:ℤ) else 0)).symm

private theorem minor_eq {k : ℕ} (h : k ≤ n) (M : Sq n K) (q : Perm n) :
    pluckerMinor M h (fun i => q (Fin.castLE h i)) = plucker M k q := by
  let e : Fin k ≃ Prefix n k := ⟨fun i => ⟨Fin.castLE h i,i.isLt⟩,
    fun j => ⟨j.val.val,j.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e (M.submatrix (fun j : Prefix n k => q j.val) Subtype.val)

theorem richardson_iff_sweep (u w : Perm n) (M : Sq n K) :
    Richardson u w M ↔ M ∈ richardsonLocus u w := by
  constructor
  · intro hm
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
  · intro hm
    have both (k : ℕ) (q : Perm n) (nz : plucker M k q ≠ 0) (r : ℕ) :
        prefixRank w k r ≤ prefixRank q k r ∧ prefixRank q k r ≤ prefixRank u k r := by
      by_cases h : k ≤ n
      · rw [← minor_eq h] at nz
        simpa only [rowCount_pivot] using And.intro (hm.1 k h _ nz r) (hm.2 k h _ nz r)
      · exact ⟨(prefix_full w q (by omega) r).le,(prefix_full q u (by omega) r).le⟩
    exact ⟨fun k q z r => (both k q z r).1,fun k q z r => (both k q z r).2⟩

theorem mem_image_iff (u v w : Perm n) (G : Sq n ℚ) :
    G ∈ incidenceImage u v w ↔ ∃ Y, incidencePoint u v w G Y := by
  constructor
  · rintro ⟨g,Y,d,a,b⟩
    exact ⟨Y,g,d.isUnit,(richardson_iff_sweep _ _ _).mpr a,(richardson_iff_sweep _ _ _).mpr b⟩
  · rintro ⟨Y,g,d,a,b⟩
    exact ⟨g,Y,d.ne_zero,(richardson_iff_sweep _ _ _).mp a,(richardson_iff_sweep _ _ _).mp b⟩

private theorem map_plucker {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Sq n R) (k : ℕ) (p : Perm n) :
    plucker (f.mapMatrix M) k p = f (plucker M k p) :=
  (f.map_det (M.submatrix (fun j : Prefix n k => p j.val) Subtype.val)).symm

private theorem rich_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Sq n R} {v w : Perm n} (h : Richardson v w M) :
    Richardson v w (f.mapMatrix M) := by
  have ne (k : ℕ) (p : Perm n) (nz : plucker (f.mapMatrix M) k p ≠ 0) : plucker M k p ≠ 0 := by
    intro z
    exact nz (by rw [map_plucker,z,map_zero])
  exact ⟨fun k p hn => h.1 k p (ne k p hn),fun k p hn => h.2 k p (ne k p hn)⟩

private theorem rich_reflect {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (inj : Function.Injective f)
    {M : Sq n R} {v w : Perm n} (h : Richardson v w (f.mapMatrix M)) : Richardson v w M := by
  have ne (k : ℕ) (p : Perm n) (nz : plucker M k p ≠ 0) : plucker (f.mapMatrix M) k p ≠ 0 := by
    rw [map_plucker]
    exact (map_ne_zero_iff f inj).mpr nz
  exact ⟨fun k p hn => h.1 k p (ne k p hn),fun k p hn => h.2 k p (ne k p hn)⟩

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

private theorem upperGood {R : Type} [CommRing R] (a : Entry n → R) :
    UnitUpper (upperMatrix a) := ⟨by simp [upperMatrix],
      fun _ _ h => by simp [upperMatrix,h.asymm,h.ne']⟩

theorem incidence_specialize {d : ℕ} {u v w p : Perm n} {c : PairVars n → ChartField d}
    (generic : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr))) :
    incidenceChartIdeal ℚ p u v w ≤ RingHom.ker (aeval (R := ℚ) c).toRingHom := by
  let ψ := aeval (R := ℚ) c
  let V (j : PairVars n) := ψ.rangeRestrict (X j)
  let G := upperMatrix (V ∘ Sum.inl)
  let Y := flagChart p (V ∘ Sum.inr)
  let inc := ψ.range.val.toRingHom
  have vc (j : PairVars n) : inc (V j) = c j := by simp [inc,V,ψ]
  have ge : inc.mapMatrix G = upperMatrix (c ∘ Sum.inl) := by
    dsimp only [G]; rw [mapUpper]; congr 1; funext j; exact vc _
  have ye : inc.mapMatrix Y = flagChart p (c ∘ Sum.inr) := by
    dsimp only [Y]; rw [mapChart]; congr 1; funext j; exact vc _
  have sr : Richardson u w Y := rich_reflect inc Subtype.val_injective (ye ▸ generic.2.2.1)
  have tr : Richardson v w (G*Y) := rich_reflect inc Subtype.val_injective (by
    rw [map_mul,ge,ye]; exact generic.2.2.2)
  intro f hf
  change ψ f = 0
  by_contra nf
  obtain ⟨η,nz⟩ := range_point_avoiding ψ f nf
  let b := η ∘ V
  have point : incidencePoint u v w (upperMatrix (b ∘ Sum.inl)) (flagChart p (b ∘ Sum.inr)) := by
    refine ⟨upperGood _,flagChart_det _ _,?_,?_⟩
    · exact (mapChart η.toRingHom p _ ▸ rich_map η.toRingHom sr)
    · have h := rich_map η.toRingHom tr
      rwa [map_mul,mapUpper,mapChart] at h
  have comp : η.comp ψ.rangeRestrict = aeval b := by ext j; simp [b,V]
  exact nz ((DFunLike.congr_fun comp f).trans (hf b point))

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

private theorem genericData {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    ∃ b : Entry n → ChartField (chartDim u v w),
      incidencePoint u v w (transporter u v w) (flagChart w b) ∧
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
      (U.nonsing_inv_mul_cancel_right (V*H) (unitUpper_det unit))
    exact (Matrix.submatrix_mul_equiv (V*H*U⁻¹) U id (Equiv.refl _) w).trans eq
  have hU : UnitUpper (H.submatrix w w) := by
    refine ⟨fun i => (stabilizerChart_unitUpper d w B.2).1 _,?_⟩
    intro i j h
    change stabilizerChart d w B.2 (w i) (w j) = 0
    rw [StabilizerDiag.stabilizer_all_entries]
    simp [StabilizerDiag.mem_freePairs,w.injective.ne h.ne',h.asymm]
  have can := canonical hv d 0 bv
  refine ⟨b,⟨transporter_unitUpper hu hv,flagChart_det _ _,yb ▸ genericFlag hu d A.2 bu,?_⟩,
    _,H.submatrix w w,can,fun {i j} hij => hU.2 i j hij,unitUpper_det hU,?_⟩
  · rw [← yb,z]
    exact (richardson_mul_upper_iff _ _ (fun {i j} hij => hU.2 i j hij) (unitUpper_det hU) v w).mpr
      (genericFlag hv d 0 bv)
  · rw [← yb,z]; exact congrArg (fun M => M * H.submatrix w w) can

private theorem same_source (p u w : Perm n) :
    (incidenceChartIdeal K p u u w).comap (rename Sum.inr).toRingHom = chartIdeal K p u w := by
  ext f
  change rename Sum.inr f ∈ incidenceChartIdeal K p u u w ↔ _
  rw [mem_incidenceChartIdeal]
  constructor
  · intro h x hx
    let a : Entry n → K := fun _ => 0
    have e : upperMatrix a = 1 := by ext i j; simp [a,upperMatrix,one_apply]; exact fun h => h.ne
    have z := h a x ⟨upperGood _,flagChart_det _ _,hx,by rw [e,one_mul]; exact hx⟩
    rw [MvPolynomial.aeval_rename] at z
    exact z
  · intro h x y pt
    rw [MvPolynomial.aeval_rename]
    exact h y pt.2.2.1

theorem chartIdeal_prime [Infinite K] {p v w : Perm n} (vp : Bruhat v p) (pw : Bruhat p w) :
    (chartIdeal K p v w).IsPrime := by
  have h := same_source (K := K) p v w
  have meet : incidenceChartIdeal K p v v w ≠ ⊤ := by
    intro ht
    rw [ht,Ideal.comap_top] at h
    exact (chartIdeal_eq_top_iff _ _ _).mp h.symm ⟨vp,pw⟩
  rw [← h]
  exact (incidenceChartIdeal_prime meet).comap _

private theorem chartUpper (w : Perm n) (x : Entry n → K) (h : Schubert w (flagChart w x)) :
    UnitUpper ((flagChart w x).submatrix id w.symm) := by
  constructor
  · intro i
    simp [flagChart]
  · intro i j hij
    change flagChart w x i (w.symm j) = 0
    by_cases e : w.symm j < w.symm i
    · have z := (schubert_pivot_iff w x).mp h ⟨(_, _),e⟩ (by simpa using hij)
      simp [flagChart,e,z]
    · simp [flagChart,e,hij.ne']

private theorem projection_dense [Infinite K] {u v w p : Perm n} (uw : Bruhat u w) (vw : Bruhat v w)
    {f : MvPolynomial (Entry n) K} (nf : f ∉ chartIdeal K p u w) :
    rename Sum.inr f ∉ incidenceChartIdeal K p u v w := by
  have hw : (1 : MvPolynomial (Entry n) K) ∉ chartIdeal K w u w := by
    intro h
    exact (chartIdeal_eq_top_iff _ _ _).mp ((Ideal.eq_top_iff_one _).mpr h) ⟨uw,Bruhat.refl _⟩
  rw [← same_source p u w] at nf
  have mp : rename Sum.inr f ∉ incidenceChartIdeal K p u u w := nf
  have mw : (1 : MvPolynomial (PairVars n) K) ∉ incidenceChartIdeal K w u u w := by
    rw [← same_source w u w] at hw
    simpa [Ideal.mem_comap] using hw
  obtain ⟨t,ht,F,W⟩ := incJointOpen mp mw
  obtain ⟨A,ua,da,ea⟩ := incNormal ht F
  obtain ⟨B,ub,db,eb⟩ := incNormal ht W
  let L := (flagChart w (ratios w (source t))).submatrix id w.symm
  have ul : UnitUpper L := chartUpper _ _ (incSound ht W).1.2.2.1.1
  let P := flagChart w (fun _ => (0:K))
  have lp : L * P = flagChart w (ratios w (source t)) := by
    have ep : P = permMat w := by
      ext i j
      simp only [P,flagChart,permMat]
      split_ifs <;> simp_all [Equiv.symm_apply_eq]
    rw [ep]
    ext i j
    simp [L,mul_apply,permMat]
  have target : Richardson v w (L⁻¹ * source t) := by
    apply (richardson_mul_upper_iff _ B ub db v w).mp
    rw [mul_assoc,eb,← lp,L.nonsing_inv_mul_cancel_left P (unitUpper_det ul)]
    exact (fixed_richardson w v w).mpr ⟨vw,Bruhat.refl _⟩
  intro mem
  have e : L⁻¹ * flagChart p (ratios p (source t)) = (L⁻¹ * source t) * A := by rw [← ea,mul_assoc]
  have pt : incidencePoint u v w L⁻¹ (flagChart p (ratios p (source t))) := ⟨ul.inv,flagChart_det _ _,
    (incSound ht F).1.2.2.1,e ▸ (richardson_mul_upper_iff _ _ ua da _ _).mpr target⟩
  have z := (mem_incidenceChartIdeal _ _ _ _ _).mp mem (entries L⁻¹) _ (by
    rw [upperMatrix_entries _ ul.inv]; exact pt)
  rw [MvPolynomial.aeval_rename] at z
  have nonzero := (incSound ht F).2
  rw [MvPolynomial.aeval_rename] at nonzero
  exact nonzero z

theorem source_projection_ideal [Infinite K] {u v w p : Perm n} (uw : Bruhat u w) (vw : Bruhat v w) :
    (incidenceChartIdeal K p u v w).comap (rename Sum.inr).toRingHom = chartIdeal K p u w := by
  ext f
  change rename Sum.inr f ∈ incidenceChartIdeal K p u v w ↔ _
  constructor
  · exact fun h => of_not_not fun hn => projection_dense uw vw hn h
  · intro h
    rw [mem_incidenceChartIdeal]
    intro x y inc
    rw [MvPolynomial.aeval_rename]
    exact h y inc.2.2.1

private theorem source_chart_witness {G Y : Sq n K} {u v w : Perm n} (inc : incidencePoint u v w G Y) :
    ∃ p x, incidencePoint u v w G (flagChart p x) := by
  obtain ⟨p,x,A,ua,da,eq,_⟩ := exists_pivot_chart 1 Y inc.2.1
  refine ⟨p,x,inc.1,flagChart_det _ _,eq ▸ (richardson_mul_upper_iff _ _ ua da _ _).mpr inc.2.2.1,?_⟩
  rw [← eq,← mul_assoc]
  exact (richardson_mul_upper_iff _ _ ua da _ _).mpr inc.2.2.2

theorem image_chart_ideal [Infinite K] {u v w p : Perm n} (meeting : incidenceChartIdeal K p u v w ≠ ⊤) :
    (incidenceChartIdeal K p u v w).comap (rename Sum.inl).toRingHom = incidenceImageIdeal K u v w := by
  ext f
  change rename Sum.inl f ∈ incidenceChartIdeal K p u v w ↔ _
  rw [mem_incidenceImageIdeal]
  constructor
  · intro h G Y ug dy a b
    classical
    by_contra nz
    obtain ⟨q,x,pt⟩ := source_chart_witness (show incidencePoint u v w G Y from ⟨ug,dy,a,b⟩)
    have nf : rename Sum.inl f ∉ incidenceChartIdeal K q u v w := by
      intro z
      have e := (mem_incidenceChartIdeal _ _ _ _ _).mp z (entries G) x (by
        rw [upperMatrix_entries _ ug]; exact pt)
      rw [MvPolynomial.aeval_rename] at e
      exact nz e
    obtain ⟨t,ht,F,P⟩ := incJointOpen nf (show (1 : MvPolynomial (PairVars n) K) ∉ incidenceChartIdeal K p u v w
      from fun he => meeting ((Ideal.eq_top_iff_one _).mpr he))
    have z := h (coords p t) (incSound ht P).1
    have ne := (incSound ht F).2
    rw [MvPolynomial.aeval_rename] at ne z
    exact ne z
  · intro h
    rw [mem_incidenceChartIdeal]
    intro a b pt
    rw [MvPolynomial.aeval_rename]
    have z := h _ _ pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
    have eq : entries (upperMatrix a) = a := funext (fun j => by simp [entries,upperMatrix,j.2])
    rw [eq] at z
    exact z

private theorem chartLower {p : Perm n} {x : Entry n → K} (h : OppSchubert p (flagChart p x))
    {i j : Fin n} (lt : i < p j) : flagChart p x i j = 0 := by
  by_cases a : j < p.symm i
  · have z := (oppSchubert_pivot_iff p x).mp h ⟨(j,p.symm i),a⟩ (by simpa using lt)
    simp [flagChart,a,z]
  · have ne : p.symm i ≠ j := by simpa [Equiv.symm_apply_eq] using lt.ne
    simp [flagChart,a,ne]

private theorem root_move {p w : Perm n} {a b : Fin n} (adj : b.val = a.val+1)
    {x : Entry n → K} (hx : Richardson p w (flagChart p x))
    (nz : flagChart p x b (p.symm a) ≠ 0) :
    let c := -(flagChart p x b (p.symm a))⁻¹
    Richardson (Equiv.swap a b * p) w (transvection a b c * flagChart p x) := by
  let Y := flagChart p x
  let c := -(Y b (p.symm a))⁻¹
  have ab : a < b := show a.val < b.val by omega
  refine ⟨schubert_mul_upper (fun {i j} hij => by
    change transvection a b c i j = 0
    have ji : j < i := hij
    have off : ¬ (a = i ∧ b = j) := by rintro ⟨rfl,rfl⟩; exact ab.asymm ji
    simp [transvection,ji.ne',off]) hx.1,?_⟩
  apply oppSchubert_of_column_support
  intro i j
  contrapose!
  intro lt
  change i < Equiv.swap a b (p j) at lt
  by_cases e : p j = a
  · rw [e,Equiv.swap_apply_left] at lt
    by_cases ia : i = a
    · subst i
      have ja : j = p.symm a := by rw [← e]; simp
      subst j
      simp only [transvection_mul_apply_same]
      have diag : Y a (p.symm a) = 1 := by simp [Y,flagChart]
      change Y a (p.symm a) + c * Y b (p.symm a) = 0
      rw [diag]
      simp [c,show Y b (p.symm a) ≠ 0 from nz]
    · rw [transvection_mul_apply_of_ne _ _ _ _ ia]
      apply chartLower hx.2
      rw [e]
      have ne : i.val ≠ a.val := fun h => ia (Fin.ext h)
      change i.val < b.val at lt
      change i.val < a.val
      omega
  · by_cases s : p j = b
    · rw [s,Equiv.swap_apply_right] at lt
      rw [transvection_mul_apply_of_ne _ _ _ _ lt.ne]
      exact chartLower hx.2 (s ▸ lt.trans ab)
    · rw [Equiv.swap_apply_of_ne_of_ne e s] at lt
      by_cases ia : i = a
      · subst i
        have bj : b < p j := by
          have ne : (p j).val ≠ b.val := fun he => s (Fin.ext he)
          change a.val < (p j).val at lt
          change b.val < (p j).val
          omega
        simp [chartLower hx.2 lt,chartLower hx.2 bj]
      · rw [transvection_mul_apply_of_ne _ _ _ _ ia]
        exact chartLower hx.2 lt

private theorem root_visible {p w : Perm n} {a b : Fin n} (h : p.symm a < p.symm b)
    (lo : Bruhat p w) (hi : Bruhat (Equiv.swap a b * p) w) (up : Bruhat p (Equiv.swap a b * p)) :
    X (R := K) (⟨(p.symm a,p.symm b),h⟩ : Entry n) ∉ chartIdeal K p p w := by
  classical
  let e : Entry n := ⟨(p.symm a,p.symm b),h⟩
  let x (j : Entry n) : K := if j = e then 1 else 0
  have eq : flagChart p x = rootLine p (p.symm a) (p.symm b) 1 := by
    ext i j
    obtain ⟨r,rfl⟩ := p.surjective i
    rw [rootLine_eq_matrix]
    simp only [flagChart,Equiv.symm_apply_apply,transvection,submatrix_apply,Matrix.add_apply,
      one_apply,Matrix.single_apply,id_eq,x,e,Subtype.ext_iff,Prod.mk.injEq]
    split_ifs <;> grind
  have swap : p * Equiv.swap (p.symm a) (p.symm b) = Equiv.swap a b * p := by
    exact (Equiv.swap_mul_eq_mul_swap p a b).symm
  have rich : Richardson p w (flagChart p x) := by
    rw [eq,richardson_iff_sweep]
    exact ⟨rootLine_mem_schubert lo (swap ▸ hi) _,rootLine_mem_opposite (Bruhat.refl _) (swap ▸ up) _⟩
  intro z
  have hz := z x rich
  simp [x,e] at hz

theorem descentIncidenceDense_proved {u v w : Perm n} (i : Fin (n-1)) (hu : Bruhat u w) (hv : Bruhat v w)
    (desc : inversionLength (adjSwap i * u) + 1 = inversionLength u) : descentIncidenceDense u v w i := by
  classical
  let p := adjSwap i * u
  let a := (adjacentPositions i).1
  let b := (adjacentPositions i).2
  have ab : a < b := Nat.lt_succ_self i.val
  have pu : Bruhat p u := .single (leftCover.toBruhatCover (show leftCover p u from ⟨i,by simp [p],desc.symm⟩))
  have sp : Equiv.swap a b * p = u := adjSwap_mul_cancel i u
  have ord : p.symm a < p.symm b := by
    rcases left_adjSwap_cases i p with up|down
    · exact up.1
    · have z := down.2
      change inversionLength (Equiv.swap a b * p) + 1 = inversionLength p at z
      rw [sp] at z
      change inversionLength p + 1 = inversionLength u at desc
      omega
  let e : Entry n := ⟨(p.symm a,p.symm b),ord⟩
  have op := projection_dense (K := ℚ) (pu.trans hu) hv (root_visible (K := ℚ) ord (pu.trans hu) (sp ▸ hu) (sp ▸ pu))
  intro f claim G g
  by_contra nf
  obtain ⟨Y,inc⟩ := (mem_image_iff _ _ _ _).mp g
  obtain ⟨q,x,pt⟩ := source_chart_witness inc
  have nh : rename Sum.inl f ∉ incidenceChartIdeal ℚ q p v w := by
    intro z
    have he := (mem_incidenceChartIdeal _ _ _ _ _).mp z (entries G) x (by
      rw [upperMatrix_entries _ inc.1]; exact pt)
    rw [MvPolynomial.aeval_rename] at he
    exact nf he
  obtain ⟨t,ht,F,O⟩ := incJointOpen nh op
  have io := (incSound ht O).1
  change incidencePoint p v w (upperMatrix (entries (groupF t))) (flagChart p (ratios p (source t))) at io
  let G' := groupF t
  let Y' := flagChart p (ratios p (source t))
  have ug : UnitUpper G' := by
    have left := (mul_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul O)))
    exact (group_sound ht left.1.isUnit left.2.isUnit).1
  rw [upperMatrix_entries _ ug] at io
  have vis := (incSound ht O).2
  rw [MvPolynomial.aeval_rename,MvPolynomial.aeval_X] at vis
  have nz : Y' b (p.symm a) ≠ 0 := by
    simpa [Y',flagChart,ord] using (show ratios p (source t) e ≠ 0 from vis)
  let c := -(Y' b (p.symm a))⁻¹
  have move := root_move (a := a) (b := b) rfl io.2.2.1 nz
  dsimp only at move
  rw [sp] at move
  have g' : G' ∈ incidenceImage p v w := (mem_image_iff _ _ _ _).mpr ⟨Y',io⟩
  have liftable : G' * transvection a b (-c) ∈ incidenceImage u v w := by
    apply (mem_image_iff _ _ _ _).mpr
    refine ⟨transvection a b c * Y',ug.transvection ab _,?_,move,?_⟩
    · simpa [det_mul,ab.ne] using io.2.1
    · simpa [mul_assoc,← mul_assoc (transvection a b (-c)),
        transvection_mul_transvection_same _ _ ab.ne] using io.2.2.2
  have nonzero := (incSound ht F).2
  rw [MvPolynomial.aeval_rename] at nonzero
  exact nonzero (claim G' g' ⟨-c,liftable⟩)

private abbrev Over (E : Subfield K) (M : Sq n K) := ∀ i j, M i j ∈ E

private theorem overMul {E : Subfield K} {M N : Sq n K} (h : Over E M) (l : Over E N) : Over E (M*N) :=
  fun i j => by rw [mul_apply]; exact E.sum_mem fun t _ => E.mul_mem (h i t) (l t j)

private theorem overInv {E : Subfield K} {M : Sq n K} (h : Over E M) : Over E M⁻¹ := by
  let B : Sq n E := fun i j => ⟨_,h i j⟩
  have eq : E.subtype.mapMatrix B = M := rfl
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply E.mul_mem (E.inv_mem (show M.det ∈ E from (eq ▸ E.subtype.map_det B) ▸ B.det.property))
  exact (congrFun (congrFun (E.subtype.map_adjugate B) i) j) ▸ (B.adjugate i j).property

private theorem overSplit {E : Subfield K} {M N : Sq n K} (m : Over E M) (l : Over E N) :
    Over E (splitFrame M N) := by
  apply overInv
  apply overMul (overInv m)
  intro i j
  apply E.sub_mem
  · simp [one_apply]; split <;> simp
  · by_cases hi : i < j
    · simp only [of_apply,hi,↓reduceIte,mixedCoeff]
      apply overMul _ (overInv m)
      apply overInv
      intro r s
      by_cases h : s.val < j.val <;> simp only [mixed,h,↓reduceIte]
      · exact overInv m r s
      · exact overInv l r s
    · simp [hi]

private theorem overRatios {E : Subfield K} {M : Sq n K} (h : Over E M) (p : Perm n) (e : Entry n) :
    ratios p M e ∈ E := by
  have minor (q : Perm n) (k : ℕ) : plucker M k q ∈ E := by
    let B : Sq n E := fun i j => ⟨_,h i j⟩
    exact (map_plucker E.subtype B k q) ▸ (plucker B k q).property
  exact E.div_mem (minor _ _) (minor _ _)

private abbrev Tri (n : ℕ) := Fin n ⊕ Entry n

private def upperGen {F : Type} [Zero F] (t : Tri n → F) : Sq n F :=
  fun i j => if h : i < j then t (.inr ⟨(i,j),h⟩) else if i = j then t (.inl i) else 0

private theorem upperGen_tri {F : Type} [CommRing F] (t : Tri n → F) : (upperGen t).IsUpperTriangular := by
  intro i j h
  have h' : j < i := h
  simp [upperGen,h'.asymm,h'.ne']

private def triCoords (M : Sq n K) : Tri n → K := Sum.elim (fun i => M i i) (entries M)

private theorem triOver {E : Subfield K} {A : Sq n K} (u : A.IsUpperTriangular)
    (h : ∀ i, triCoords A i ∈ E) : Over E A := by
  intro i j
  rcases lt_trichotomy i j with l|l|l
  · exact h (.inr ⟨(i,j),l⟩)
  · subst j; exact h (.inl i)
  · rw [u l]; exact E.zero_mem

private def smallFrame (M : Sq n K) (d : ℕ) : Prop :=
  ∃ S : Finset K, S.card ≤ d ∧ ∀ E : Subfield K, (↑S : Set K) ⊆ E → Over E M

private theorem ordinary_budget {M : Sq n K} {w : Perm n} (d : IsUnit M.det) (s : Schubert w M) :
    smallFrame M (Fintype.card (Tri n) + inversionLength w) := by
  classical
  obtain ⟨p,x,A,ua,da,eq,supp⟩ := exists_pivot_chart 1 M d
  have sp (k : ℕ) : plucker M k p ≠ 0 := (flagChart_open_iff M d p).mpr ⟨x,A,ua,da,eq⟩ k
  have pw : Bruhat p w := (bruhat_iff_rankBelow _ _).mpr (fun k r => s k p (sp k) r)
  let vars (j : Tri n ⊕ {e : Entry n // Inversion p e}) : K := j.elim (triCoords A) (fun e => x e.val)
  let S := Finset.univ.image vars
  refine ⟨S,Finset.card_image_le.trans (by simp [Fintype.card_sum,inversion_count,pw.length_le]),?_⟩
  intro E hs
  have allv (j) : vars j ∈ E := hs (Finset.mem_image_of_mem vars (Finset.mem_univ j))
  have a := triOver ua (fun i => allv (.inl i))
  have flag : Over E (flagChart p x) := by
    intro i j
    by_cases h : j < p.symm i
    · let e : Entry n := ⟨(j,p.symm i),h⟩
      by_cases inv : Inversion p e
      · exact (show flagChart p x i j = x e by simp [flagChart,h,e]) ▸ allv (.inr ⟨e,inv⟩)
      · have zero : flagChart p x i j = 0 := by
          by_contra nz
          have le : i ≤ p j := supp i j nz
          have ne : i ≠ p j := fun eq => h.ne (by simp [eq])
          exact inv (by simpa [Inversion,e] using lt_of_le_of_ne le ne)
        rw [zero]; exact E.zero_mem
    · simp only [flagChart,h,↓reduceDIte]
      split <;> simp
  exact (A.mul_nonsing_inv_cancel_right M da) ▸ overMul (eq ▸ flag) (overInv a)

private theorem reversed_length (v : Perm n) : inversionLength (Fin.revPerm * v) =
    Fintype.card (Entry n) - inversionLength v := by
  classical
  rw [← inversion_count,← inversion_count v,← Fintype.card_subtype_compl]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  have h := v.injective.ne e.property.ne
  simp [Inversion,Equiv.Perm.mul_apply,Fin.revPerm,h,le_iff_lt_or_eq]

private theorem opposite_budget {M : Sq n K} {v : Perm n} (d : IsUnit M.det) (s : OppSchubert v M) :
    smallFrame M (Fintype.card (Tri n) + (Fintype.card (Entry n) - inversionLength v)) := by
  have dd : IsUnit (M.submatrix Fin.revPerm id).det := by
    rw [Matrix.det_permute]; exact ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom K)).mul d
  obtain ⟨S,hs,hh⟩ := ordinary_budget dd ((oppSchubert_reversed v M).mp s)
  refine ⟨S,reversed_length v ▸ hs,fun E he i j => ?_⟩
  simpa [Fin.revPerm] using hh E he i.rev j

private theorem coordinate_budget {u v w p : Perm n} {g y : Entry n → K}
    (inc : incidencePoint u v w (upperMatrix g) (flagChart p y))
    {U L D A : Sq n K} (unit : UnitUpper U)
    (l : L.IsLowerTriangular) (d : D.IsLowerTriangular) (a : A.IsUpperTriangular)
    (dl : IsUnit L.det) (dd : IsUnit D.det) (da : IsUnit A.det) :
    ∃ S : Finset K,
      S.card ≤ (Fintype.card (Tri n) + inversionLength w) +
        (Fintype.card (Tri n) + (Fintype.card (Entry n) - inversionLength u)) +
        (Fintype.card (Tri n) + (Fintype.card (Entry n) - inversionLength v)) ∧
      ∀ E : Subfield K, (↑S : Set K) ⊆ E →
        (∀ i, g i ∈ E ∧ y i ∈ E) ∧ Over E U ∧ Over E L ∧ Over E D ∧ Over E A := by
  classical
  let Y := flagChart p y
  let G := upperMatrix g
  let Z := Y*A
  have dy := inc.2.1
  have dz : IsUnit Z.det := by rw [show Z = Y*A from rfl,det_mul]; exact dy.mul da
  have reconstruct := splitFrame_reconstruct unit l dl dz ((richardson_mul_upper_iff _ _ a da u w).mpr inc.2.2.1)
  have gd : IsUnit (G*Z).det := by rw [det_mul]; exact (unitUpper_det inc.1).mul dz
  have tar : Richardson v w (G*Z) := (mul_assoc G Y A) ▸ (richardson_mul_upper_iff _ _ a da v w).mpr inc.2.2.2
  obtain ⟨S,hs,B⟩ := ordinary_budget reconstruct.1 reconstruct.2.2.1
  obtain ⟨T,ht,C⟩ := opposite_budget reconstruct.2.1 reconstruct.2.2.2.1
  obtain ⟨W,hw,F⟩ := opposite_budget (show IsUnit (D*(G*Z)).det by rw [det_mul]; exact dd.mul gd)
    (oppSchubert_mul_lower d tar.2)
  refine ⟨S ∪ T ∪ W,(Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)) hw),?_⟩
  intro E he
  have m := B E (fun j hj => he (by simp [hj]))
  have n' := C E (fun j hj => he (by simp [hj]))
  have t := F E (fun j hj => he (by simp [hj]))
  have z : Over E Z := reconstruct.2.2.2.2.2 ▸ overSplit m n'
  have sep (M : Sq n K) (hm : Over E (M*Z)) : Over E M :=
    (Z.mul_nonsing_inv_cancel_right M dz) ▸ overMul hm (overInv z)
  have dg : Over E (D*G) := sep _ ((mul_assoc D G Z) ▸ t)
  have on : Over E (1 : Sq n K) := by intro i j; simp [one_apply]; split <;> simp
  have ug : UnitUpper G := inc.1
  have gr : Over E G := by rw [← (split_lower_upper d dd ug).2]; exact overSplit on dg
  have eq : Z*A⁻¹ = Y := A.mul_nonsing_inv_cancel_right _ da
  let := invertibleOfIsUnitDet A da
  have ya (i : Entry n) : y i ∈ E :=
    (flagChart_extract Z A⁻¹ p y (blockTriangular_inv_of_blockTriangular a) eq i) ▸ overRatios z p i
  have yo : Over E Y := by
    intro i j
    simp only [Y,flagChart]
    split <;> first | exact ya _ | split <;> simp
  exact ⟨fun i => ⟨by simpa [G,upperMatrix,i.2] using gr i.val.1 i.val.2,ya i⟩,sep _ m,sep _ n',
    (G.mul_nonsing_inv_cancel_right D (unitUpper_det inc.1)) ▸ overMul dg (overInv gr),
    (Y.nonsing_inv_mul_cancel_left A dy) ▸ overMul (overInv yo) z⟩

private theorem fieldPoint {F : Type} [Field F] [Algebra K F] {u v w p : Perm n} {c : PairVars n → F}
    (h : incidenceChartIdeal K p u v w ≤ RingHom.ker (aeval (R := K) c).toRingHom) :
    incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)) := by
  let G := upperMatrix (fun j : Entry n => X (R := K) (Sum.inl j : PairVars n))
  let Y := flagChart p (fun j : Entry n => X (R := K) (Sum.inr j : PairVars n))
  have maps {T : Type} [CommRing T] [Algebra K T] (x : PairVars n → T) :
      (aeval x).toRingHom.mapMatrix G = upperMatrix (x ∘ Sum.inl) ∧
      (aeval x).toRingHom.mapMatrix Y = flagChart p (x ∘ Sum.inr) := by
    constructor
    · dsimp only [G]; rw [mapUpper]; congr 1; funext j; simp
    · dsimp only [Y]; rw [mapChart]; congr 1; funext j; simp
  have liftRank (M : Sq n (MvPolynomial (PairVars n) K)) (b : Perm n)
      (hm : ∀ x : PairVars n → K, incidencePoint u v w (upperMatrix (x ∘ Sum.inl)) (flagChart p (x ∘ Sum.inr)) →
        Richardson b w ((aeval x).toRingHom.mapMatrix M)) :
      Richardson b w ((aeval c).toRingHom.mapMatrix M) := by
    have both (k : ℕ) (q : Perm n) (nz : plucker ((aeval c).toRingHom.mapMatrix M) k q ≠ 0) (r : ℕ) :
        prefixRank w k r ≤ prefixRank q k r ∧ prefixRank q k r ≤ prefixRank b k r := by
      by_contra hn
      apply nz
      rw [map_plucker]
      apply h
      intro x hx
      by_contra ne
      have z : plucker ((aeval x).toRingHom.mapMatrix M) k q ≠ 0 := by rw [map_plucker]; exact ne
      exact hn ⟨(hm x hx).1 k q z r,(hm x hx).2 k q z r⟩
    exact ⟨fun k q z r => (both k q z r).1,fun k q z r => (both k q z r).2⟩
  refine ⟨upperGood _,flagChart_det _ _,(maps c).2 ▸ liftRank Y u (fun x hx => (maps x).2 ▸ hx.2.2.1),?_⟩
  have hh := liftRank (G*Y) v (fun x hx => by rw [map_mul,(maps x).1,(maps x).2]; exact hx.2.2.2)
  rwa [map_mul,(maps c).1,(maps c).2] at hh

private abbrev Aux (n : ℕ) := Entry n ⊕ (Tri n ⊕ (Tri n ⊕ Tri n))

private theorem bounded_field {F : Type} [Field F] [Algebra K F] (s : Finset F)
    (gen : IntermediateField.adjoin K (s : Set F) = ⊤) : Algebra.trdeg K F ≤ s.card := by
  let ψ := aeval (R := K) (fun j : s => (j.val : F))
  have dim := trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  rw [MvPolynomial.trdeg_of_isDomain] at dim
  have d := adjoin_field_dimension (K := K) (s : Set F)
  rw [gen,IntermediateField.topEquiv.trdeg_eq] at d
  rw [d,← Subtype.range_coe (s := (s : Set F)),← MvPolynomial.aeval_range]
  change Algebra.trdeg K ψ.range ≤ _
  simpa only [Cardinal.lift_id,Cardinal.mk_fintype,Fintype.card_coe] using dim

theorem incidenceChart_trdeg_le [Infinite K] {p u v w : Perm n} (meet : incidenceChartIdeal K p u v w ≠ ⊤) :
    Algebra.trdeg K (MvPolynomial (PairVars n) K ⧸ incidenceChartIdeal K p u v w) ≤ chartDim u v w := by
  classical
  let I := incidenceChartIdeal K p u v w
  have : I.IsPrime := incidenceChartIdeal_prime meet
  let A := MvPolynomial (PairVars n) K ⧸ I
  let P := MvPolynomial (Aux n) A
  let F := FractionRing P
  let hA := IsScalarTower.toAlgHom K A F
  let m := hA.comp (Ideal.Quotient.mkₐ K I)
  let c (j : PairVars n) : F := m (X j)
  have he : aeval c = m := by ext j; simp [c]
  have inc := fieldPoint (K := K) (c := c) (u := u) (v := v) (w := w) (p := p) (by
    rw [he]; intro f hf; change hA (Ideal.Quotient.mk I f) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero])
  let t (j : Aux n) : F := algebraMap P F (X j)
  have nt (i) : t i ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (MvPolynomial.X_ne_zero i)
  let U := upperMatrix (fun j => t (.inl j))
  let L := upperGen (fun j => t (.inr (.inl j)))
  let D := upperGen (fun j => t (.inr (.inr (.inl j))))
  let B := upperGen (fun j => t (.inr (.inr (.inr j))))
  have tr (z : Tri n → F) : (upperGen z).transpose.IsLowerTriangular := fun {i j} hij => upperGen_tri z hij
  have du (z : Tri n → F) (nz : ∀ j, z j ≠ 0) : IsUnit (upperGen z).det := by
    rw [det_of_isUpperTriangular (upperGen_tri z)]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun j _ => by simpa [upperGen] using nz (.inl j)))
  obtain ⟨S,hs,hh⟩ := coordinate_budget inc (U := U) (L := L.transpose) (D := D.transpose) (A := B)
    (upperGood _) (tr _) (tr _) (upperGen_tri _) (by rw [det_transpose]; exact du _ (fun j => nt _))
    (by rw [det_transpose]; exact du _ (fun j => nt _)) (du _ (fun j => nt _))
  let E := IntermediateField.adjoin K (S : Set F)
  obtain ⟨cs,us,ls,ds,bs⟩ := hh E.toSubfield (IntermediateField.subset_adjoin K _)
  have inTri (z : Tri n → F) (h : Over E.toSubfield (upperGen z)) (j : Tri n) : z j ∈ E := by
    cases j with
    | inl i => simpa [upperGen] using h i i
    | inr e => simpa [upperGen,e.2] using h e.val.1 e.val.2
  have tv (j : Aux n) : t j ∈ E := by
    rcases j with e|j
    · simpa [U,upperMatrix,e.2] using us e.val.1 e.val.2
    rcases j with j|j
    · exact inTri (fun j => t (.inr (.inl j))) (fun i k => ls k i) j
    rcases j with j|j
    · exact inTri (fun j => t (.inr (.inr (.inl j)))) (fun i k => ds k i) j
    · exact inTri _ bs j
  have coeff (z : A) : hA z ∈ E := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    change m f ∈ E
    induction f using MvPolynomial.induction_on with
    | C k => exact m.commutes k ▸ E.algebraMap_mem k
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul]
      exact E.mul_mem hf (by cases j with | inl i => exact (cs i).1 | inr i => exact (cs i).2)
  have pol (z : P) : algebraMap P F z ∈ E := by
    induction z using MvPolynomial.induction_on with
    | C k => exact (IsScalarTower.algebraMap_apply A P F k) ▸ coeff k
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
    | mul_X f i hf => rw [map_mul]; exact E.mul_mem hf (tv i)
  have gen : E = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective P z
    exact E.div_mem (pol _) (pol _)
  have d := (bounded_field (K := K) S gen).trans (Nat.cast_le.mpr hs)
  rw [fraction_trdeg,← trdeg_add_eq K A,MvPolynomial.trdeg_of_isDomain] at d
  have finite : Algebra.trdeg K A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have dd := Cardinal.toNat_le_toNat d Cardinal.natCast_lt_aleph0
  have card : Fintype.card (Aux n) = Fintype.card (Entry n) + 3 * Fintype.card (Tri n) := by simp [Aux]; omega
  simp only [Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.toNat_add finite Cardinal.natCast_lt_aleph0,
    Cardinal.toNat_natCast,card] at dd
  have iu := inversion_bound u
  have iv := inversion_bound v
  change Algebra.trdeg K A ≤ _
  rw [← Cardinal.cast_toNat_of_lt_aleph0 finite]
  apply Nat.cast_le.mpr
  unfold chartDim
  omega

private theorem overChart {p : Perm n} {y : Entry n → K} {E : Subfield K} (h : ∀ i, y i ∈ E) :
    Over E (flagChart p y) := by
  intro i j
  simp only [flagChart]
  split <;> first | exact h _ | split <;> simp

private theorem generic_joint {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    ∃ b : Entry n → ChartField (chartDim u v w),
      incidencePoint u v w (transporter u v w) (flagChart w b) ∧
      ∀ E : IntermediateField ℚ (ChartField (chartDim u v w)),
        Over E.toSubfield (transporter u v w) → (∀ j, b j ∈ E) → E = ⊤ := by
  obtain ⟨b,inc,x,D,can,tri,det,eq⟩ := genericData hu hv
  refine ⟨b,inc,fun E hg hb => incidence_chart_generates hu hv E ?_ hg⟩
  let := invertibleOfIsUnitDet D det
  have back : (transporter u v w * flagChart w b) * D⁻¹ = flagChart w x := by
    rw [eq,mul_nonsing_inv_cancel_right _ _ det]
  have hx (j) := flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular tri) back j
  have h (j) : x j ∈ E.toSubfield := (hx j) ▸ overRatios (overMul hg (overChart hb)) w j
  intro i j
  obtain ⟨l,rfl⟩ := w.surjective j
  change (targetSection u v w).submatrix id w i l ∈ E
  rw [can]; exact overChart h i l

private theorem sameKernel {ι F : Type} [Field F] [Algebra K F] (I : Ideal (MvPolynomial ι K))
    (ψ : MvPolynomial ι K →ₐ[K] F) (le : I ≤ RingHom.ker ψ.toRingHom) (hp : I.IsPrime) (d : ℕ)
    (bound : Algebra.trdeg K (MvPolynomial ι K ⧸ I) ≤ d) (dim : Algebra.trdeg K ψ.range = d) :
    RingHom.ker ψ.toRingHom = I ∧ Algebra.trdeg K (MvPolynomial ι K ⧸ I) = d := by
  have h := trdeg_le_of_surjective (Ideal.Quotient.factorₐ K le) (Ideal.Quotient.factor_surjective le)
  have e : Algebra.trdeg K (MvPolynomial ι K ⧸ RingHom.ker ψ.toRingHom) = d :=
    (Ideal.quotientKerEquivRange ψ).trdeg_eq.trans dim
  rw [e] at h
  exact ⟨kernel_eq_of_dimension I ψ le d (bound.antisymm h) dim.ge,bound.antisymm h⟩

private theorem generated_trdeg {d : ℕ} (ψ : MvPolynomial ι ℚ →ₐ[ℚ] ChartField d)
    (h : IntermediateField.adjoin ℚ (ψ.range : Set (ChartField d)) = ⊤) : Algebra.trdeg ℚ ψ.range = d := by
  have dim := adjoin_field_dimension (K := ℚ) (ψ.range : Set (ChartField d))
  rw [h,IntermediateField.topEquiv.trdeg_eq,chart_trdeg,Algebra.adjoin_eq] at dim
  exact dim.symm

private theorem fullKernel {u v w p : Perm n} (c : PairVars n → ChartField (chartDim u v w))
    (inc : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart p (c ∘ Sum.inr)))
    (gen : ∀ E : IntermediateField ℚ (ChartField (chartDim u v w)), (∀ j, c j ∈ E) → E = ⊤) :
    RingHom.ker (aeval (R := ℚ) c).toRingHom = incidenceChartIdeal ℚ p u v w ∧
      Algebra.trdeg ℚ (MvPolynomial (PairVars n) ℚ ⧸ incidenceChartIdeal ℚ p u v w) = chartDim u v w := by
  let ψ := aeval (R := ℚ) c
  have le := incidence_specialize inc
  have meet : incidenceChartIdeal ℚ p u v w ≠ ⊤ := by
    intro ht
    rw [ht,top_le_iff] at le
    exact (RingHom.ker_isPrime ψ.toRingHom).ne_top le
  apply sameKernel _ ψ le (incidenceChartIdeal_prime meet) _ (incidenceChart_trdeg_le meet)
  let S : Set (ChartField (chartDim u v w)) := ψ.range
  have full : IntermediateField.adjoin ℚ S = ⊤ := gen _ (fun j =>
    IntermediateField.subset_adjoin ℚ S ⟨X j,by simp [ψ]⟩)
  exact generated_trdeg ψ full

private theorem jointKernel {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    let G := transporter u v w
    ∃ b : Entry n → ChartField (chartDim u v w), incidencePoint u v w G (flagChart w b) ∧
      (∀ E : IntermediateField ℚ _, (∀ i, entries G i ∈ E) → (∀ i, b i ∈ E) → E = ⊤) ∧
      RingHom.ker (aeval (R := ℚ) (Sum.elim (entries G) b)).toRingHom = incidenceChartIdeal ℚ w u v w := by
  obtain ⟨b,inc,gen⟩ := generic_joint hu hv
  let G := transporter u v w
  let a := entries G
  let c := Sum.elim a b
  have ge : upperMatrix a = G := upperMatrix_entries _ inc.1
  have pg : incidencePoint u v w (upperMatrix (c ∘ Sum.inl)) (flagChart w (c ∘ Sum.inr)) := ge ▸ inc
  have grow (E : IntermediateField ℚ (ChartField (chartDim u v w))) (ha : ∀ i, a i ∈ E)
      (hb : ∀ i, b i ∈ E) : E = ⊤ := gen E (by
    intro i j
    rcases lt_trichotomy i j with l|l|l
    · exact ha ⟨(i,j),l⟩
    · subst j; rw [inc.1.1]; exact E.one_mem
    · rw [inc.1.2 _ _ l]; exact E.zero_mem) hb
  have ker := (fullKernel c pg (fun E h => grow E (fun j => h (.inl j)) (fun j => h (.inr j)))).1
  exact ⟨b,inc,grow,ker⟩

theorem incidenceDense_proved {u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) : incidenceDense u v w := by
  obtain ⟨b,_,_,ker⟩ := jointKernel hu hv
  let c := Sum.elim (entries (transporter u v w)) b
  have meet : incidenceChartIdeal ℚ w u v w ≠ ⊤ := ker ▸ (RingHom.ker_isPrime _).ne_top
  intro f
  have iff : f ∈ incidenceImageIdeal ℚ u v w ↔ f ∈ RingHom.ker (chartMap u v w).toRingHom := by
    rw [← image_chart_ideal meet]
    change rename Sum.inl f ∈ incidenceChartIdeal ℚ w u v w ↔ _
    rw [← ker]
    change aeval c (rename Sum.inl f) = 0 ↔ _
    rw [MvPolynomial.aeval_rename]
    rfl
  rw [← iff,mem_incidenceImageIdeal]
  constructor
  · intro h G g
    obtain ⟨Y,pt⟩ := (mem_image_iff _ _ _ _).mp g
    exact h G Y pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
  · intro h G Y g d a b
    exact h G ((mem_image_iff _ _ _ _).mpr ⟨Y,g,d,a,b⟩)

theorem sweepDensity_proved (n : ℕ) : sweepDensity n :=
  ⟨fun _ _ _ => incidenceDense_proved,fun _ _ _ i => descentIncidenceDense_proved i⟩

private theorem evalMinor {F : Type} [Field F] [Algebra K F] (c : PairVars n → F) (p q : Perm n) (k : ℕ) :
    aeval (R := K) c (plucker (flagChart q (fun e => X (Sum.inr e : PairVars n))) k p) =
      plucker (flagChart q (c ∘ Sum.inr)) k p := by
  let f := (aeval (R := K) c).toRingHom
  change f _ = _
  rw [← map_plucker,mapChart]
  congr 2
  funext e
  simp [f]

private theorem overlap_minor [Infinite K] {p q u v w : Perm n} (mp : incidenceChartIdeal K p u v w ≠ ⊤)
    (mq : incidenceChartIdeal K q u v w ≠ ⊤) (k : ℕ) :
    plucker (flagChart q (fun e => X (R := K) (Sum.inr e : PairVars n))) k p ∉
      incidenceChartIdeal K q u v w := by
  obtain ⟨t,ht,P,Q⟩ := incJointOpen (fun h => mp ((Ideal.eq_top_iff_one _).mpr h))
    (fun h => mq ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨A,ua,da,eq⟩ := incNormal ht Q
  obtain ⟨B,ub,db,eb⟩ := incNormal ht P
  have inv := invertibleOfIsUnitDet A da
  have u' := Matrix.BlockTriangular.mul (blockTriangular_inv_of_blockTriangular ua) ub
  have de : IsUnit (A⁻¹*B).det := by rw [det_mul]; exact (A.isUnit_nonsing_inv_det da).mul db
  have tr : flagChart q (ratios q (source t)) * (A⁻¹*B) = flagChart p (ratios p (source t)) := by
    rw [← eq,← mul_assoc,mul_nonsing_inv_cancel_right _ _ da,eb]
  have nz := (flagChart_open_iff _ (flagChart_det q _) p).mpr ⟨_,_,u',de,tr⟩ k
  intro mem
  have hz := mem (coords q t) (incSound ht Q).1
  rw [evalMinor] at hz
  exact nz hz

theorem incidenceChart_trdeg_rat {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w)
    (mp : incidenceChartIdeal ℚ p u v w ≠ ⊤) :
    Algebra.trdeg ℚ (MvPolynomial (PairVars n) ℚ ⧸ incidenceChartIdeal ℚ p u v w) = chartDim u v w := by
  obtain ⟨b,inc,grow,ker⟩ := jointKernel hu hv
  let G := transporter u v w
  let a := entries G
  let c := Sum.elim a b
  have ge : upperMatrix a = G := upperMatrix_entries _ inc.1
  have mw : incidenceChartIdeal ℚ w u v w ≠ ⊤ := ker ▸ (RingHom.ker_isPrime _).ne_top
  have piv (k) : plucker (flagChart w b) k p ≠ 0 := by
    have nz := overlap_minor mp mw k
    rw [← ker] at nz
    change aeval c _ ≠ 0 at nz
    rw [evalMinor] at nz
    exact nz
  obtain ⟨x,A,ua,da,eq⟩ := (flagChart_open_iff _ inc.2.1 p).mp piv
  let c' := Sum.elim a x
  have pt : incidencePoint u v w G (flagChart p x) := ⟨inc.1,flagChart_det _ _,
    eq ▸ (richardson_mul_upper_iff _ _ ua da u w).mpr inc.2.2.1,by
      rw [← eq,← mul_assoc]; exact (richardson_mul_upper_iff _ _ ua da v w).mpr inc.2.2.2⟩
  apply (fullKernel c' (show incidencePoint u v w (upperMatrix (c' ∘ Sum.inl))
    (flagChart p (c' ∘ Sum.inr)) from ge ▸ pt) ?_).2
  intro E h
  apply grow E (fun j => h (.inl j))
  have inv := invertibleOfIsUnitDet A da
  have back : flagChart p x * A⁻¹ = flagChart w b := by rw [← eq,mul_nonsing_inv_cancel_right _ _ da]
  intro j
  have e := flagChart_extract _ _ _ _ (blockTriangular_inv_of_blockTriangular ua) back j
  exact e ▸ overRatios (overChart (E := E.toSubfield) (p := p) (fun j => h (.inr j))) w j

private theorem scalar_dimension {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    (S : Set (ι → K)) (T : Set (ι → F)) (h : ∀ x ∈ S, algebraMap K F ∘ x ∈ T)
    (prime : (vanishingIdeal F T).IsPrime) :
    Algebra.trdeg K (MvPolynomial ι K ⧸ vanishingIdeal K S) ≤
      Algebra.trdeg F (MvPolynomial ι F ⧸ vanishingIdeal F T) := by
  let I := vanishingIdeal F T
  have : I.IsPrime := prime
  let B := MvPolynomial ι F ⧸ I
  let ψ := aeval (R := K) (fun j => Ideal.Quotient.mk I (X j))
  have sub : RingHom.ker ψ.toRingHom ≤ vanishingIdeal K S := by
    intro f hf x hx
    let x' := algebraMap K F ∘ x
    let e := Ideal.Quotient.liftₐ I (aeval x') (fun a ha => ha x' (h x hx))
    have comp : (e.restrictScalars K).comp ψ = (Algebra.ofId K F).comp (aeval x) := by
      ext i
      simp [ψ,e,x']
    apply (FaithfulSMul.algebraMap_injective K F)
    change ((Algebra.ofId K F).comp (aeval x)) f = _
    rw [← comp,AlgHom.comp_apply,show ψ f = 0 from hf,map_zero,map_zero]
  have low := trdeg_le_of_surjective (Ideal.Quotient.factorₐ K sub) (Ideal.Quotient.factor_surjective sub)
  have e : Algebra.trdeg K (MvPolynomial ι K ⧸ RingHom.ker ψ.toRingHom) = Algebra.trdeg K ψ.range :=
    (Ideal.quotientKerEquivRange ψ).trdeg_eq
  have tower := trdeg_add_eq K F (A := B)
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K F),zero_add] at tower
  exact low.trans (e.trans_le ((trdeg_le_of_injective ψ.range.val Subtype.val_injective).trans tower.ge))

private theorem meeting_iff [Infinite K] {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) :
    incidenceChartIdeal K p u v w ≠ ⊤ ↔ Bruhat u p ∧ Bruhat p w := by
  have sub := source_projection_ideal (K := K) (p := p) hu hv
  constructor
  · intro hm
    by_contra hn
    rw [(chartIdeal_eq_top_iff _ _ _).mpr hn] at sub
    apply hm
    apply (Ideal.eq_top_iff_one _).mpr
    have mem : (1 : MvPolynomial (Entry n) K) ∈ (incidenceChartIdeal K p u v w).comap
      (rename Sum.inr).toRingHom := sub ▸ Submodule.mem_top
    simpa [Ideal.mem_comap] using mem
  · intro h ht
    rw [ht,Ideal.comap_top] at sub
    exact (chartIdeal_eq_top_iff _ _ _).mp sub.symm h

theorem incidenceChart_prime_dimension {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {p u v w : Perm n} (hu : Bruhat u w) (hv : Bruhat v w) (mp : incidenceChartIdeal F p u v w ≠ ⊤) :
    (incidenceChartIdeal F p u v w).IsPrime ∧
    Algebra.trdeg F (MvPolynomial (PairVars n) F ⧸ incidenceChartIdeal F p u v w) = chartDim u v w := by
  have rat := incidenceChart_trdeg_rat hu hv ((meeting_iff hu hv).mpr ((meeting_iff hu hv).mp mp))
  refine ⟨incidenceChartIdeal_prime mp,(incidenceChart_trdeg_le mp).antisymm (rat ▸ ?_)⟩
  apply scalar_dimension _ _ _ (incidenceChartIdeal_prime mp)
  intro x hx
  let f := algebraMap ℚ F
  change incidencePoint u v w (upperMatrix _) (flagChart p _)
  refine ⟨upperGood _,flagChart_det _ _,?_,?_⟩
  · exact mapChart f p _ ▸ rich_map f hx.2.2.1
  · have hh := rich_map f hx.2.2.2
    rwa [map_mul,mapUpper,mapChart] at hh

private theorem cylinder {σ τ : Type} [Infinite K] [Fintype σ] (S : Set (τ → K))
    (prime : (vanishingIdeal K S).IsPrime) :
    let J := vanishingIdeal K {x : σ ⊕ τ → K | x ∘ Sum.inr ∈ S}
    Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ J) =
      Algebra.trdeg K (MvPolynomial τ K ⧸ vanishingIdeal K S) + Fintype.card σ := by
  let I := vanishingIdeal K S
  have : I.IsPrime := prime
  let A := MvPolynomial τ K ⧸ I
  have : IsDomain A := Ideal.Quotient.isDomain I
  let m := Ideal.Quotient.mkₐ K I
  let iter := sumAlgEquiv K σ τ
  let ψ := (mapAlgHom (σ := σ) m).comp iter.toAlgHom
  have sur : Function.Surjective ψ := (MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := I))).comp iter.surjective
  let atY (y : τ → K) := (mapAlgHom (σ := σ) (aeval y)).comp iter.toAlgHom
  have cmp (x : σ → K) (y : τ → K) : (aeval x).comp (atY y) = aeval (Sum.elim x y) := by
    ext j
    cases j <;> simp [atY,iter]
  have ker : RingHom.ker ψ.toRingHom = vanishingIdeal K {x : σ ⊕ τ → K | x ∘ Sum.inr ∈ S} := by
    ext f
    have coeff (j) : (ψ f).coeff j = m ((iter f).coeff j) := MvPolynomial.coeff_map _ _ _
    have ev (j y) : (atY y f).coeff j = aeval y ((iter f).coeff j) := MvPolynomial.coeff_map _ _ _
    constructor
    · intro h x hx
      have z (j) : (iter f).coeff j ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
        change m _ = 0
        rw [← coeff,show ψ f = 0 from h,coeff_zero])
      have b : atY (x ∘ Sum.inr) f = 0 := MvPolynomial.ext _ _ (fun j => by
        rw [ev,coeff_zero]; exact z j _ hx)
      have e : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
      rw [← e] at ⊢
      rw [← cmp,AlgHom.comp_apply,b,map_zero]
    · intro h
      change ψ f = 0
      apply MvPolynomial.ext
      intro j
      rw [coeff,coeff_zero]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro y hy
      have b : atY y f = 0 := by
        apply MvPolynomial.funext
        intro x
        change ((aeval x).comp (atY y)) f = _
        rw [cmp]; exact (h (Sum.elim x y) hy).trans (map_zero _).symm
      rw [← ev,b,coeff_zero]
  dsimp only
  rw [← ker]
  have hh : Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ RingHom.ker ψ.toRingHom) =
      Algebra.trdeg K (MvPolynomial σ A) := (Ideal.quotientKerAlgEquivOfSurjective sur).trdeg_eq
  have : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective K A).mpr (algebraMap K A).injective
  rw [hh,← trdeg_add_eq K A (A := MvPolynomial σ A),MvPolynomial.trdeg_of_isDomain]; simp; rfl

private theorem bottomBruhat (w : Perm n) : Bruhat 1 w := by
  obtain ⟨l,hl⟩ := exists_reducedWord w
  exact (bruhat_iff_selectedWord hl 1).mpr ⟨∅,by simp [selectedWord,IsReducedWordFor]⟩

theorem chartIdeal_prime_dimension {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] [Infinite F]
    {p v w : Perm n} (vp : Bruhat v p) (pw : Bruhat p w) :
    (chartIdeal F p v w).IsPrime ∧ Algebra.trdeg F (MvPolynomial (Entry n) F ⧸ chartIdeal F p v w) =
      ((inversionLength w - inversionLength v : ℕ) : Cardinal) := by
  have prime := chartIdeal_prime (K := F) vp pw
  refine ⟨prime,?_⟩
  let S := {y : Entry n → F | Richardson v w (flagChart p y)}
  have eq : incidenceChartIdeal F p v 1 w = vanishingIdeal F {x : PairVars n → F | x ∘ Sum.inr ∈ S} := by
    apply congrArg (vanishingIdeal F)
    ext x
    constructor
    · exact fun h => h.2.2.1
    · intro h
      have src : Richardson v w (flagChart p (x ∘ Sum.inr)) := h
      have ug := upperGood (x ∘ Sum.inl)
      exact ⟨ug,flagChart_det _ _,src,schubert_mul_upper (fun {i j} hij => ug.2 i j hij) src.1,
        fun k q _ r => (bruhat_iff_rankBelow _ _).mp (bottomBruhat q) k r⟩
  have dim := (incidenceChart_prime_dimension (F := F) (p := p) (vp.trans pw) (bottomBruhat w)
    ((meeting_iff (vp.trans pw) (bottomBruhat w)).mpr ⟨vp,pw⟩)).2
  rw [eq,cylinder S prime] at dim
  have fin : Algebra.trdeg F (MvPolynomial (Entry n) F ⧸ chartIdeal F p v w) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  change Algebra.trdeg F (MvPolynomial (Entry n) F ⧸ chartIdeal F p v w) + _ = _ at dim
  have h := congrArg Cardinal.toNat dim
  simp only [Cardinal.toNat_add fin Cardinal.natCast_lt_aleph0,Cardinal.toNat_natCast,chartDim,
    inversionLength_one,add_zero] at h
  rw [← Cardinal.cast_toNat_of_lt_aleph0 fin]
  congr 1
  have z := (vp.trans pw).length_le
  omega


theorem echelon_dense {v w : Perm n} (vw : Bruhat v w) :
    let d := inversionLength w - inversionLength v
    let U := echelon w (chartColumns (d := d) (markedWord v (chartWord w)) 0).1
    let y := fun e : Entry n => U (w e.val.2) (w e.val.1)
    RingHom.ker (aeval (R := ℚ) y).toRingHom = chartIdeal ℚ w v w := by
  let d := inversionLength w - inversionLength v
  let U := echelon w (chartColumns (d := d) (markedWord v (chartWord w)) 0).1
  let y (e : Entry n) := U (w e.val.2) (w e.val.1)
  let ψ := aeval (R := ℚ) y
  have canon : U.submatrix id w = flagChart w y := canonical vw d 0 (by simp [d])
  have rich : Richardson v w (flagChart w y) := canon ▸ genericFlag vw d 0 (by simp [d])
  let a := entries (1 : Sq n (ChartField d))
  let c := Sum.elim a y
  have oneU : UnitUpper (1 : Sq n (ChartField d)) := ⟨by simp,fun _ _ h => Matrix.one_apply_ne' h.ne⟩
  have sq := incidence_specialize (u := v) (v := v) (w := w) (p := w) (c := c) (by
    change incidencePoint v v w (upperMatrix a) (flagChart w y)
    rw [upperMatrix_entries _ oneU]
    exact ⟨oneU,flagChart_det _ _,rich,by simpa using rich⟩)
  have incl : chartIdeal ℚ w v w ≤ RingHom.ker ψ.toRingHom := by
    intro f hf
    rw [← same_source w v w] at hf
    have z := sq (show rename Sum.inr f ∈ incidenceChartIdeal ℚ w v v w from hf)
    change aeval c (rename Sum.inr f) = 0 at z
    rwa [MvPolynomial.aeval_rename] at z
  let E := IntermediateField.adjoin ℚ (ψ.range : Set (ChartField d))
  have top : E = ⊤ := by
    apply chartField_eq_of_parameters
    intro i
    apply chartColumns_recover_parameters vw d 0 (by simp [d]) E.toSubfield _ (Nat.zero_le _) (by simp [d])
    intro r j
    obtain ⟨l,rfl⟩ := w.surjective j
    change U.submatrix id w r l ∈ E
    rw [canon]
    exact overChart (E := E.toSubfield) (fun j => IntermediateField.subset_adjoin ℚ
      (ψ.range : Set (ChartField d)) ⟨X j,by simp [ψ]⟩) r l
  obtain ⟨prime,hd⟩ := chartIdeal_prime_dimension (F := ℚ) vw (Bruhat.refl w)
  exact kernel_eq_of_dimension _ ψ incl d hd (generated_trdeg ψ top).ge


end

end OMA.S_arxiv_2608_17378.RichardsonComplete
