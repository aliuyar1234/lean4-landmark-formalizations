import OMAStatements.S_arxiv_2501_16940

section
open Set Metric
open OMA.S_arxiv_2501_16940

namespace Hynd

/-- Half the cosine, half the sine of the outer angle, and the cosine of the inner angle. -/
structure CapParams where
  k : ℝ
  d : ℝ
  m : ℝ
  hk : 0 < k
  hd : 0 < d
  hm : 0 < m
  outer : k^2 + d^2 = 1/4
  seam : m^2 + d^2 = 1

noncomputable def capParams {R : ℝ} (hR : 0 < R) (hR' : R < Real.pi / 2) : CapParams where
  k := Real.cos R / 2
  d := Real.sin R / 2
  m := √(1 - (Real.sin R / 2)^2)
  hk := half_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR'⟩)
  hd := half_pos (Real.sin_pos_of_pos_of_lt_pi hR (by linarith [Real.pi_pos]))
  hm := Real.sqrt_pos.2 (by nlinarith [Real.sin_sq_add_cos_sq R, sq_nonneg (Real.cos R)])
  outer := by nlinarith [Real.sin_sq_add_cos_sq R]
  seam := by rw [Real.sq_sqrt] <;> nlinarith [Real.sin_sq_add_cos_sq R, sq_nonneg (Real.cos R)]

noncomputable def height (c x : Space) := inner ℝ c x
noncomputable def perp (c x : Space) := x - height c x • c
noncomputable def radial (c x : Space) := ‖perp c x‖
noncomputable def northInner (P : CapParams) (c x : Space) := (P.m - P.k) * height c x
noncomputable def southOuter (P : CapParams) (c x : Space) := P.k * height c x + P.d * radial c x
noncomputable def northOuter (P : CapParams) (c x : Space) := ‖x‖ - southOuter P c x

theorem meridian_sq {c : Space} (hc : ‖c‖ = 1) (x : Space) :
    (height c x)^2 + (radial c x)^2 = ‖x‖^2 := by
  simp only [radial, perp, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, hc, mul_one, sq_abs, height]
  rw [real_inner_comm c x]
  ring

theorem cauchy_plane {a b z r n : ℝ} (hu : a^2+b^2=1) (h : z^2+r^2=n^2)
    (hn : 0 ≤ n) : a*z+b*r ≤ n := by
  have hs : (a*z+b*r)^2 + (a*r-b*z)^2 = n^2 := by
    calc
      _ = (a^2+b^2)*(z^2+r^2) := by ring
      _ = _ := by rw [hu, h, one_mul]
  nlinarith [sq_nonneg (a*r-b*z), sq_nonneg (a*z+b*r-n)]

theorem meridian_le {c : Space} (hc : ‖c‖ = 1) {a b : ℝ} (hu : a^2+b^2=1) (y : Space) :
    a * height c y + b * radial c y ≤ ‖y‖ :=
  cauchy_plane hu (meridian_sq hc y) (norm_nonneg y)

theorem perp_inner_bound {c w : Space} (hw : ‖w‖ = 1) (hwc : inner ℝ w c = 0)
    (y : Space) : inner ℝ w y ≤ radial c y := by
  have h := real_inner_le_norm w (perp c y)
  simpa [radial, perp, inner_sub_right, real_inner_smul_right, hwc, hw] using h

/-- Supporting plane for the northern annulus, including both seam circles. -/
theorem northOuter_plane (P : CapParams) {c w : Space} (hc : ‖c‖ = 1) (hw : ‖w‖ = 1)
    (hwc : inner ℝ w c = 0) {a b : ℝ} (hu : a^2+b^2=1) (hb : P.d ≤ b) (y : Space) :
    inner ℝ ((a-P.k) • c + (b-P.d) • w) y ≤ northOuter P c y := by
  have h := mul_le_mul_of_nonneg_left (perp_inner_bound hw hwc y) (sub_nonneg.mpr hb)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change (a - P.k) * height c y + (b - P.d) * inner ℝ w y ≤
    ‖y‖ - (P.k * height c y + P.d * radial c y)
  linarith [meridian_le hc hu y]

theorem southOuter_plane (P : CapParams) {c w : Space} (hw : ‖w‖ = 1)
    (hwc : inner ℝ w c = 0) (y : Space) :
    inner ℝ (P.k • c + P.d • w) y ≤ southOuter P c y := by
  simp only [inner_add_left, real_inner_smul_left, southOuter, height]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (perp_inner_bound hw hwc y) P.hd.le)

theorem inner_seam (P : CapParams) {r z ρ : ℝ} (hz : z = P.m*r) (hρ : ρ = P.d*r) :
    (P.m-P.k)*z = r - (P.k*z+P.d*ρ) := by
  rw [hz, hρ]
  linear_combination r * P.seam

theorem outer_seam (P : CapParams) {r z ρ : ℝ} (hz : z = 2*P.k*r) (hρ : ρ = 2*P.d*r) :
    P.k*z+P.d*ρ = r/2 := by
  rw [hz, hρ]
  linear_combination 2*r * P.outer

theorem inner_plane_match (P : CapParams) (c w : Space) :
    (P.m-P.k) • c + (P.d-P.d) • w = (P.m-P.k) • c := by simp

theorem outer_plane_match (P : CapParams) (c w : Space) :
    (2*P.k-P.k) • c + (2*P.d-P.d) • w = (1/2 : ℝ) • ((2*P.k) • c + (2*P.d) • w) := by
  module

theorem bounds_inner (P : CapParams) {a : ℝ} (ha : P.m ≤ a) (ha' : a ≤ 1) :
    1/10 ≤ (P.m-P.k)*a ∧ (P.m-P.k)*a ≤ 9/10 := by
  have hm := P.hm
  have hk := P.hk
  have ho := P.outer
  have hs := P.seam
  have h₁ : P.k ≤ 1/2 := by nlinarith [sq_nonneg P.d]
  have h₂ : P.m ≤ 1 := by nlinarith [sq_nonneg P.d]
  have h₃ : 4/5 ≤ P.m := by nlinarith [sq_nonneg P.k]
  have h₄ : P.m - P.k ≤ 9/10 := by nlinarith [sq_nonneg P.k]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show 3/10 ≤ P.m-P.k by linarith)
      (show 0 ≤ a by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left ha' (show 0 ≤ P.m-P.k by linarith)]

theorem bounds_outer (P : CapParams) {a b : ℝ} (hu : a^2+b^2=1)
    (ha : 2*P.k ≤ a) (hb : P.d ≤ b) :
    1/10 ≤ P.k*a + P.d*b ∧ P.k*a + P.d*b ≤ 9/10 := by
  constructor
  · nlinarith [P.outer, sq_nonneg P.k, mul_le_mul_of_nonneg_left ha P.hk.le,
      mul_le_mul_of_nonneg_left hb P.hd.le]
  · have hh : (2*P.k)^2+(2*P.d)^2=1 := by nlinarith [P.outer]
    nlinarith [cauchy_plane hh (n := 1) (by linarith only [hu] : a^2+b^2=1^2) zero_le_one]

end Hynd
end

section
open Set Filter Asymptotics
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem support_of_max {K : Set Space} {u p : Space} (hp : p ∈ K)
    (hm : ∀ q ∈ K, inner ℝ u q ≤ inner ℝ u p) :
    support K u = inner ℝ u p := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨p, hp, rfl⟩, fun _ ⟨q, hq, he⟩ => he ▸ hm q hq⟩

theorem support_max {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty) (u : Space) :
    ∃ p ∈ K, support K u = inner ℝ u p ∧ ∀ q ∈ K, inner ℝ u q ≤ support K u := by
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hn
    (show ContinuousOn (fun q : Space => inner ℝ u q) K by fun_prop)
  have he := support_of_max hp (fun _ hq => hm hq)
  exact ⟨p, hp, he, fun q hq => he ▸ hm hq⟩

theorem support_smul {K : Set Space} (hc : IsCompact K) (hn : K.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (u : Space) : support K (r • u) = r * support K u := by
  obtain ⟨p, hp, he, hm⟩ := support_max hc hn u
  rw [he, ← real_inner_smul_left]
  apply support_of_max hp
  intro q hq
  simpa only [real_inner_smul_left] using
    (show r * inner ℝ u q ≤ r * inner ℝ u p from mul_le_mul_of_nonneg_left (he ▸ hm q hq) hr)

theorem width_all {K : Set Space} (h : widthOne K) (u : Space) :
    support K u + support K (-u) = ‖u‖ := by
  have hn := h.2.2.1.mono interior_subset
  by_cases hu : u = 0
  · subst u
    obtain ⟨p, _, he, _⟩ := support_max h.1 hn 0
    simpa using congrArg (fun r : ℝ => r + r) he
  · have hn' := norm_pos_iff.mpr hu
    have hu' : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, hu]
    have hw := h.2.2.2 _ hu'
    rw [← smul_neg, support_smul h.1 hn (inv_nonneg.mpr hn'.le),
      support_smul h.1 hn (inv_nonneg.mpr hn'.le), ← mul_add] at hw
    field_simp at hw
    simpa using hw

theorem support_combine {A B : Set Space} (hA : widthOne A) (hB : widthOne B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Space) :
    support (combine t A B) u = (1-t) * support A u + t * support B u := by
  obtain ⟨p, hp, he, hm⟩ := support_max hA.1 (hA.2.2.1.mono interior_subset) u
  obtain ⟨q, hq, hf, hn⟩ := support_max hB.1 (hB.2.2.1.mono interior_subset) u
  have hx : (1-t) • p + t • q ∈ combine t A B := ⟨p, hp, q, hq, rfl⟩
  rw [support_of_max hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, he, hf]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [inner_add_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (he ▸ hm a ha) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hf ▸ hn b hb) ht)

theorem support_hasFDerivAt {K : Set Space} (h : widthOne K) {u p : Space}
    (hu : u ≠ 0) (hp : p ∈ K) (he : support K u = inner ℝ p u) :
    HasFDerivAt (support K) (innerSL ℝ p) u := by
  have hn := h.2.2.1.mono interior_subset
  obtain ⟨q, hq, hqe, _⟩ := support_max h.1 hn (-u)
  let F : Space → ℝ := fun x => ‖x‖ - inner ℝ p x + inner ℝ q x
  have bound (x : Space) : 0 ≤ support K x - inner ℝ p x ∧
      support K x - inner ℝ p x ≤ F x := by
    have h₁ := (support_max h.1 hn x).choose_spec.2.2 p hp
    have h₂ := (support_max h.1 hn (-x)).choose_spec.2.2 q hq
    rw [inner_neg_left, real_inner_comm q x] at h₂
    rw [real_inner_comm p x] at h₁
    dsimp [F]
    constructor <;> linarith [width_all h x]
  have hz : F u = 0 := by
    dsimp [F]
    rw [inner_neg_left, real_inner_comm q u] at hqe
    linarith [width_all h u]
  have hd : DifferentiableAt ℝ F u :=
    ((differentiableAt_id.norm ℝ hu).sub (innerSL ℝ p).differentiableAt).add
      (innerSL ℝ q).differentiableAt
  have hmin : IsLocalMin F u := Filter.Eventually.of_forall fun x =>
    hz ▸ (bound x).1.trans (bound x).2
  have little := hd.hasFDerivAt.isLittleO
  rw [hmin.fderiv_eq_zero] at little
  simp only [hz, sub_zero, zero_apply] at little
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsBigO.trans_isLittleO _ little
  apply Asymptotics.IsBigO.of_bound'
  apply Filter.Eventually.of_forall
  intro x
  simp only [he, innerSL_apply_apply, inner_sub_right, sub_sub_sub_cancel_right,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (bound x).1, abs_of_nonneg ((bound x).1.trans (bound x).2)]
  exact (bound x).2

theorem support_differentiableAt {K : Set Space} (h : widthOne K) {u : Space} (hu : u ≠ 0) :
    DifferentiableAt ℝ (support K) u := by
  obtain ⟨p, hp, he, _⟩ := support_max h.1 (h.2.2.1.mono interior_subset) u
  exact (support_hasFDerivAt h hu hp (he.trans (real_inner_comm _ _))).differentiableAt

end Hynd
end

section
open Set Metric
open OMA.S_arxiv_2501_16940

namespace Hynd

def body (H : Space → ℝ) : Set Space := {p | ∀ u, inner ℝ u p ≤ H u}

theorem minorant_at (H : Space → ℝ) (hh : ∀ c : ℝ, 0 ≤ c → ∀ u, H (c • u) = c * H u)
    (hadd : ∀ x y, H (x+y) ≤ H x + H y) (hn : ∀ x, 0 ≤ H x) (u : Space) :
    ∃ p ∈ body H, inner ℝ u p = H u := by
  by_cases hu : u = 0
  · subst u
    have hz : H 0 = 0 := by simpa using hh 0 le_rfl 0
    exact ⟨0, fun x => by simpa using hn x, by simp [hz]⟩
  let L : Space →ₗ[ℝ] ℝ := ((H u / ‖u‖^2) • innerSL ℝ u).toLinearMap
  have hL : L u = H u := by
    change H u / ‖u‖ ^ 2 * inner ℝ u u = _
    rw [real_inner_self_eq_norm_sq]
    field_simp
  let f := L.toPMap (Submodule.span ℝ {u})
  have hf : ∀ x : f.domain, f x ≤ H x := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change L (c • u) ≤ H (c • u)
    rw [map_smul, smul_eq_mul, hL]
    rcases le_or_gt 0 c with hc | hc
    · exact (hh c hc u).ge
    · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (hn u)).trans (hn _)
  obtain ⟨g, hagree, hdom⟩ := exists_extension_of_le_sublinear f H
    (fun c hc => hh c hc.le) hadd hf
  let p := (InnerProductSpace.toDual ℝ Space).symm g.toContinuousLinearMap
  have hp (v : Space) : inner ℝ v p = g v := by
    rw [real_inner_comm p v]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨p, fun v => (hp v).trans_le (hdom v), (hp u).trans ?_⟩
  exact (hagree ⟨u, Submodule.subset_span (mem_singleton u)⟩).trans hL

theorem realize_support (H : Space → ℝ)
    (hh : ∀ c : ℝ, 0 ≤ c → ∀ u, H (c • u) = c * H u)
    (hadd : ∀ x y, H (x+y) ≤ H x + H y) (hw : ∀ u, H u + H (-u) = ‖u‖)
    {a : ℝ} (ha : 0 < a) (hl : ∀ u, a * ‖u‖ ≤ H u) :
    widthOne (body H) ∧ support (body H) = H := by
  have hn (u : Space) : 0 ≤ H u := (mul_nonneg ha.le (norm_nonneg _)).trans (hl u)
  have he (u : Space) : support (body H) u = H u := by
    obtain ⟨p, hp, he⟩ := minorant_at H hh hadd hn u
    exact (support_of_max hp fun q hq => (hq u).trans_eq he.symm).trans he
  have hset : body H = ⋂ u : Space, {p : Space | inner ℝ u p ≤ H u} := by
    ext x; simp [body]
  have hclosed : IsClosed (body H) := by
    rw [hset]
    exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const
  have hupper (u : Space) : H u ≤ ‖u‖ := by linarith [hw u, hn (-u)]
  have hbounded : body H ⊆ closedBall 0 1 := by
    intro p hp
    have hpp := (hp p).trans (hupper p)
    rw [real_inner_self_eq_norm_sq] at hpp
    rw [mem_closedBall, dist_zero_right]
    nlinarith
  have hconv : Convex ℝ (body H) := by
    intro p hp q hq c d hc hd hcd u
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      _ ≤ c * H u + d * H u := add_le_add (mul_le_mul_of_nonneg_left (hp u) hc)
        (mul_le_mul_of_nonneg_left (hq u) hd)
      _ = H u := by rw [← add_mul, hcd, one_mul]
  have hball : ball (0 : Space) a ⊆ body H := by
    intro p hp u
    rw [mem_ball, dist_zero_right] at hp
    exact (real_inner_le_norm u p).trans ((mul_le_mul_of_nonneg_left hp.le
      (norm_nonneg u)).trans ((mul_comm _ _).trans_le (hl u)))
  exact ⟨⟨(isCompact_closedBall _ _).of_isClosed_subset hclosed hbounded, hconv,
    ⟨0, interior_maximal hball isOpen_ball (mem_ball_self ha)⟩,
    fun u hu => by rw [he, he, hw, hu]⟩, funext he⟩

theorem mem_of_support_bounds {K : Set Space} (h : widthOne K) {x : Space}
    (hx : ∀ u, inner ℝ u x ≤ support K u) : x ∈ K := by
  by_contra hn
  obtain ⟨L, b, hb, hbx⟩ := geometric_hahn_banach_closed_point h.2.1 h.1.isClosed hn
  let u := (InnerProductSpace.toDual ℝ Space).symm L
  obtain ⟨p, hp, he, _⟩ := support_max h.1 (h.2.2.1.mono interior_subset) u
  have he' := (hx u).trans_eq he
  have hux : inner ℝ u x = L x := InnerProductSpace.toDual_symm_apply
  have hup : inner ℝ u p = L p := InnerProductSpace.toDual_symm_apply
  linarith [hb p hp]

theorem translate_of_support {A B : Set Space} (hA : widthOne A) (hB : widthOne B)
    {z : Space} (he : ∀ u, support A u - support B u = inner ℝ u z) :
    (fun x : Space => x + (-z)) '' A = B := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    apply mem_of_support_bounds hB
    intro u
    rw [inner_add_right, inner_neg_right]
    linarith [(support_max hA.1 (hA.2.2.1.mono interior_subset) u).choose_spec.2.2 p hp, he u]
  · intro hx
    refine ⟨x + z, mem_of_support_bounds hA ?_, by simp⟩
    intro u
    rw [inner_add_right]
    linarith [(support_max hB.1 (hB.2.2.1.mono interior_subset) u).choose_spec.2.2 x hx, he u]

end Hynd
end

section
open Set Filter
open OMA.S_arxiv_2501_16940

namespace Hynd

def Edge (H : Space → ℝ) (u v : Space) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ (v = -u ∨ H (u + v) = H u + H v)

theorem support_subadd {K : Set Space} (h : widthOne K) (u v : Space) :
    support K (u+v) ≤ support K u + support K v := by
  have hn := h.2.2.1.mono interior_subset
  obtain ⟨p, hp, he, _⟩ := support_max h.1 hn (u+v)
  rw [he, inner_add_left]
  exact add_le_add ((support_max h.1 hn u).choose_spec.2.2 p hp)
    ((support_max h.1 hn v).choose_spec.2.2 p hp)

theorem derivative_of_additive_pair {K : Set Space} (h : widthOne K)
    {u v : Space} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : support K (u+v) = support K u + support K v) :
    fderiv ℝ (support K) u = fderiv ℝ (support K) v := by
  have hn := h.2.2.1.mono interior_subset
  obtain ⟨p, hp, hm, _⟩ := support_max h.1 hn (u+v)
  rw [inner_add_left, he] at hm
  have h₁ := (support_max h.1 hn u).choose_spec.2.2 p hp
  have h₂ := (support_max h.1 hn v).choose_spec.2.2 p hp
  have eq₁ : support K u = inner ℝ p u := by rw [real_inner_comm u p]; linarith
  have eq₂ : support K v = inner ℝ p v := by rw [real_inner_comm v p]; linarith
  rw [(support_hasFDerivAt h hu hp eq₁).fderiv, (support_hasFDerivAt h hv hp eq₂).fderiv]

theorem summand_additivity {A B : Set Space} (hA : widthOne A) (hB : widthOne B)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u v : Space}
    (he : support (combine t A B) (u + v) =
      support (combine t A B) u + support (combine t A B) v) :
    support A (u+v) = support A u + support A v ∧
    support B (u+v) = support B u + support B v := by
  simp only [support_combine hA hB ht.le ht'.le] at he
  have h₁ := support_subadd hA u v
  have h₂ := support_subadd hB u v
  constructor
  · apply h₁.antisymm
    by_contra! h
    linarith [mul_lt_mul_of_pos_left h (sub_pos.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht.le]
  · apply h₂.antisymm
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'.le), mul_lt_mul_of_pos_left h ht]

theorem extreme_of_dense_edges {K : Set Space} {c : Space}
    (hdense : Dense {u : Space | u ≠ 0 ∧ Relation.EqvGen (Edge (support K)) c u}) :
    extreme K := by
  rintro t A B ht ht' hA hB rfl
  let G := fun u => support A u - support B u
  have diff {u : Space} (hu : u ≠ 0) : DifferentiableAt ℝ G u :=
    (support_differentiableAt hA hu).sub (support_differentiableAt hB hu)
  have odd (u : Space) : G (-u) = -G u := by
    dsimp [G]; linarith [width_all hA u, width_all hB u]
  have even {u : Space} (hu : u ≠ 0) : fderiv ℝ G (-u) = fderiv ℝ G u := by
    have h := (diff (neg_ne_zero.mpr hu)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
    have h' := (diff hu).hasFDerivAt.neg
    have he := (h.congr_of_eventuallyEq
      (show (fun x => -G x) =ᶠ[_] G ∘ (fun x => -x) from
        Eventually.of_forall fun x => (odd x).symm)).unique h'
    ext w
    have hew := DFunLike.congr_fun he w
    simpa using hew
  have eqEdge {u v : Space} (he : Edge (support (combine t A B)) u v) :
      fderiv ℝ G u = fderiv ℝ G v := by
    obtain ⟨hu, hv, rfl | he⟩ := he
    · exact (even hu).symm
    obtain ⟨hea, heb⟩ := summand_additivity hA hB ht ht' he
    have d (w : Space) (hw : w ≠ 0) := ((support_differentiableAt hA hw).hasFDerivAt.sub
      (support_differentiableAt hB hw).hasFDerivAt).fderiv
    change fderiv ℝ (support A - support B) u = _
    rw [d u hu]
    change _ = fderiv ℝ (support A - support B) v
    rw [d v hv, derivative_of_additive_pair hA hu hv hea, derivative_of_additive_pair hB hu hv heb]
  have path {u v : Space} (hr : Relation.EqvGen (Edge (support (combine t A B))) u v) :
      fderiv ℝ G u = fderiv ℝ G v := by
    induction hr with
    | rel _ _ h => exact eqEdge h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have euler (h : Set Space) (hw : widthOne h) (u : Space) (hu : u ≠ 0) :
      fderiv ℝ (support h) u u = support h u := by
    obtain ⟨p, hp, he, _⟩ := support_max hw.1 (hw.2.2.1.mono interior_subset) u
    rw [(support_hasFDerivAt hw hu hp (he.trans (real_inner_comm _ _))).fderiv]
    exact (he.trans (real_inner_comm _ _)).symm
  let L := fderiv ℝ G c
  let D := {u : Space | u ≠ 0 ∧ Relation.EqvGen (Edge (support (combine t A B))) c u}
  have eqD : EqOn G L D := by
    intro u ⟨hu, hr⟩
    change G u = fderiv ℝ G c u
    rw [path hr]
    change _ = fderiv ℝ (support A - support B) u u
    rw [((support_differentiableAt hA hu).hasFDerivAt.sub
      (support_differentiableAt hB hu).hasFDerivAt).fderiv]
    exact congrArg₂ (· - ·) (euler A hA u hu).symm (euler B hB u hu).symm
  have eqAll := eqD.of_subset_closure (t := {x : Space | x ≠ 0})
    (fun _ hx => (diff hx).continuousAt.continuousWithinAt) L.continuous.continuousOn
    (fun _ h => h.1) (fun u _ => hdense u)
  let z := (InnerProductSpace.toDual ℝ Space).symm L
  refine ⟨-z, translate_of_support hA hB (z := z) ?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    have := odd 0
    simp only [neg_zero] at this
    change G 0 = _
    rw [inner_zero_left]; linarith
  · exact (eqAll hu).trans ((InnerProductSpace.toDual_symm_apply (x := u) (y := L)).symm.trans
      (real_inner_comm _ _))

end Hynd
end

section
open OMA.S_arxiv_2501_16940

namespace Hynd

noncomputable def ray (c w : Space) (z q : ℝ) : Space := z • c + q • w

theorem ray_add (c w : Space) (a b z q : ℝ) :
    ray c w a b + ray c w z q = ray c w (a+z) (b+q) := by unfold ray; module

theorem ray_height {c w : Space} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (z q : ℝ) :
    height c (ray c w z q) = z := by
  simp [height, ray, inner_add_right, real_inner_smul_right, hc, hw]

theorem ray_ne_zero {c w : Space} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0)
    {z q : ℝ} (hz : 0 < z) : ray c w z q ≠ 0 := by
  intro h; have he := ray_height hc hw z q
  rw [h] at he
  simp [height] at he
  linarith

theorem ray_radial {c w : Space} (hc : ‖c‖ = 1) (hw : ‖w‖ = 1) (hcw : inner ℝ c w = 0)
    {z q : ℝ} (hq : 0 ≤ q) : radial c (ray c w z q) = q := by
  rw [radial, perp, ray_height hc hcw, ray, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hq, hw, mul_one]

theorem reachable_meridian (P : CapParams) (H : Space → ℝ) {c w : Space}
    (hc : ‖c‖ = 1) (hcw : inner ℝ c w = 0)
    (hi : ∀ z q : ℝ, 0 < z → 0 ≤ q → P.m*q ≤ P.d*z →
      H (ray c w z q) = (P.m-P.k)*z)
    (ho : ∀ z q : ℝ, 0 < z → 0 ≤ q → P.k*q ≤ P.d*z → P.d*z ≤ P.m*q →
      H (-ray c w z q) = P.k*z + P.d*q)
    {z q : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hcap : P.k*q ≤ P.d*z) :
    Relation.EqvGen (Edge H) c (ray c w z q) := by
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  have hmk : P.k ≤ P.m := by nlinarith [P.hk, P.hm, P.seam, P.outer]
  have rc : ray c w 1 0 = c := by simp [ray]
  have stepI {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : P.m*b ≤ P.d*a) :
      Relation.EqvGen (Edge H) c (ray c w a b) := by
    refine .rel _ _ ⟨hc', ray_ne_zero hc hcw ha, Or.inr ?_⟩
    suffices he : H (ray c w 1 0 + ray c w a b) = H (ray c w 1 0) + H (ray c w a b) by
      simpa only [rc] using he
    rw [ray_add, hi (1+a) _ (by linarith) (by linarith) (by linarith [P.hd]),
      hi 1 0 zero_lt_one le_rfl (by nlinarith [P.hd]), hi a b ha hb hab]
    ring
  by_cases h : P.m*q ≤ P.d*z
  · exact stepI hz hq h
  let s := ray c w P.m P.d
  have hs : s ≠ 0 := ray_ne_zero hc hcw P.hm
  have hx : ray c w z q ≠ 0 := ray_ne_zero hc hcw hz
  have hseam : P.k*P.d ≤ P.d*P.m := by nlinarith [mul_le_mul_of_nonneg_right hmk P.hd.le]
  have he : Edge H (-s) (-ray c w z q) := by
    refine ⟨neg_ne_zero.mpr hs, neg_ne_zero.mpr hx, Or.inr ?_⟩
    rw [← neg_add, show s = ray c w P.m P.d from rfl, ray_add,
      ho (P.m+z) (P.d+q) (by linarith [P.hm]) (by linarith [P.hd])
        (by nlinarith only [hcap,hseam]) (by nlinarith only [le_of_not_ge h]),
      ho P.m P.d P.hm P.hd.le hseam (by rw [mul_comm]),
      ho z q hz hq hcap (le_of_not_ge h)]
    ring
  have h₁ := stepI P.hm P.hd.le (show P.m*P.d ≤ P.d*P.m by rw [mul_comm])
  have h₂ : Edge H s (-s) := ⟨hs,neg_ne_zero.mpr hs,Or.inl rfl⟩
  have h₃ : Edge H (ray c w z q) (-ray c w z q) := ⟨hx,neg_ne_zero.mpr hx,Or.inl rfl⟩
  exact .trans _ s _ h₁ (.trans _ (-s) _ (.rel _ _ h₂)
    (.trans _ (-ray c w z q) _ (.rel _ _ he) (.symm _ _ (.rel _ _ h₃))))

end Hynd
end

section
open Set Filter Metric
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem chord_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ m : ℝ, ∀ᶠ s in 𝓝 t, f t + m * (s-t) ≤ f s)
    {t : ℝ} (ht : t ∈ Icc 0 1) : f t ≤ (1-t) * f 0 + t * f 1 := by
  by_contra! h
  let d := f t - ((1-t) * f 0 + t * f 1)
  have hd : 0 < d := sub_pos.mpr h
  let g := fun s : ℝ => f s - ((1-s) * f 0 + s * f 1) + d * s * (s-1)
  have hg : ContinuousOn g (Icc 0 1) := by dsimp [g]; fun_prop
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
  have hgt : 0 < g t := by
    change 0 < d + d * t * (t - 1)
    nlinarith [mul_pos hd (show 0 < (t-1/2)^2 + 3/4 by positivity)]
  have hgx := hgt.trans_le (hm ht)
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; simp [g] at hgx)
  have hx₁ : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; simp [g] at hgx)
  obtain ⟨m, hm'⟩ := hs x ⟨hx₀, hx₁⟩
  have hn := hm'.and (Ioo_mem_nhds hx₀ hx₁)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  let k := r/2
  have hk : 0 < k := half_pos hr
  have hp : x+k ∈ ball x r := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hk]
    exact half_lt_self hr
  have hn : x-k ∈ ball x r := by
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hk]
    exact half_lt_self hr
  obtain ⟨hp', hpint⟩ := hball hp
  obtain ⟨hn', hnint⟩ := hball hn
  have mp := hm (Ioo_subset_Icc_self hpint)
  have mn := hm (Ioo_subset_Icc_self hnint)
  change g (x+k) ≤ g x at mp
  change g (x-k) ≤ g x at mn
  dsimp only [g] at mp mn
  nlinarith [mul_pos hd (sq_pos_of_pos hk)]

theorem convex_of_local_support (H : Space → ℝ) (hc : Continuous H)
    (hs : ∀ x : Space, ∃ p : Space, ∀ᶠ y in 𝓝 x,
      H x + inner ℝ p (y-x) ≤ H y) : ConvexOn ℝ univ H := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  let l := fun t : ℝ => (1-t) • u + t • v
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hv (t : ℝ) : ∃ m, ∀ᶠ s in 𝓝 t,
      (H ∘ l) t + m * (s - t) ≤ (H ∘ l) s := by
    obtain ⟨p, hp⟩ := hs (l t)
    refine ⟨inner ℝ p (v-u), ?_⟩
    filter_upwards [hl.continuousAt.eventually hp] with s h
    have he : l s - l t = (s-t) • (v-u) := by dsimp [l]; module
    change H (l t) + inner ℝ p (l s - l t) ≤ H (l s) at h
    rw [he, real_inner_smul_right, mul_comm] at h
    exact h
  have res := chord_bound (H ∘ l) (hc.comp hl).continuousOn (fun t _ => hv t)
    (t := b) ⟨hb, by linarith⟩
  simpa [l, show 1 - b = a by linarith, smul_eq_mul] using res

theorem local_support_of_finite_cover {ι : Type*} [Finite ι] {H : Space → ℝ}
    (S : ι → Set Space) (hc : ∀ i, IsClosed (S i)) (hcov : ∀ x, ∃ i, x ∈ S i)
    (hs : ∀ x, ∃ p : Space, ∀ i, x ∈ S i → ∀ y ∈ S i, H x + inner ℝ p (y-x) ≤ H y)
    (x : Space) : ∃ p : Space, ∀ᶠ y in 𝓝 x, H x + inner ℝ p (y-x) ≤ H y := by
  obtain ⟨p, hp⟩ := hs x
  have near (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ S i → x ∈ S i := by
    by_cases h : x ∈ S i
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(hc i).isOpen_compl.mem_nhds h] with y hy hmem
      exact False.elim (hy hmem)
  refine ⟨p, ?_⟩
  filter_upwards [eventually_all.2 near] with y hy
  obtain ⟨i, hi⟩ := hcov y
  exact hp i (hy i hi) y hi

end Hynd
end

section
open Set Filter
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

noncomputable def bump (P : CapParams) (c x : Space) : ℝ :=
  if P.m * ‖x‖ ≤ height c x then northInner P c x - ‖x‖/2
  else if (2*P.k) * ‖x‖ ≤ height c x then northOuter P c x - ‖x‖/2 else 0

noncomputable def correction (P : CapParams) (c x : Space) := bump P c x - bump P c (-x)

theorem bump_smul (P : CapParams) (c x : Space) {a : ℝ} (ha : 0 ≤ a) :
    bump P c (a • x) = a * bump P c x := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [bump, height, northInner]
  have h₁ : height c (a • x) = a*height c x := real_inner_smul_right _ _ _
  have h₂ : ‖a • x‖ = a*‖x‖ := by simp [norm_smul, abs_of_pos ha]
  have h₃ : radial c (a • x) = a*radial c x := by
    have hh : perp c (a • x) = a • perp c x := by simp [perp,h₁,smul_sub,smul_smul]
    simp [radial,hh,norm_smul,abs_of_pos ha]
  have mul_le (s : ℝ) : s * (a*‖x‖) ≤ a*height c x ↔ s*‖x‖ ≤ height c x := by
    rw [mul_left_comm, mul_le_mul_iff_right₀ ha]
  simp only [bump, h₁, h₂, mul_le]
  split
  · simp only [northInner,h₁]; ring
  · split <;> simp [northOuter,southOuter,h₁,h₂,h₃]
    all_goals ring

theorem correction_smul (P : CapParams) (c x : Space) {a : ℝ} (ha : 0 ≤ a) :
    correction P c (a • x) = a * correction P c x := by
  simp [correction, ← smul_neg, bump_smul P c _ ha, mul_sub]

theorem bump_vanish_rim (P : CapParams) {c : Space} (hc : ‖c‖ = 1) {x : Space}
    (hx : height c x ≤ (2*P.k)*‖x‖) : bump P c x = 0 := by
  by_cases hx₀ : x = 0
  · simp [hx₀,bump,height,northInner]
  have hn := norm_pos_iff.mpr hx₀
  have hm : 2*P.k < P.m := by nlinarith [P.outer,P.seam,P.hk,P.hm,sq_pos_of_pos P.hd]
  have hinner : ¬ P.m*‖x‖ ≤ height c x := by linarith [mul_lt_mul_of_pos_right hm hn]
  rw [bump, if_neg hinner]
  split
  next h =>
    have hz := hx.antisymm h
    have hs := meridian_sq hc x
    have hρ : radial c x = 2*P.d*‖x‖ := by
      apply (sq_eq_sq₀ (show 0 ≤ radial c x from norm_nonneg _) (mul_nonneg (by linarith [P.hd]) hn.le)).1
      rw [hz] at hs
      linear_combination hs - 4*‖x‖^2 * P.outer
    change ‖x‖ - (P.k*height c x + P.d*radial c x) - ‖x‖/2 = 0
    rw [outer_seam P hz hρ]
    ring
  next => rfl

theorem bump_outside (P : CapParams) {c : Space} (hc : ‖c‖ = 1) {x : Space}
    (hx : bump P c x ≠ 0) : (2*P.k)*‖x‖ < height c x :=
  lt_of_not_ge fun h => hx (bump_vanish_rim P hc h)

noncomputable def finiteProfile {ι : Type*} (P : ι → CapParams) (c : ι → Space)
    (F : Finset ι) (x : Space) := ‖x‖/2 + ∑ i ∈ F, correction (P i) (c i) x

noncomputable def fullProfile {ι : Type*} (P : ι → CapParams) (c : ι → Space) (x : Space) : ℝ :=
  open Classical in
  ‖x‖/2 + if h : ∃ i, correction (P i) (c i) x ≠ 0 then correction (P h.choose) (c h.choose) x else 0

theorem finite_width {ι : Type*} (P : ι → CapParams) (c : ι → Space) (F : Finset ι) (x : Space) :
    finiteProfile P c F x + finiteProfile P c F (-x) = ‖x‖ := by
  have hh (i : ι) : correction (P i) (c i) (-x) = -correction (P i) (c i) x := by
    simp [correction]
  simp [finiteProfile,hh]; ring

theorem finite_hom {ι : Type*} (P : ι → CapParams) (c : ι → Space) (F : Finset ι) (x : Space)
    {a : ℝ} (ha : 0 ≤ a) : finiteProfile P c F (a • x) = a * finiteProfile P c F x := by
  simp only [finiteProfile,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
    correction_smul _ _ _ ha,Finset.mul_sum,mul_add]
  ring

theorem stabilizes {ι : Type*} (P : ι → CapParams) (c : ι → Space)
    (sep : ∀ x i j, correction (P i) (c i) x ≠ 0 → correction (P j) (c j) x ≠ 0 → i = j)
    (x : Space) : ∀ᶠ F : Finset ι in atTop, finiteProfile P c F x = fullProfile P c x := by
  classical
  by_cases h : ∃ i, correction (P i) (c i) x ≠ 0
  · filter_upwards [Filter.eventually_finset_mem_atTop h.choose] with F hF
    simp only [fullProfile,dif_pos h,finiteProfile,add_right_inj]
    exact Finset.sum_eq_single_of_mem h.choose hF fun j _ hj =>
      by_contra fun hn => hj (sep x j h.choose hn h.choose_spec)
  · push Not at h
    exact Eventually.of_forall fun F => by simp [finiteProfile,fullProfile,h]

theorem full_laws {ι : Type*} (P : ι → CapParams) (c : ι → Space)
    (sep : ∀ x i j, correction (P i) (c i) x ≠ 0 → correction (P j) (c j) x ≠ 0 → i = j)
    {a : ℝ} (hl : ∀ F x, a*‖x‖ ≤ finiteProfile P c F x)
    (hsub : ∀ F x y, finiteProfile P c F (x+y) ≤ finiteProfile P c F x + finiteProfile P c F y) :
    (∀ b : ℝ, 0 ≤ b → ∀ x, fullProfile P c (b • x) = b * fullProfile P c x) ∧
    (∀ x y, fullProfile P c (x+y) ≤ fullProfile P c x + fullProfile P c y) ∧
    (∀ x, fullProfile P c x + fullProfile P c (-x) = ‖x‖) ∧
    (∀ x, a*‖x‖ ≤ fullProfile P c x) := by
  classical
  have s := stabilizes P c sep
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb x
    obtain ⟨F,h₁,h₂⟩ := ((s (b • x)).and (s x)).exists
    rw [← h₁, ← h₂, finite_hom _ _ _ _ hb]
  · intro x y
    obtain ⟨F,h₁,h₂,h₃⟩ := ((s (x+y)).and ((s x).and (s y))).exists
    rw [← h₁, ← h₂, ← h₃]
    exact hsub F x y
  · intro x
    obtain ⟨F,h₁,h₂⟩ := ((s x).and (s (-x))).exists
    rw [← h₁, ← h₂, finite_width]
  · intro x
    obtain ⟨F,hF⟩ := (s x).exists
    exact hF ▸ hl F x

end Hynd
end

section
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem meridian_order {a b z q n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (hn : 0 ≤ n) (hu : a^2+b^2=1) (hv : z^2+q^2=n^2) :
    (a*q ≤ b*z ↔ a*n ≤ z) ∧ (b*z ≤ a*q ↔ z ≤ a*n) := by
  have he : z^2 - (a*n)^2 = (b*z)^2 - (a*q)^2 := by
    linear_combination -(z^2)*hu + a^2*hv
  have h₁ := sq_le_sq₀ (mul_nonneg ha hq) (mul_nonneg hb hz)
  have h₂ := sq_le_sq₀ (mul_nonneg ha hn) hz
  have h₃ := sq_le_sq₀ (mul_nonneg hb hz) (mul_nonneg ha hq)
  have h₄ := sq_le_sq₀ hz (mul_nonneg ha hn)
  constructor
  · rw [← h₁, ← h₂]; constructor <;> intro h <;> linarith
  · rw [← h₃, ← h₄]; constructor <;> intro h <;> linarith

theorem cap_connected (P : CapParams) {c : Space} (hc : ‖c‖=1) (H : Space → ℝ)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, H (t • x) = t*H x)
    (wid : ∀ x, H x+H (-x)=‖x‖)
    (agree : ∀ x, (2*P.k)*‖x‖ ≤ height c x → H x = ‖x‖/2 + bump P c x)
    {x : Space} (hne : x ≠ 0) (hcap : (2*P.k)*‖x‖ ≤ height c x) :
    Relation.EqvGen (Edge H) c x := by
  let z := height c x
  let q := radial c x
  have hz : 0 < z := (mul_pos (by linarith [P.hk]) (norm_pos_iff.mpr hne)).trans_le hcap
  have hq : 0 ≤ q := norm_nonneg _
  have hor : (2*P.k)^2+(2*P.d)^2=1 := by nlinarith [P.outer]
  have range₁ {z q n : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hn : 0 ≤ n) (h : z^2+q^2=n^2) :
      P.k*q ≤ P.d*z ↔ (2*P.k)*n ≤ z := by
    have H := (meridian_order (a := 2*P.k) (b := 2*P.d) (by linarith [P.hk])
      (by linarith [P.hd]) hz.le hq hn hor h).1
    constructor
    · intro he; exact H.1 (by linarith)
    · intro he; have := H.2 he; linarith
  have hcoords : P.k*q ≤ P.d*z := (range₁ hz hq (norm_nonneg _) (meridian_sq hc x)).2 hcap
  have hc' : c ≠ 0 := by rintro rfl; simp at hc
  by_cases hq₀ : q=0
  · have he : x = z • c := sub_eq_zero.1 (norm_eq_zero.1 hq₀)
    refine .rel _ _ ⟨hc',hne,Or.inr ?_⟩
    rw [he,show c+z • c=(1+z) • c by module,hom _ (by linarith) c,hom _ hz.le c]
    ring
  let w := q⁻¹ • perp c x
  have hw : ‖w‖=1 := by
    change ‖q⁻¹ • perp c x‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (lt_of_le_of_ne hq (Ne.symm hq₀)))]
    exact inv_mul_cancel₀ hq₀
  have hcw : inner ℝ c w = 0 := by
    simp [w,perp,inner_sub_right,real_inner_smul_right,hc,height]
  have hex : ray c w z q=x := by
    unfold ray w
    rw [smul_smul,mul_inv_cancel₀ hq₀,one_smul]
    dsimp [perp,z]; abel
  rw [← hex]
  apply reachable_meridian P H hc hcw _ _ hz hq hcoords
  · intro a b ha hb hin
    let y := ray c w a b
    have hy : height c y = a := ray_height hc hcw _ _
    have hr : radial c y = b := ray_radial hc hw hcw hb
    have hsq := meridian_sq hc y
    rw [hy,hr] at hsq
    have hs := (meridian_order P.hm.le P.hd.le ha.le hb (norm_nonneg y) P.seam hsq).1.1 hin
    have hm : 2*P.k ≤ P.m := by nlinarith [P.hk,P.hm,P.outer,P.seam,sq_nonneg P.d]
    have hcc : (2*P.k)*‖y‖ ≤ height c y := hy ▸ (mul_le_mul_of_nonneg_right hm (norm_nonneg y)).trans hs
    change H y = _
    rw [agree y hcc,bump,if_pos (hy ▸ hs)]
    simp [northInner,hy]
  · intro a b ha hb hlo hhi
    let y := ray c w a b
    have hy : height c y = a := ray_height hc hcw _ _
    have hr : radial c y=b := ray_radial hc hw hcw hb
    have hsq := meridian_sq hc y
    rw [hy,hr] at hsq
    have hcc : (2*P.k)*‖y‖ ≤ height c y := by rw [hy]; exact (range₁ ha hb (norm_nonneg y) hsq).1 hlo
    have hs := (meridian_order P.hm.le P.hd.le ha.le hb (norm_nonneg y) P.seam hsq).2.1 hhi
    have hsum := wid y
    rw [agree y hcc,bump] at hsum
    split at hsum
    next ht =>
      rw [hy] at ht
      have he := hs.antisymm ht
      have hq' : b = P.d*‖y‖ := by
        apply (sq_eq_sq₀ hb (mul_nonneg P.hd.le (norm_nonneg y))).1
        rw [he] at hsq
        linear_combination hsq - ‖y‖^2 * P.seam
      have seam := inner_seam P he hq'
      simp only [northInner,hy] at hsum
      change H (-y) = _
      linarith
    next _ =>
      simp only [northOuter,southOuter,hy,hr] at hsum
      change H (-y) = _
      linarith

end Hynd
end

section
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem unit_bump_bounds (P : CapParams) {c x : Space} (hc : ‖c‖=1) (hx : ‖x‖=1) :
    0 ≤ bump P c x ∧ bump P c x ≤ 2/5 := by
  let z := height c x
  let q := radial c x
  have hh : z^2+q^2=1 := by simpa [hx] using meridian_sq hc x
  have hq : 0 ≤ q := norm_nonneg _
  have hu : (2*P.k)^2+(2*P.d)^2=1 := by nlinarith [P.outer]
  have hrough : z ≤ 1 := by nlinarith [sq_nonneg q]
  unfold bump
  simp only [hx,mul_one]
  split
  next hin =>
    have hin' : P.m ≤ z := hin
    have h₁ := (bounds_inner P hin' hrough).2
    have h₂ := cauchy_plane hu (n := 1) (by nlinarith [P.seam] : P.m^2+P.d^2=1^2) zero_le_one
    have hk : P.k ≤ P.m := by nlinarith [P.seam,P.outer,P.hk,P.hm]
    change 0 ≤ (P.m-P.k)*z - 1/2 ∧ (P.m-P.k)*z - 1/2 ≤ 2/5
    constructor <;> nlinarith [P.seam, mul_le_mul_of_nonneg_left hin' (sub_nonneg.mpr hk)]
  next hin =>
    split
    next hout =>
      have hz : 2*P.k ≤ z := hout
      have hzs : z < P.m := lt_of_not_ge hin
      have hzn : 0 < z := by linarith [P.hk]
      have hqr : P.d ≤ q := by
        nlinarith [P.seam,P.hd, mul_pos (sub_pos.mpr hzs) (show 0 < P.m+z by linarith [P.hm])]
      have h₁ := (bounds_outer P hh hz hqr).1
      have h₂ := cauchy_plane hu (n := 1) (by nlinarith only [hh] : z^2+q^2=1^2) zero_le_one
      unfold northOuter southOuter
      rw [hx]
      change 0 ≤ 1-(P.k*z+P.d*q)-1/2 ∧ 1-(P.k*z+P.d*q)-1/2 ≤ 2/5
      constructor <;> linarith
    next => norm_num

theorem bump_bounds (P : CapParams) {c : Space} (hc : ‖c‖=1) (x : Space) :
    0 ≤ bump P c x ∧ bump P c x ≤ (2/5)*‖x‖ := by
  by_cases hx : x=0
  · simp [hx,bump,height,northInner]
  have hn := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by simp [u,norm_smul,hx]
  have he : ‖x‖ • u = x := by simp [u,smul_smul,hn.ne']
  have hh := unit_bump_bounds P hc hu
  have hd := bump_smul P c u hn.le
  rw [he] at hd
  rw [hd]
  exact ⟨mul_nonneg hn.le hh.1,(mul_le_mul_of_nonneg_left hh.2 hn.le).trans_eq (mul_comm _ _)⟩

theorem finite_lower {ι : Type*} (P : ι → CapParams) (c : ι → Space) (hc : ∀ i, ‖c i‖=1)
    (sep : ∀ x i j, correction (P i) (c i) x ≠ 0 → correction (P j) (c j) x ≠ 0 → i=j)
    (F : Finset ι) (x : Space) : 1/10*‖x‖ ≤ finiteProfile P c F x := by
  classical
  by_cases h : ∃ i ∈ F, correction (P i) (c i) x ≠ 0
  · obtain ⟨i,hi,hn⟩ := h
    rw [finiteProfile,Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
      by_contra fun hn' => hj (sep x j i hn' hn))]
    have h₁ := (bump_bounds (P i) (hc i) x).1
    have h₂ := (bump_bounds (P i) (hc i) (-x)).2
    rw [norm_neg] at h₂
    dsimp [correction]
    linarith
  · push Not at h
    rw [finiteProfile,Finset.sum_eq_zero h]
    nlinarith [norm_nonneg x]

end Hynd
end

section
open Set Metric Filter
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem radial_at_ratio {c x : Space} (hc : ‖c‖=1) {a b : ℝ} (hb : 0 ≤ b)
    (hu : a^2+b^2=1) (hz : height c x=a*‖x‖) : radial c x=b*‖x‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ radial c x from norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).1
  have hh := meridian_sq hc x
  rw [hz] at hh
  linear_combination hh - ‖x‖^2 * hu

theorem continuous_bump (P : CapParams) {c : Space} (hc : ‖c‖=1) : Continuous (bump P c) := by
  have sep : 2*P.k ≤ P.m := by nlinarith [P.hk,P.hm,P.seam,P.outer,sq_nonneg P.d]
  have rim : (2*P.k)^2+(2*P.d)^2=1 := by nlinarith [P.outer]
  have hrad : Continuous (radial c) := by unfold radial perp height; fun_prop
  have hz : Continuous (height c) := by unfold height; fun_prop
  have hn : Continuous (northInner P c) := continuous_const.mul hz
  have ho : Continuous (northOuter P c) := continuous_norm.sub ((continuous_const.mul hz).add
    (continuous_const.mul hrad))
  unfold bump
  apply Continuous.if_le (hn.sub (continuous_norm.div_const 2)) _ (continuous_const.mul continuous_norm) hz
  · intro x h
    rw [if_pos (show (2*P.k)*‖x‖ ≤ height c x from (mul_le_mul_of_nonneg_right sep (norm_nonneg _)).trans_eq h)]
    exact congrArg (· - ‖x‖/2) (inner_seam P h.symm (radial_at_ratio hc P.hd.le P.seam h.symm))
  · apply Continuous.if_le (ho.sub (continuous_norm.div_const 2)) continuous_const (continuous_const.mul continuous_norm) hz
    intro x h
    have hρ := radial_at_ratio hc (by linarith [P.hd]) rim h.symm
    change ‖x‖ - (P.k*height c x+P.d*radial c x) - ‖x‖/2 = 0
    rw [outer_seam P h.symm hρ]; ring

def dominates (p q : Space) (H : Space → ℝ) (y : Space) : Prop :=
  inner ℝ p y ≤ H y ∧ inner ℝ q y ≤ ‖y‖ - H y

theorem piece_support (P : CapParams) (c u p q : Space)
    (hi : P.m*‖u‖ ≤ height c u → ∀ y, dominates p q (northInner P c) y)
    (ho : 2*P.k*‖u‖ ≤ height c u → height c u ≤ P.m*‖u‖ → ∀ y, dominates p q (northOuter P c) y)
    (hb : height c u ≤ 2*P.k*‖u‖ → ∀ y, dominates p q (fun y => ‖y‖/2) y) :
    ∀ᶠ y in 𝓝 u, dominates p q (fun y => ‖y‖/2 + bump P c y) y := by
  have hc : Continuous (height c) := by unfold height; fun_prop
  have topc (a : ℝ) : Continuous (fun x : Space => a*‖x‖) := continuous_const.mul continuous_norm
  have top (a : ℝ) : ∀ᶠ y in 𝓝 u, a*‖y‖ ≤ height c y → a*‖u‖ ≤ height c u := by
    by_cases h : a*‖u‖ ≤ height c u
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [hc.continuousAt.eventually_lt (topc a).continuousAt (lt_of_not_ge h)] with y hy h'
      exact (hy.not_ge h').elim
  have bot (a : ℝ) : ∀ᶠ y in 𝓝 u, height c y ≤ a*‖y‖ → height c u ≤ a*‖u‖ := by
    by_cases h : height c u ≤ a*‖u‖
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(topc a).continuousAt.eventually_lt hc.continuousAt (lt_of_not_ge h)] with y hy h'
      exact (hy.not_ge h').elim
  filter_upwards [top P.m,top (2*P.k),bot P.m,bot (2*P.k)] with y h₁ h₂ h₃ h₄
  unfold dominates
  simp only [bump]
  split
  next h => simpa only [dominates,add_sub_cancel] using hi (h₁ h) y
  next h =>
    split
    next h' => simpa only [dominates,add_sub_cancel] using ho (h₂ h') (h₃ (le_of_not_ge h)) y
    next h' => simpa only [dominates,add_zero] using hb (h₄ (le_of_not_ge h')) y

theorem unit_support (P : CapParams) {c u : Space} (hc : ‖c‖=1) (hu : ‖u‖=1) :
    ∃ p : Space, (height c u ≤ 2*P.k → p=(1/2 : ℝ) • u) ∧
      ∀ᶠ y in 𝓝 u, dominates p (u-p) (fun y => ‖y‖/2 + bump P c y) y := by
  let a := height c u
  let b := radial c u
  have hn : 0 ≤ b := norm_nonneg _
  have hab : a^2+b^2=1 := by simpa only [hu,one_pow] using meridian_sq hc u
  have ord : 2*P.k < P.m := by nlinarith [P.hk,P.hm,P.outer,P.seam,sq_pos_of_pos P.hd]
  have base (y : Space) : dominates ((1/2 : ℝ) • u) (u-(1/2 : ℝ) • u) (fun z => ‖z‖/2) y := by
    have hh := real_inner_le_norm u y
    rw [hu,one_mul] at hh
    simp only [dominates,inner_sub_left,real_inner_smul_left]; constructor <;> linarith
  have inside (y : Space) : dominates ((P.m-P.k) • c) (u-(P.m-P.k) • c) (northInner P c) y := by
    have hh := real_inner_le_norm u y
    rw [hu,one_mul] at hh
    simp only [dominates,northInner,height,inner_sub_left,real_inner_smul_left]
    exact ⟨le_rfl,sub_le_sub_right hh _⟩
  have outer (alo : 2*P.k ≤ a) (ahi : a ≤ P.m) :
      ∃ p : Space, (a = P.m → p=(P.m-P.k) • c) ∧ (a=2*P.k → p=(1/2 : ℝ) • u) ∧
        ∀ y, dominates p (u-p) (northOuter P c) y := by
    have ha : 0 < a := by linarith [P.hk]
    have hb : P.d ≤ b := by
      nlinarith [P.seam,P.hd,mul_nonneg (sub_nonneg.mpr ahi) (by linarith [P.hm] : 0 ≤ P.m+a)]
    have hb' : 0 < b := P.hd.trans_le hb
    let w := b⁻¹ • perp c u
    have hw : ‖w‖=1 := by
      change ‖b⁻¹ • perp c u‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb')]
      exact inv_mul_cancel₀ hb'.ne'
    have hcw : inner ℝ w c=0 := by
      rw [real_inner_comm c w]
      simp [w,perp,inner_sub_right,real_inner_smul_right,hc,height]
    have repr : a • c + b • w=u := by
      unfold w
      rw [smul_smul,mul_inv_cancel₀ hb'.ne',one_smul]
      dsimp [perp,a]; abel
    let p := (a-P.k) • c + (b-P.d) • w
    have comp : u-p=P.k • c + P.d • w := by rw [← repr]; dsimp only [p]; module
    refine ⟨p,?_,?_,?_⟩
    · intro he
      have he' : b=P.d := by apply (sq_eq_sq₀ hn P.hd.le).1; nlinarith [P.seam,he ▸ hab]
      simp [p,he,he']
    · intro he
      have he' : b=2*P.d := by
        apply (sq_eq_sq₀ hn (by linarith [P.hd])).1
        rw [he] at hab; nlinarith [P.outer]
      rw [← repr]; simp only [p,he,he']; exact outer_plane_match P c w
    · intro y
      have hh := southOuter_plane P hw hcw y
      rw [comp]
      exact ⟨northOuter_plane P hc hw hcw hab hb y,by unfold northOuter; linarith⟩
  rcases lt_or_ge a (2*P.k) with hout | hlo
  · refine ⟨(1/2 : ℝ) • u,fun _ => rfl,piece_support P c u _ _ ?_ ?_ (fun _ => base)⟩
    · rw [hu,mul_one]; intro h; exact False.elim (hout.not_ge (ord.le.trans h))
    · rw [hu,mul_one]; intro h; exact False.elim (hout.not_ge h)
  rcases lt_or_ge P.m a with hin | hhi
  · refine ⟨(P.m-P.k) • c,fun h => False.elim (hin.not_ge (h.trans ord.le)),
      piece_support P c u _ _ (fun _ => inside) ?_ ?_⟩
    · simp only [hu,mul_one]; intro _ h; exact False.elim (hin.not_ge h)
    · simp only [hu,mul_one]; intro h; exact False.elim (hin.not_ge (h.trans ord.le))
  obtain ⟨p,hinner,hrim,houter⟩ := outer hlo hhi
  refine ⟨p,fun h => hrim (h.antisymm hlo),piece_support P c u _ _ ?_ (fun _ _ => houter) ?_⟩
  · rw [hu,mul_one]; intro h; rw [hinner (hhi.antisymm h)]; exact inside
  · rw [hu,mul_one]; intro h; rw [hrim (h.antisymm hlo)]; exact base

end Hynd
end

section
open Set Metric Filter
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem bump_zero_region (P : CapParams) {c u : Space} (hc : ‖c‖=1) (hu : ‖u‖=1)
    (hz : bump P c u=0) : height c u ≤ 2*P.k := by
  let a := height c u
  let b := radial c u
  have hh : a^2+b^2=1 := by simpa only [hu,one_pow] using meridian_sq hc u
  simp only [bump,hu,mul_one] at hz
  split at hz
  next hin =>
    change (P.m-P.k)*a-1/2=0 at hz
    have hm : 0 ≤ P.m-P.k := by nlinarith [P.hk,P.hm,P.seam,P.outer]
    have hgap := mul_le_mul_of_nonneg_left (show P.m ≤ a from hin) hm
    exfalso
    nlinarith [sq_nonneg (P.m-2*P.k),sq_pos_of_pos P.hd,P.seam,P.outer]
  next =>
    split at hz
    next =>
      unfold northOuter southOuter at hz
      rw [hu] at hz
      change 1-(P.k*a+P.d*b)-1/2=0 at hz
      change a ≤ 2*P.k
      nlinarith [sq_nonneg (b-2*P.d),P.outer]
    next h => exact (lt_of_not_ge h).le

noncomputable def single (P : CapParams) (c y : Space) := ‖y‖/2 + correction P c y

theorem single_flip (P : CapParams) (c y : Space) : single P c (-y) = ‖y‖ - single P c y := by
  simp [single,correction]; ring

theorem north_support (P : CapParams) {c u : Space} (hc : ‖c‖=1) (hu : ‖u‖=1)
    (hcu : 0 ≤ height c u) :
    ∃ p : Space, (correction P c u=0 → p=(1/2 : ℝ) • u) ∧
      ∀ᶠ y in 𝓝 u, dominates p (u-p) (single P c) y := by
  obtain ⟨p,hp,hl⟩ := unit_support P hc hu
  have hneg : height c (-u) < 2*P.k*‖u‖ := by
    change inner ℝ c (-u) < _
    rw [inner_neg_right,hu,mul_one]; change -height c u < _; linarith [P.hk]
  have hc' : Continuous (fun y : Space => height c (-y)) := by unfold height; fun_prop
  have hnorm : Continuous (fun y : Space => 2*P.k*‖y‖) := continuous_const.mul continuous_norm
  have hn : ∀ᶠ y in 𝓝 u, bump P c (-y)=0 := by
    filter_upwards [hc'.continuousAt.eventually_lt hnorm.continuousAt hneg] with y hy
    exact bump_vanish_rim P hc (by simpa only [norm_neg] using hy.le)
  refine ⟨p,?_,?_⟩
  · intro h
    rw [correction,hn.self_of_nhds,sub_zero] at h
    exact hp (bump_zero_region P hc hu h)
  · filter_upwards [hn,hl] with y hy h
    simpa only [dominates,single,correction,hy,sub_zero] using h

theorem signed_support (P : CapParams) {c u : Space} (hc : ‖c‖=1) (hu : ‖u‖=1) :
    ∃ p : Space, (correction P c u=0 → p=(1/2 : ℝ) • u) ∧
      ∀ᶠ y in 𝓝 u, dominates p (u-p) (single P c) y := by
  by_cases hn : 0 ≤ height c u
  · exact north_support P hc hu hn
  have hh : 0 ≤ height c (-u) := by simpa [height] using (le_of_not_ge hn)
  obtain ⟨p,hp,h⟩ := north_support P hc (u := -u) (by simpa using hu) hh
  refine ⟨u+p, ?_, ?_⟩
  · intro hz
    have hneg : correction P c (-u)=0 := by
      unfold correction at *; rw [neg_neg]; linarith
    rw [hp hneg]; module
  · filter_upwards [(continuous_neg.continuousAt (x := u)).eventually h] with y hy
    obtain ⟨hy₁,hy₂⟩ := hy
    change inner ℝ p (-y) ≤ single P c (-y) at hy₁
    change inner ℝ (-u-p) (-y) ≤ ‖-y‖ - single P c (-y) at hy₂
    simp only [single_flip,norm_neg,inner_sub_left,inner_neg_left,inner_neg_right] at hy₁ hy₂
    simp only [dominates,inner_add_left,inner_sub_left]
    constructor <;> linarith

end Hynd
end

section
open Set Metric MeasureTheory
open OMA.S_arxiv_2501_16940

namespace Hynd

noncomputable def stereo (x : EuclideanSpace ℝ (Fin 2)) : Space :=
  (1 + ‖x‖^2)⁻¹ • !₂[2*x 0, 2*x 1, 1-‖x‖^2]

noncomputable def diskNormal (b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Space :=
  !₂[2*b 0, 2*b 1, 1-‖b‖^2+r^2]

noncomputable def diskOffset (b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) := 1+‖b‖^2-r^2

theorem stereo_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖stereo x‖ = 1 := by
  have hx : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h := EuclideanSpace.real_norm_sq_eq (!₂[2*x 0, 2*x 1, 1-‖x‖^2] : Space)
  simp [Fin.sum_univ_three] at h
  have he : ‖(!₂[2*x 0, 2*x 1, 1-‖x‖^2] : Space)‖ = 1+‖x‖^2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    nlinarith
  simp [stereo, norm_smul, he, abs_of_pos (show 0 < 1+‖x‖^2 by positivity),
    ne_of_gt (show 0 < 1+‖x‖^2 by positivity)]

theorem disk_equation (x b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (1+‖x‖^2) * (inner ℝ (diskNormal b r) (stereo x) - diskOffset b r) =
      2 * (r^2 - dist x b ^2) := by
  have hx : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hb : ‖b‖^2 = (b 0)^2 + (b 1)^2 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hdist : dist x b ^2 = (x 0-b 0)^2 + (x 1-b 1)^2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp only [stereo, real_inner_smul_right, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (show 1+‖x‖^2 ≠ 0 by positivity), one_mul]
  simp [diskNormal, diskOffset, PiLp.inner_apply, Fin.sum_univ_three, hx, hb, hdist]
  ring

theorem stereo_closed_disk (x b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall b r ↔ diskOffset b r ≤ inner ℝ (diskNormal b r) (stereo x) := by
  rw [mem_closedBall]
  have hh := disk_equation x b r
  have hm : 0 < 1+‖x‖^2 := by positivity
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_neg_of_pos_of_neg hm (sub_neg.mpr h'), sq_le_sq' (by linarith [dist_nonneg (x := x) (y := b)]) h]
  · intro h
    have := mul_nonneg hm.le (sub_nonneg.mpr h)
    nlinarith [dist_nonneg (x := x) (y := b)]

theorem stereo_open_disk (x b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    x ∈ ball b r ↔ diskOffset b r < inner ℝ (diskNormal b r) (stereo x) := by
  rw [mem_ball]
  have hh := disk_equation x b r
  have hm : 0 < 1+‖x‖^2 := by positivity
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h'),
      mul_pos (sub_pos.mpr h) (by linarith [dist_nonneg (x := x) (y := b)] : 0 < r+dist x b)]
  · intro h
    have := mul_pos hm (sub_pos.mpr h)
    nlinarith [dist_nonneg (x := x) (y := b)]

theorem normal_length (b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ‖diskNormal b r‖^2 = (diskOffset b r)^2 + 4*r^2 := by
  simp [diskNormal, diskOffset, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

end Hynd
end

section
open Set Metric
namespace Hynd

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem disk_chain {U : Set Plane} (hc : IsCompact U) (hne : U.Nonempty) (hU : U ⊆ ball 0 1)
    {p : Plane} (hp : p ∈ ball 0 1) (hout : p ∉ U) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (r : ℝ) (b : ℕ → Plane), 0 < N ∧ 0 < r ∧ (N : ℝ)*r^2 < η ∧
      (∀ i < N, closedBall (b i) r ⊆ ball 0 1) ∧
      (∀ i < N, Disjoint (ball (b i) r) U) ∧
      (∀ i < N, ∀ j < N, i ≠ j → Disjoint (ball (b i) r) (ball (b j) r)) ∧
      (U ∩ closedBall (b 0) r).Nonempty ∧
      (∀ i, i+1 < N → (closedBall (b i) r ∩ closedBall (b (i+1)) r).Nonempty) ∧
      p ∈ closedBall (b (N-1)) r := by
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne
    (show ContinuousOn (fun y : Plane => dist p y) U by fun_prop)
  let d := dist p x
  have hd : 0 < d := dist_pos.mpr fun h => hout (h ▸ hx)
  let e := d⁻¹ • (p-x)
  have he : ‖e‖ = 1 := by simp [e, norm_smul, ← dist_eq_norm, ← show dist p x = d from rfl, d,
    dist_ne_zero.mpr (show p ≠ x from fun h => hout (h ▸ hx))]
  have hp' : x + d • e = p := by simp [e, smul_smul, hd.ne']
  let M := max ‖x‖ ‖p‖
  have hM : M < 1 := max_lt (by simpa using hU hx) (by simpa using hp)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (d / (1-M)) (d^2/η))
  have hN₁ := (le_max_left _ _).trans_lt hN
  have hN₂ := (le_max_right _ _).trans_lt hN
  have hNreal : (0 : ℝ) < N := (div_pos (sq_pos_of_pos hd) hη).trans hN₂
  have hNnat : 0 < N := by exact_mod_cast hNreal
  let r := d / (2 * N)
  have hr : 0 < r := by dsimp [r]; positivity
  have hel : (2*(N : ℝ))*r = d := by dsimp [r]; field_simp
  have hsize : (N : ℝ)*r^2 < η := by
    have H := (div_lt_iff₀ hη).1 hN₂
    have hlt : (N : ℝ)^2 * r^2 < η * N := by nlinarith [congrArg (· ^ 2) hel, sq_nonneg d]
    exact lt_of_mul_lt_mul_left (a := (N : ℝ)) (by nlinarith only [hlt]) hNreal.le
  have hmargin : r + M < 1 := by
    have H := (div_lt_iff₀ (sub_pos.mpr hM)).1 hN₁
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (show 1-M ≤ r by linarith) hNreal.le]
  let q := fun a : ℝ => x + a • e
  have hdist (a b : ℝ) : dist (q a) (q b) = |a-b| := by
    simp [q, dist_eq_norm, ← sub_smul, norm_smul, he]
  have hq (a : ℝ) (ha : 0 ≤ a) (had : a ≤ d) : ‖q a‖ ≤ M := by
    have heq : q a = (1-a/d) • x + (a/d) • p := by
      conv_rhs => rw [← hp']
      change x+a • e = _
      rw [smul_add, smul_smul (a/d) d, div_mul_cancel₀ _ hd.ne']
      module
    rw [heq]
    have hfrac : 0 ≤ a/d := div_nonneg ha hd.le
    have hfrac' : 0 ≤ 1-a/d := sub_nonneg.mpr ((div_le_one hd).2 had)
    calc
      _ ≤ _ := norm_add_le _ _
      _ = (1-a/d)*‖x‖ + a/d*‖p‖ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfrac, abs_of_nonneg hfrac']
      _ ≤ (1-a/d)*M + a/d*M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hfrac')
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hfrac)
      _ = M := by ring
  let s := fun i : ℕ => (2*(i : ℝ)+1)*r
  let b := fun i : ℕ => q (s i)
  have hs₀ (i : ℕ) : 0 ≤ s i := by dsimp [s]; positivity
  have hsr {i : ℕ} (hi : i < N) : r ≤ s i ∧ s i + r ≤ d := by
    have hin : (i : ℝ)+1 ≤ N := by exact_mod_cast hi
    dsimp [s]
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hr.le,
      mul_le_mul_of_nonneg_right hin hr.le]
  have sep {i j : ℕ} (hij : i < j) : r+r ≤ dist (b i) (b j) := by
    have hij' : (i : ℝ)+1 ≤ j := by exact_mod_cast hij
    change _ ≤ dist (q _) (q _)
    rw [hdist]
    have hh := mul_le_mul_of_nonneg_right hij' hr.le
    dsimp [s]
    apply le_trans _ (neg_le_abs _)
    linarith only [hh]
  refine ⟨N, r, b, hNnat, hr, hsize, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi y hy
    rw [mem_ball, dist_zero_right]
    have hby := hq (s i) (hs₀ i) (by linarith [(hsr hi).2])
    have hn := norm_le_norm_add_norm_sub (b i) y
    rw [norm_sub_rev (b i) y] at hn
    change dist y (b i) ≤ r at hy
    rw [dist_eq_norm] at hy
    change ‖b i‖ ≤ M at hby
    linarith
  · intro i hi
    apply disjoint_left.2
    intro y hy hyU
    have hm : d ≤ dist p y := hmin hyU
    have hpb : dist p (b i) = d-s i := by
      change dist p (q (s i)) = _
      rw [← hp', ← show q d = x+d • e from rfl, hdist, abs_of_nonneg (by linarith [(hsr hi).2])]
    have hh := dist_triangle p (b i) y
    change dist y (b i) < r at hy
    rw [dist_comm (b i) y, hpb] at hh
    linarith [(hsr hi).1]
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ball_disjoint_ball (sep h)
    · exact (ball_disjoint_ball (sep h)).symm
  · refine ⟨x, hx, ?_⟩
    change dist x (q (s 0)) ≤ r
    rw [← show q 0 = x by simp [q], hdist]
    simp [s, abs_of_pos hr]
  · intro i _
    refine ⟨q (s i + r), ?_, ?_⟩
    · change dist (q _) (q (s i)) ≤ r
      simp [hdist, abs_of_pos hr]
    · change dist (q _) (q (s (i+1))) ≤ r
      rw [hdist, show s i + r - s (i+1) = -r by simp [s]; ring, abs_neg, abs_of_pos hr]
  · change dist p (q (s (N-1))) ≤ r
    rw [← hp', ← show q d = x+d • e from rfl, hdist]
    have hn : ((N-1 : ℕ) : ℝ) = N-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [show d-s (N-1) = r by dsimp [s]; rw [hn]; linarith, abs_of_pos hr]

end Hynd
end

section
open Set Metric MeasureTheory
namespace Hynd

abbrev Disk := Plane × ℝ
def occupied (S : Set Disk) : Set Plane := {x | ∃ b ∈ S, x ∈ closedBall b.1 b.2}
def touching (S : Set Disk) (a b : Disk) : Prop :=
  a ∈ S ∧ b ∈ S ∧ (closedBall a.1 a.2 ∩ closedBall b.1 b.2).Nonempty
noncomputable def seed : Disk := (0, 1/8)
structure DiskStage (S : Set Disk) : Prop where
  finite : S.Finite
  start : seed ∈ S
  good : ∀ b ∈ S, 0 < b.2 ∧ closedBall b.1 b.2 ⊆ ball 0 1
  separate : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (ball a.1 a.2) (ball b.1 b.2)
  joined : ∀ b ∈ S, Relation.EqvGen (touching S) seed b
  area : volume (occupied S) < ENNReal.ofReal (Real.pi/2)

theorem occupied_mono : Monotone occupied := by
  rintro S T h x ⟨b, hb, hx⟩
  exact ⟨b, h hb, hx⟩

theorem touching_mono {S T : Set Disk} (h : S ⊆ T) :
    Relation.EqvGen (touching S) ≤ Relation.EqvGen (touching T) :=
  Relation.EqvGen.mono fun _ _ he => ⟨h he.1, h he.2.1, he.2.2⟩

theorem occupied_compact {S : Set Disk} (hs : S.Finite) : IsCompact (occupied S) := by
  have he : occupied S = ⋃ b ∈ S, closedBall b.1 b.2 := by ext; simp [occupied]
  rw [he]
  exact hs.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

theorem seed_stage : DiskStage {seed} := by
  refine ⟨finite_singleton _, mem_singleton _, ?_, ?_, ?_, ?_⟩
  · rintro b rfl
    exact ⟨by norm_num [seed], closedBall_subset_ball (by norm_num [seed])⟩
  · rintro a rfl b rfl h
    exact (h rfl).elim
  · rintro b rfl; exact .refl _
  · have he : occupied {seed} = closedBall (0 : Plane) (1/8) := by ext; simp [occupied, seed]
    rw [he, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.2
    nlinarith [Real.pi_pos]

theorem grow_stage {S : Set Disk} (h : DiskStage S) {p : Plane} (hp : p ∈ ball 0 1) :
    ∃ T : Set Disk, S ⊆ T ∧ DiskStage T ∧ p ∈ occupied T := by
  by_cases hm : p ∈ occupied S
  · exact ⟨S, Subset.rfl, h, hm⟩
  let V := occupied S
  have hV : V.Nonempty := ⟨0, seed, h.start, mem_closedBall_self (by norm_num [seed])⟩
  have hbound : V ⊆ ball 0 1 := fun _ ⟨b, hb, hx⟩ => (h.good b hb).2 hx
  have hfin : volume V ≠ ⊤ := (occupied_compact h.finite).measure_lt_top.ne
  let η := (Real.pi/2 - (volume V).toReal) / Real.pi
  have hsmall : (volume V).toReal < Real.pi/2 := by
    simpa [V, ENNReal.toReal_ofReal (show 0 ≤ Real.pi/2 by positivity)] using
      (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h.area
  have hη : 0 < η := div_pos (sub_pos.mpr hsmall) Real.pi_pos
  obtain ⟨N,r,b,hN,hr,hbudget,hinside,hold,hsep,hstart,hnext,hend⟩ :=
    disk_chain (occupied_compact h.finite) hV hbound hp hm hη
  let B := fun i : Fin N => (b i,r)
  let T := S ∪ range B
  have hST : S ⊆ T := subset_union_left
  have hBT (i : Fin N) : B i ∈ T := Or.inr ⟨i,rfl⟩
  have hclosed {a : Disk} (ha : a ∈ S) : ball a.1 a.2 ⊆ V :=
    fun x hx => ⟨a, ha, ball_subset_closedBall hx⟩
  have hfirst : Relation.EqvGen (touching T) seed (b 0,r) := by
    obtain ⟨x, ⟨a,ha,hxa⟩, hxb⟩ := hstart
    exact .trans _ a _ (touching_mono hST _ _ (h.joined a ha))
      (.rel _ _ ⟨hST ha, hBT ⟨0,hN⟩, x,hxa,hxb⟩)
  have hchain (i : ℕ) (hi : i < N) : Relation.EqvGen (touching T) seed (b i,r) := by
    induction i with
    | zero => exact hfirst
    | succ i ih =>
      have hi' : i < N := by omega
      exact .trans _ (b i,r) _ (ih hi')
        (.rel _ _ ⟨hBT ⟨i,hi'⟩, hBT ⟨i+1,hi⟩, hnext i hi⟩)
  refine ⟨T, hST, ⟨h.finite.union (finite_range B), hST h.start, ?_, ?_, ?_, ?_⟩,
    (show p ∈ occupied T from ⟨(b (N-1),r), hBT ⟨N-1, by omega⟩, hend⟩)⟩
  · rintro a (ha | ⟨i,rfl⟩)
    · exact h.good a ha
    · exact ⟨hr, hinside i i.isLt⟩
  · rintro a (ha | ⟨i,rfl⟩) a' (ha' | ⟨j,rfl⟩) hne
    · exact h.separate _ ha _ ha' hne
    · exact ((hold j j.isLt).mono_right (hclosed ha)).symm
    · exact (hold i i.isLt).mono_right (hclosed ha')
    · exact hsep i i.isLt j j.isLt fun he => hne (congrArg B (Fin.ext he))
  · rintro a (ha | ⟨i,rfl⟩)
    · exact touching_mono hST _ _ (h.joined a ha)
    · exact hchain i i.isLt
  · have hsub : occupied T ⊆ V ∪ ⋃ i : Fin N, closedBall (b i) r := by
      rintro x ⟨a, ha | ⟨i,rfl⟩, hx⟩
      · exact Or.inl ⟨a, ha, hx⟩
      · exact Or.inr (mem_iUnion.2 ⟨i,hx⟩)
    have harea : volume (occupied T) ≤ volume V + (N : ENNReal) *
        (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
      apply (measure_mono hsub).trans ((measure_union_le _ _).trans _)
      gcongr
      exact (measure_iUnion_le _).trans_eq (by simp [nsmul_eq_mul])
    refine harea.trans_lt ?_
    have hb' : (volume V).toReal + N * (r^2 * Real.pi) < Real.pi/2 := by
      have hh := (lt_div_iff₀ Real.pi_pos).1 hbudget
      linarith only [hh]
    have hell := ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (show 0 ≤ (volume V).toReal + N * (r^2 * Real.pi) by positivity) |>.2 hb'
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr.le] at hell
    exact hell

theorem exists_dense_packing :
    ∃ S : Set Disk, S.Countable ∧ seed ∈ S ∧
      (∀ b ∈ S, 0 < b.2 ∧ closedBall b.1 b.2 ⊆ ball 0 1) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (ball a.1 a.2) (ball b.1 b.2)) ∧
      (∀ b ∈ S, Relation.EqvGen (touching S) seed b) ∧
      ball 0 1 ⊆ closure (occupied S) ∧ volume (ball 0 1 \ occupied S) ≠ 0 := by
  classical
  let D := ball (0 : Plane) 1
  let _ : Nonempty D := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  obtain ⟨p, hp⟩ := TopologicalSpace.exists_dense_seq D
  let St := {S : Set Disk // DiskStage S}
  have grow (n : ℕ) (S : St) :
      ∃ T : St, S.1 ⊆ T.1 ∧ (p n).1 ∈ occupied T.1 := by
    obtain ⟨T, hm, ht, hpt⟩ := grow_stage S.2 (p n).2
    exact ⟨⟨T, ht⟩, hm, hpt⟩
  let stages : ℕ → St := Nat.rec ⟨{seed}, seed_stage⟩ fun n S => (grow n S).choose
  let F := fun n => (stages n).1
  have step (n : ℕ) : F n ⊆ F (n+1) ∧ (p n).1 ∈ occupied (F (n+1)) :=
    (grow n (stages n)).choose_spec
  have mono : Monotone F := monotone_nat_of_le_succ (fun n => (step n).1)
  let S := ⋃ n, F n
  have sub (n : ℕ) : F n ⊆ S := subset_iUnion F n
  have unite : occupied S = ⋃ n, occupied (F n) := by
    ext x
    constructor
    · rintro ⟨b,hb,hx⟩
      obtain ⟨n,hn⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨n,b,hn,hx⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.1 hx
      exact occupied_mono (sub n) hn
  refine ⟨S, countable_iUnion (fun n => (stages n).2.finite.countable),
    sub 0 (stages 0).2.start, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨n,hn⟩ := mem_iUnion.1 hb
    exact (stages n).2.good b hn
  · intro a ha b hb hne
    obtain ⟨i,hi⟩ := mem_iUnion.1 ha
    obtain ⟨j,hj⟩ := mem_iUnion.1 hb
    exact (stages (max i j)).2.separate a (mono (le_max_left _ _) hi)
      b (mono (le_max_right _ _) hj) hne
  · intro b hb
    obtain ⟨n,hn⟩ := mem_iUnion.1 hb
    exact touching_mono (sub n) _ _ ((stages n).2.joined b hn)
  · intro x hx
    apply closure_mono (s := Subtype.val '' range p) _ (mem_closure_image
      continuous_subtype_val.continuousAt (hp (⟨x,hx⟩ : D)))
    rintro y ⟨_,⟨n,rfl⟩,rfl⟩
    exact occupied_mono (sub (n+1)) (step n).2
  · have hm : volume (occupied S) ≤ ENNReal.ofReal (Real.pi/2) := by
      have hmon : Monotone (fun n => occupied (F n)) := occupied_mono.comp mono
      rw [unite, hmon.measure_iUnion]
      exact iSup_le fun n => (stages n).2.area.le
    intro hz
    have hu : D ⊆ occupied S ∪ (D \ occupied S) := by intro x hx; by_cases h : x ∈ occupied S <;> simp [hx,h]
    have hle : volume D ≤ volume (occupied S) + volume (D \ occupied S) :=
      (measure_mono hu).trans (measure_union_le _ _)
    change volume (D \ occupied S) = 0 at hz
    rw [hz, add_zero] at hle
    have hπ : ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (Real.pi/2) := by simpa [D] using hle.trans hm
    exact (not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (show 0 ≤ Real.pi/2 by positivity) |>.2 (half_lt_self Real.pi_pos))) hπ

end Hynd
end

section
open Set Metric
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem radius_lt_one {b : Disk} (hr : 0 < b.2) (hb : closedBall b.1 b.2 ⊆ ball 0 1) :
    b.2 < 1 := by
  let e : Plane := !₂[1,0]
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hnorm : ‖b.2 • e‖ = b.2 := by simp [he,norm_smul,abs_of_pos hr]
  have h₁ : b.1 + b.2 • e ∈ closedBall b.1 b.2 := by simp [mem_closedBall,hnorm]
  have h₂ : b.1 - b.2 • e ∈ closedBall b.1 b.2 := by simp [mem_closedBall,hnorm]
  have h3 := hb h₁
  have h4 := hb h₂
  rw [mem_ball,dist_zero_right] at h3 h4
  have heq : (b.1+b.2 • e) - (b.1-b.2 • e) = (2 : ℝ) • (b.2 • e) := by module
  have h := norm_sub_le (b.1+b.2 • e) (b.1-b.2 • e)
  rw [heq,norm_smul,hnorm] at h
  norm_num at h
  linarith

noncomputable def axis (b : Disk) : Space := ‖diskNormal b.1 b.2‖⁻¹ • diskNormal b.1 b.2

theorem normal_pos {b : Disk} (hr : 0 < b.2) : 0 < ‖diskNormal b.1 b.2‖ := by
  nlinarith [normal_length b.1 b.2,sq_nonneg (diskOffset b.1 b.2),sq_pos_of_pos hr,
    norm_nonneg (diskNormal b.1 b.2)]

theorem axis_norm {b : Disk} (hr : 0 < b.2) : ‖axis b‖ = 1 := by
  simp [axis,norm_smul,(normal_pos hr).ne']

noncomputable def diskParams (b : Disk) (hr : 0 < b.2) (hr' : b.2 < 1) : CapParams := by
  let n := ‖diskNormal b.1 b.2‖
  let k := diskOffset b.1 b.2 / (2*n)
  let d := b.2 / n
  have hn : 0 < n := normal_pos hr
  have off : 0 < diskOffset b.1 b.2 := by
    unfold diskOffset
    nlinarith [sq_nonneg ‖b.1‖,mul_pos (sub_pos.mpr hr') (by linarith : 0 < 1+b.2)]
  have hk : 0 < k := div_pos off (by positivity)
  have he : k^2 + d^2 = 1/4 := by
    dsimp only [k,d]
    field_simp [hn.ne']
    nlinarith only [normal_length b.1 b.2, show n^2 = ‖diskNormal b.1 b.2‖^2 from rfl]
  have hlt : 0 < 1-d^2 := by nlinarith [sq_nonneg k]
  exact ⟨k,d,√(1-d^2),hk,div_pos hr hn,Real.sqrt_pos.mpr hlt,he,
    by rw [Real.sq_sqrt hlt.le]; ring⟩

theorem chart_cap_le (b : Disk) (hr : 0 < b.2) (hr' : b.2 < 1) (p : Plane) :
    (2*(diskParams b hr hr').k ≤ height (axis b) (stereo p)) ↔ p ∈ closedBall b.1 b.2 := by
  rw [stereo_closed_disk _ _ hr.le]
  change 2*(diskOffset b.1 b.2/(2*‖diskNormal b.1 b.2‖)) ≤
    inner ℝ (‖diskNormal b.1 b.2‖⁻¹ • diskNormal b.1 b.2) (stereo p) ↔ _
  rw [real_inner_smul_left]
  field_simp [(normal_pos hr).ne']
  exact div_le_div_iff_of_pos_right (normal_pos hr)

theorem chart_cap_lt (b : Disk) (hr : 0 < b.2) (hr' : b.2 < 1) (p : Plane) :
    (2*(diskParams b hr hr').k < height (axis b) (stereo p)) ↔ p ∈ ball b.1 b.2 := by
  rw [stereo_open_disk _ _ hr]
  change 2*(diskOffset b.1 b.2/(2*‖diskNormal b.1 b.2‖)) <
    inner ℝ (‖diskNormal b.1 b.2‖⁻¹ • diskNormal b.1 b.2) (stereo p) ↔ _
  rw [real_inner_smul_left]
  field_simp [(normal_pos hr).ne']
  exact div_lt_div_iff_of_pos_right (normal_pos hr)

noncomputable def unproject (u : Space) : Plane := (1+u 2)⁻¹ • !₂[u 0,u 1]

theorem unproject_sq {u : Space} (hu : ‖u‖ = 1) (hz : 0 < 1 + u 2) :
    ‖unproject u‖^2 = (1-u 2)/(1+u 2) := by
  have hh := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at hh
  simp [unproject, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  field_simp [hz.ne']
  nlinarith

theorem stereo_unproject {u : Space} (hu : ‖u‖ = 1) (hz : 0 < 1+u 2) :
    stereo (unproject u) = u := by
  have hh := unproject_sq hu hz
  have hd : 1+‖unproject u‖^2 = 2/(1+u 2) := by rw [hh]; field_simp [hz.ne']; ring
  unfold stereo
  rw [hd,hh]
  ext i
  fin_cases i <;> simp [unproject] <;> field_simp [hz.ne']
  all_goals ring

theorem stereo_north {p : Plane} (hp : p ∈ ball 0 1) : 0 < stereo p 2 := by
  change 0 < (1+‖p‖^2)⁻¹*(1-‖p‖^2)
  rw [mem_ball,dist_zero_right] at hp
  exact mul_pos (inv_pos.mpr (by positivity)) (by nlinarith [norm_nonneg p])

theorem cap_has_chart (b : Disk) (hr : 0 < b.2) (hr' : b.2 < 1) {u : Space} (hu : ‖u‖ = 1)
    (hcap : 2*(diskParams b hr hr').k ≤ height (axis b) u) :
    ∃ p ∈ closedBall b.1 b.2, stereo p = u := by
  have hh := EuclideanSpace.real_norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at hh
  have hz : 0 < 1+u 2 := by
    by_contra! h
    have hu₂ : u 2 = -1 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
    rw [hu₂] at hh
    have hu₀ : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
    have hu₁ : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
    change 2*(diskOffset b.1 b.2/(2*‖diskNormal b.1 b.2‖)) ≤
      inner ℝ (‖diskNormal b.1 b.2‖⁻¹ • diskNormal b.1 b.2) u at hcap
    rw [real_inner_smul_left] at hcap
    have hn := normal_pos hr
    field_simp [hn.ne'] at hcap
    simp [diskNormal,diskOffset,PiLp.inner_apply,Fin.sum_univ_three,hu₀,hu₁,hu₂] at hcap
    linarith
  have he := stereo_unproject hu hz
  exact ⟨unproject u,(chart_cap_le b hr hr' _).1 (by simpa only [he] using hcap),he⟩

end Hynd
end

section
open Set Metric MeasureTheory MeasureTheory.Measure
open OMA.S_arxiv_2501_16940

namespace Hynd

noncomputable def chart (x : Space) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ( (‖x‖+x 2)⁻¹ • !₂[x 0, x 1], ‖x‖ )

theorem chart_den (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ‖t • stereo p‖ + (t • stereo p) 2 = 2*t/(1+‖p‖^2) := by
  rw [norm_smul, stereo_norm, Real.norm_eq_abs, abs_of_pos ht, mul_one]
  change t+t*((1+‖p‖^2)⁻¹*(1-‖p‖^2)) = _
  field_simp [show 1+‖p‖^2 ≠ 0 by positivity]
  ring

theorem chart_radial (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    chart (t • stereo p) = (p,t) := by
  have he : ‖t • stereo p‖ = t := by simp [norm_smul, stereo_norm, abs_of_pos ht]
  apply Prod.ext
  · ext i
    unfold chart
    rw [chart_den p ht]
    fin_cases i <;> simp [stereo, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [ht.ne', show 1+‖p‖^2 ≠ 0 by positivity]
  · exact he

theorem chart_differentiable {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ chart (t • stereo p) := by
  let u := t • stereo p
  have he : ‖u‖ = t := by simp [u, norm_smul, stereo_norm, abs_of_pos ht]
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (he ▸ ht.ne')
  have dn := differentiableAt_id.norm ℝ hne
  have co (i : Fin 3) : Differentiable ℝ (fun x : Space => x i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiable
  have hden : ‖u‖+u 2 ≠ 0 := by
    change ‖t • stereo p‖ + (t • stereo p) 2 ≠ 0
    rw [chart_den p ht]
    positivity
  apply DifferentiableAt.prodMk _ dn
  apply ((dn.add ((co 2) u)).inv hden).smul
  apply (differentiableAt_piLp _).2
  intro i
  fin_cases i
  · exact (co 0) u
  · exact (co 1) u

def shell (S : Set (EuclideanSpace ℝ (Fin 2))) : Set Space :=
  {u | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) 1, u = t • stereo p}

theorem shell_mem {S : Set (EuclideanSpace ℝ (Fin 2))} {x : Space} (hx : x ∈ shell S) :
    x ∈ ball 0 1 ∧ x ≠ 0 := by
  obtain ⟨p, _, t, ht, rfl⟩ := hx
  have hn : ‖t • stereo p‖ = t := by simp [norm_smul, abs_of_pos ht.1, stereo_norm]
  exact ⟨by simpa only [mem_ball, dist_zero_right, hn] using ht.2,
    norm_ne_zero_iff.mp (hn.trans_ne ht.1.ne')⟩

theorem shell_positive {S : Set (EuclideanSpace ℝ (Fin 2))} (hs : volume S ≠ 0) :
    volume (shell S) ≠ 0 := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] Space :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc : DifferentiableOn ℝ (L ∘ chart) (shell S) := by
    rintro x ⟨p, hp, t, ht, rfl⟩
    exact (L.differentiableAt.comp _ (chart_differentiable ht.1)).differentiableWithinAt
  intro hz
  have him := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hc hz
  let _ : IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
    rw [volume_eq_prod]
    infer_instance
  let _ : IsAddHaarMeasure (volume.map L) := L.isAddHaarMeasure_map volume
  have hac : (volume.map L) ≪ (volume : Measure Space) := absolutelyContinuous_isAddHaarMeasure
    (volume.map L) (volume : Measure Space)
  have hp := hac him
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [hme.map_apply] at hp
  have hsub : S ×ˢ Ioo (0 : ℝ) 1 ⊆ L ⁻¹' ((L ∘ chart) '' shell S) := by
    rintro ⟨p,t⟩ ⟨hp, ht⟩
    exact ⟨t • stereo p, ⟨p, hp, t, ht, rfl⟩, congrArg L (chart_radial p ht.1)⟩
  have h := measure_mono_null hsub hp
  rw [volume_eq_prod, prod_prod, Real.volume_Ioo] at h
  simp [hs] at h

end Hynd
end

section
open Set Filter Metric MeasureTheory
open scoped Topology Pointwise
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem ae_full_tangent (S : Set Space) :
    ∀ᵐ x ∂volume.restrict S, tangentConeAt ℝ S x = univ := by
  have hd := ae_all_iff.2 (fun n : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S (n : ℝ))
  filter_upwards [hd] with x hx
  apply eq_univ_of_forall
  intro v
  rw [Metric.nhds_basis_ball.tangentConeAt_eq_biInter_closure]
  simp only [mem_iInter]
  intro R hR
  apply Metric.mem_closure_iff.2
  intro ε hε
  let e := ε / 2
  have he : 0 < e := half_pos hε
  obtain ⟨n, hn⟩ := exists_nat_ge (‖v‖ / e)
  have hn' := (div_le_iff₀ he).1 hn
  have tlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lim : Tendsto (fun t : ℝ => t * e) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa using tlim.mul_const e,
      tpos.mono fun t ht => mul_pos ht he⟩
  have center : ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ closedBall (x + t • v) (n * (t * e)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mem_closedBall, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_left hn' ht.le]
  have hlim := hx n (fun t : ℝ => x + t • v) (fun t : ℝ => t * e) lim center
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (e + ‖v‖) < R := by
    apply (show Tendsto (fun t : ℝ => t * (e + ‖v‖)) (𝓝[>] 0) (𝓝 0) by
      simpa using tlim.mul_const (e + ‖v‖)).eventually_lt_const hR
  obtain ⟨t, hpos, ht, hsmall⟩ := (hlim.eventually_ne (by simp : (1 : ENNReal) ≠ 0) |>.and
    (tpos.and small)).exists
  have ht' : 0 < t := ht
  have hne : (S ∩ closedBall (x + t • v) (t * e)).Nonempty := by
    by_contra! h
    simp [h] at hpos
  obtain ⟨y, hyS, hyd⟩ := hne
  have hyd' : ‖(y - x) - t • v‖ ≤ t * e := by
    simpa [mem_closedBall, dist_eq_norm, sub_sub] using hyd
  have hnorm : ‖y - x‖ < R := calc
    ‖y - x‖ ≤ ‖y - x - t • v‖ + ‖t • v‖ := by
      simpa using norm_add_le (y - x - t • v) (t • v)
    _ ≤ t * e + t * ‖v‖ := by simpa [norm_smul, abs_of_pos ht'] using hyd'
    _ < R := by linarith only [hsmall, mul_add t e ‖v‖]
  refine ⟨t⁻¹ • (y - x), ⟨t⁻¹, mem_univ _, y - x, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · simpa [mem_ball, dist_eq_norm] using hnorm
  · simpa using hyS
  · rw [dist_comm, dist_eq_norm, ← inv_smul_smul₀ ht'.ne' v, ← smul_sub]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht')]
    calc
      _ ≤ t⁻¹ * (t * e) := mul_le_mul_of_nonneg_left hyd' (inv_nonneg.mpr ht'.le)
      _ = e := by field_simp
      _ < ε := half_lt_self hε

theorem ae_uniqueDiff (S : Set Space) :
    ∀ᵐ x ∂volume.restrict S, UniqueDiffWithinAt ℝ S x := by
  filter_upwards [ae_full_tangent S] with x hx
  exact ⟨by simp [hx], mem_closure_of_nonempty_tangentConeAt (hx ▸ univ_nonempty)⟩

end Hynd
end

section
open Set Filter Metric MeasureTheory
open scoped Topology Pointwise
open OMA.S_arxiv_2501_16940

namespace Hynd

noncomputable def ballGradient (u : Space) : Space →L[ℝ] ℝ :=
  (2 * ‖u‖)⁻¹ • innerSL ℝ u

theorem halfNorm_derivative {u : Space} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Space => ‖x‖ / 2) (ballGradient u) u := by
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.sqrt
    (by simpa using hu)).const_smul (2 : ℝ)⁻¹
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have he : (2 : ℝ)⁻¹ • ((1 / (2 * ‖u‖)) • (2 • innerSL ℝ u)) = ballGradient u := by
    ext x
    simp only [ballGradient, smul_apply, smul_eq_mul, two_smul,
      add_apply]
    ring
  rw [he] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    change ‖x‖ / 2 = 2⁻¹ * ‖x‖
    ring)

theorem ballGradient_diff {u : Space} (hu : u ≠ 0) :
    DifferentiableAt ℝ ballGradient u := by
  unfold ballGradient
  exact (((differentiableAt_id.norm ℝ hu).const_mul 2).inv
    (by simpa using hu)).smul (innerSL ℝ (E := Space)).differentiableAt

theorem ballGradient_tangent {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : fderiv ℝ ballGradient u v v = 1/2 := by
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  let k := fun x : Space => (2 * ‖x‖)⁻¹
  have hk : DifferentiableAt ℝ k u :=
    ((differentiableAt_id.norm ℝ hne).const_mul 2).inv (by simp [hu])
  have hd := hk.hasFDerivAt.smul ((innerSL ℝ (E := Space)).hasFDerivAt (x := u))
  have he : fderiv ℝ ballGradient u = _ := hd.fderiv
  rw [he]
  change k u * inner ℝ v v + fderiv ℝ k u v * inner ℝ u v = 1/2
  simp [k, hu, huv, hv]

theorem residual_obstruction {K : Set Space} (hw : widthOne K) {E : Set Space}
    (hball : E ⊆ ball 0 1) (hpos : volume E ≠ 0) (hn : ∀ x ∈ E, x ≠ 0)
    (he : ∀ x ∈ E, support K x = ‖x‖ / 2) :
    ¬ ∀ᵐ x ∂volume.restrict (ball (0 : Space) 1),
      x ≠ 0 ∧ boundaryRadius K (‖x‖⁻¹ • x) := by
  intro hall
  let T := {x ∈ E | UniqueDiffWithinAt ℝ E x}
  have htpos : volume T ≠ 0 := by
    intro ht
    have hnot : ∀ᵐ x ∂volume, x ∉ T := by simpa [ae_iff] using ht
    obtain ⟨x, hx, hd, hnT⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
      ((ae_uniqueDiff E).and (ae_restrict_of_ae hnot))
    exact hnT ⟨hx, hd⟩
  have hTb : T ⊆ ball 0 1 := fun _ h => hball h.1
  obtain ⟨x, hx, hd, hx₀, hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htpos
    ((ae_uniqueDiff T).and (ae_restrict_of_ae_restrict_of_subset hTb hall))
  let r := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx₀)
  have he' : EqOn (support K) (fun u : Space => ‖u‖ / 2) (r • E) := by
    rintro _ ⟨y, hy, rfl⟩
    change support K (r • y) = ‖r • y‖ / 2
    rw [support_smul hw.1 (hw.2.2.1.mono interior_subset) hr.le, he y hy,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    ring
  have hg : EqOn (fderiv ℝ (support K)) ballGradient (r • T) := by
    rintro _ ⟨y, ⟨hy, hdy⟩, rfl⟩
    have hne : r • y ≠ 0 := smul_ne_zero hr.ne' (hn y hy)
    exact (hdy.smul hr.ne').eq (support_differentiableAt hw hne).hasFDerivAt.hasFDerivWithinAt
      ((halfNorm_derivative hne).hasFDerivWithinAt.congr he' (he' ⟨y, hy, rfl⟩))
  have hne : r • x ≠ 0 := smul_ne_zero hr.ne' hx₀
  obtain ⟨hb₁, v, hv, huv, hq⟩ := hb
  have h2 := (hd.smul hr.ne').eq hb₁.hasFDerivAt.hasFDerivWithinAt
    ((ballGradient_diff hne).hasFDerivAt.hasFDerivWithinAt.congr hg (hg ⟨x, hx, rfl⟩))
  change fderiv ℝ (fderiv ℝ (support K)) (r • x) v v = 0 ∨
    fderiv ℝ (fderiv ℝ (support K)) (r • x) v v = 1 at hq
  have hunit : ‖r • x‖ = 1 := by simp [r, norm_smul, hx₀]
  rw [h2, ballGradient_tangent hunit hv huv] at hq
  norm_num at hq

end Hynd
end

section
open Set Metric MeasureTheory
open OMA.S_arxiv_2501_16940

namespace Hynd

def PackedProfile (H : Space → ℝ) (c : Space) (E : Set Space) : Prop :=
  (∀ a : ℝ, 0 ≤ a → ∀ u, H (a • u) = a * H u) ∧
  (∀ x y, H (x+y) ≤ H x + H y) ∧
  (∀ u, H u + H (-u) = ‖u‖) ∧
  (∃ a : ℝ, 0 < a ∧ ∀ u, a * ‖u‖ ≤ H u) ∧
  Dense {u : Space | u ≠ 0 ∧ Relation.EqvGen (Edge H) c u} ∧
  E ⊆ ball 0 1 ∧ volume E ≠ 0 ∧ (∀ x ∈ E, x ≠ 0) ∧ (∀ x ∈ E, H x = ‖x‖ / 2)

theorem counterexample_of_profile {H : Space → ℝ} {c : Space} {E : Set Space}
    (h : PackedProfile H c E) :
    ∃ K : Set Space, widthOne K ∧ extreme K ∧
      ¬ ∀ᵐ x ∂volume.restrict (ball (0 : Space) 1),
        x ≠ 0 ∧ boundaryRadius K (‖x‖⁻¹ • x) := by
  obtain ⟨hh, ha, hw, ⟨a, hap, hal⟩, hdense, hb, hpos, hn, he⟩ := h
  obtain ⟨hw', hs⟩ := realize_support H hh ha hw hap hal
  refine ⟨body H, hw', extreme_of_dense_edges (c := c) (by simpa only [hs] using hdense),
    residual_obstruction hw' hb hpos hn ?_⟩
  simpa only [hs] using he

end Hynd
end

section
open Set Metric MeasureTheory
open OMA.S_arxiv_2501_16940

namespace Hynd

structure PackingFamily where
  disks : Set Disk
  start : seed ∈ disks
  good : ∀ b ∈ disks, 0 < b.2 ∧ closedBall b.1 b.2 ⊆ ball 0 1
  separate : ∀ a ∈ disks, ∀ b ∈ disks, a ≠ b → Disjoint (ball a.1 a.2) (ball b.1 b.2)
  joined : ∀ b ∈ disks, Relation.EqvGen (touching disks) seed b
  cover : ball 0 1 ⊆ closure (occupied disks)
  area : volume (ball 0 1 \ occupied disks) ≠ 0

noncomputable def packingFamily : PackingFamily := by
  let S := exists_dense_packing.choose
  have h := exists_dense_packing.choose_spec
  exact ⟨S,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

namespace PackingFamily

variable (f : PackingFamily)

noncomputable def params (i : f.disks) := diskParams i.1 (f.good i.1 i.2).1
  (radius_lt_one (f.good i.1 i.2).1 (f.good i.1 i.2).2)

noncomputable def center (i : f.disks) := axis i.1
noncomputable def H := fullProfile f.params f.center
noncomputable def Hn := finiteProfile f.params f.center
def residual := shell (ball 0 1 \ occupied f.disks)

theorem center_unit (i : f.disks) : ‖f.center i‖=1 := axis_norm (f.good i.1 i.2).1

theorem stereo_injective : Function.Injective stereo := by
  intro p q he
  have h₁ := chart_radial p (t := 1) zero_lt_one
  have h₂ := chart_radial q (t := 1) zero_lt_one
  rw [he] at h₁
  exact congrArg Prod.fst (h₁.symm.trans h₂)

theorem bump_disk (i : f.disks) {x : Space} (hx : bump (f.params i) (f.center i) x ≠ 0) :
    ∃ p ∈ ball i.1.1 i.1.2, stereo p = ‖x‖⁻¹ • x ∧ 0 < x 2 := by
  have hne : x ≠ 0 := by
    rintro rfl
    simp [bump,height,northInner] at hx
  have hn := norm_pos_iff.mpr hne
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by simp [u,norm_smul,hne]
  have he : ‖x‖ • u=x := by simp [u,smul_smul,hn.ne']
  have hb : bump (f.params i) (f.center i) u ≠ 0 := by
    intro hb; apply hx
    calc
      _ = bump (f.params i) (f.center i) (‖x‖ • u) := congrArg _ he.symm
      _ = 0 := by rw [bump_smul _ _ _ hn.le,hb,mul_zero]
  have hout := bump_outside _ (f.center_unit i) hb
  rw [hu,mul_one] at hout
  obtain ⟨p,hp,hu'⟩ := cap_has_chart i.1 (f.good i.1 i.2).1
    (radius_lt_one (f.good i.1 i.2).1 (f.good i.1 i.2).2) hu hout.le
  have hp' : p ∈ ball i.1.1 i.1.2 := (chart_cap_lt i.1 (f.good i.1 i.2).1 (radius_lt_one (f.good i.1 i.2).1 (f.good i.1 i.2).2) _).1 (by simpa only [hu',params,center] using hout)
  refine ⟨p,hp',hu',?_⟩
  have hz := stereo_north ((f.good i.1 i.2).2 hp)
  rw [hu'] at hz
  calc
    0 < ‖x‖ * u 2 := mul_pos hn hz
    _ = x 2 := congrArg (fun y : Space => y 2) he

theorem corrections_separate (x : Space) (i j : f.disks)
    (hi : correction (f.params i) (f.center i) x ≠ 0)
    (hj : correction (f.params j) (f.center j) x ≠ 0) : i=j := by
  have same {y : Space} {a b : f.disks} (ha : bump (f.params a) (f.center a) y ≠ 0)
      (hb : bump (f.params b) (f.center b) y ≠ 0) : a=b := by
    obtain ⟨p,hp,he,_⟩ := f.bump_disk a ha
    obtain ⟨q,hq,he',_⟩ := f.bump_disk b hb
    have := stereo_injective (he.trans he'.symm)
    subst q
    by_contra hn
    exact disjoint_left.1 (f.separate _ a.2 _ b.2 (fun h => hn (Subtype.ext h))) hp hq
  have opp {y : Space} {a b : f.disks} (ha : bump (f.params a) (f.center a) y ≠ 0)
      (hb : bump (f.params b) (f.center b) (-y) ≠ 0) : False := by
    obtain ⟨_,_,_,hp⟩ := f.bump_disk _ ha
    obtain ⟨_,_,_,hq⟩ := f.bump_disk _ hb
    change 0 < -(y 2) at hq
    linarith
  have split' (a : f.disks) (h : correction (f.params a) (f.center a) x ≠ 0) :
      bump (f.params a) (f.center a) x ≠ 0 ∨ bump (f.params a) (f.center a) (-x) ≠ 0 := by
    by_contra! h'; exact h (by simp [correction,h'.1,h'.2])
  rcases split' i hi with h | h <;> rcases split' j hj with h' | h'
  · exact same h h'
  · exact (opp h h').elim
  · exact (opp h' h).elim
  · exact same h h'

theorem H_residual {x : Space} (hx : x ∈ f.residual) : f.H x = ‖x‖/2 := by
  obtain ⟨p,⟨hp,hout⟩,t,ht,rfl⟩ := hx
  have hbase (i : f.disks) : correction (f.params i) (f.center i) (stereo p) = 0 := by
    have h₁ : bump (f.params i) (f.center i) (stereo p) = 0 := by
      by_contra hn
      obtain ⟨q,hq,he,_⟩ := f.bump_disk i hn
      rw [stereo_norm,inv_one,one_smul] at he
      have := stereo_injective he
      subst q
      exact hout ⟨i.1,i.2,ball_subset_closedBall hq⟩
    have h₂ : bump (f.params i) (f.center i) (-stereo p) = 0 := by
      by_contra hn
      obtain ⟨_,_,_,hz⟩ := f.bump_disk i hn
      change 0 < -(stereo p 2) at hz
      linarith [stereo_north hp]
    simp [correction,h₁,h₂]
  simp [H,fullProfile,correction_smul _ _ _ ht.1.le,hbase]

theorem counterexample (subadd : ∀ F x y, f.Hn F (x+y) ≤ f.Hn F x + f.Hn F y)
    (reach : Dense {u : Space | u ≠ 0 ∧ Relation.EqvGen (Edge f.H) (axis seed) u}) :
    ∃ K : Set Space, widthOne K ∧ extreme K ∧
      ¬ ∀ᵐ x ∂volume.restrict (ball (0 : Space) 1),
        x ≠ 0 ∧ boundaryRadius K (‖x‖⁻¹ • x) := by
  have hl := finite_lower f.params f.center f.center_unit f.corrections_separate
  obtain ⟨hh,ha,hw,hl'⟩ := full_laws f.params f.center f.corrections_separate hl subadd
  apply counterexample_of_profile (H := f.H) (c := axis seed) (E := f.residual)
  exact ⟨hh,ha,hw,⟨1/10,by norm_num,hl'⟩,reach,fun _ hx => (shell_mem hx).1,
    shell_positive f.area,fun _ hx => (shell_mem hx).2,fun _ hx => f.H_residual hx⟩

end PackingFamily
end Hynd
end

section
open Set Metric Filter
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd

theorem stereo_continuous : Continuous stereo := by
  unfold stereo
  apply Continuous.fun_smul
  · exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun x => by change 1 + ‖x‖^2 ≠ 0; positivity)
  · apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

namespace PackingFamily

variable (f : PackingFamily)

theorem H_hom (a : ℝ) (ha : 0 ≤ a) (x : Space) : f.H (a • x) = a * f.H x := by
  classical
  have s := stabilizes f.params f.center f.corrections_separate
  obtain ⟨F,h₁,h₂⟩ := ((s (a • x)).and (s x)).exists
  exact h₁.symm.trans ((finite_hom _ _ _ _ ha).trans (congrArg (a * ·) h₂))

theorem H_width (x : Space) : f.H x + f.H (-x) = ‖x‖ := by
  classical
  have s := stabilizes f.params f.center f.corrections_separate
  obtain ⟨F,h₁,h₂⟩ := ((s x).and (s (-x))).exists
  exact (congrArg₂ (· + ·) h₁ h₂).symm.trans (finite_width _ _ _ _)

theorem H_on_cap (i : f.disks) (x : Space) (hcap : 2*(f.params i).k*‖x‖ ≤ height (f.center i) x) :
    f.H x = ‖x‖/2 + bump (f.params i) (f.center i) x := by
  classical
  by_cases hx : x=0
  · subst x
    simp [H,fullProfile,correction,bump,height,northInner]
  have hn := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by simp [u,norm_smul,hx]
  have he : ‖x‖ • u=x := by simp [u,smul_smul,hn.ne']
  have hu' : 2*(f.params i).k ≤ height (f.center i) u := by
    change _ ≤ inner ℝ (f.center i) (‖x‖⁻¹ • x)
    rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hn]
    exact hcap
  have good := f.good _ i.2
  obtain ⟨p,hp,hpu⟩ := cap_has_chart i.1 good.1 (radius_lt_one good.1 good.2) hu hu'
  have hz : 0 < x 2 := by
    have hh := stereo_north (good.2 hp)
    rw [hpu] at hh
    exact (mul_pos hn hh).trans_eq (congrArg (fun y : Space => y 2) he)
  have noSouth (j : f.disks) : bump (f.params j) (f.center j) (-x) = 0 := by
    by_contra hb
    obtain ⟨_,_,_,hz'⟩ := f.bump_disk _ hb
    change 0 < -(x 2) at hz'; linarith
  have inactive (j : f.disks) (hj : j ≠ i) : correction (f.params j) (f.center j) x = 0 := by
    rw [correction,noSouth,sub_zero]
    by_contra hb
    obtain ⟨q,hq,hqu,_⟩ := f.bump_disk _ hb
    have eqp := stereo_injective (hqu.trans hpu.symm)
    subst q
    have hd := (f.separate _ i.2 _ j.2 (fun h => hj (Subtype.ext h.symm))).closure_left isOpen_ball
    rw [closure_ball _ good.1.ne'] at hd
    exact disjoint_left.1 hd hp hq
  obtain ⟨F,hF,hi⟩ := ((stabilizes f.params f.center f.corrections_separate x).and
    (Filter.eventually_finset_mem_atTop i)).exists
  change fullProfile _ _ x = _
  rw [← hF,finiteProfile,Finset.sum_eq_single_of_mem i hi (fun j _ hj => inactive j hj),
    correction,noSouth,sub_zero]

theorem center_reaches (i : f.disks) {x : Space} (hx : x ≠ 0)
    (hcap : 2*(f.params i).k*‖x‖ ≤ height (f.center i) x) :
    Relation.EqvGen (Edge f.H) (f.center i) x :=
  cap_connected _ (f.center_unit i) f.H f.H_hom f.H_width (f.H_on_cap i) hx hcap

theorem seed_center (i : f.disks) : Relation.EqvGen (Edge f.H) (axis seed) (f.center i) := by
  have pair {a b : Disk} (h : touching f.disks a b) : Relation.EqvGen (Edge f.H) (axis a) (axis b) := by
    obtain ⟨ha,hb,p,hpa,hpb⟩ := h
    have hne : stereo p ≠ 0 := norm_ne_zero_iff.mp ((stereo_norm p).trans_ne one_ne_zero)
    have hA := (chart_cap_le a (f.good a ha).1 (radius_lt_one (f.good a ha).1 (f.good a ha).2) p).2 hpa
    have hB := (chart_cap_le b (f.good b hb).1 (radius_lt_one (f.good b hb).1 (f.good b hb).2) p).2 hpb
    have ra := f.center_reaches ⟨a,ha⟩ hne (by simpa only [stereo_norm,mul_one,params,center] using hA)
    have rb := f.center_reaches ⟨b,hb⟩ hne (by simpa only [stereo_norm,mul_one,params,center] using hB)
    exact .trans _ _ _ ra (.symm _ _ rb)
  have mapPath {a b : Disk} (h : Relation.EqvGen (touching f.disks) a b) :
      Relation.EqvGen (Edge f.H) (axis a) (axis b) := by
    induction h with
    | rel _ _ h => exact pair h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact mapPath (f.joined i.1 i.2)

theorem reachable_dense : Dense {x : Space | x ≠ 0 ∧ Relation.EqvGen (Edge f.H) (axis seed) x} := by
  let D := {x : Space | x ≠ 0 ∧ Relation.EqvGen (Edge f.H) (axis seed) x}
  have radial {t : ℝ} (ht : t ≠ 0) {p : Plane} (hp : p ∈ occupied f.disks) :
      t • stereo p ∈ D := by
    obtain ⟨b,hb,hp⟩ := hp
    let i : f.disks := ⟨b,hb⟩
    have hne : stereo p ≠ 0 := norm_ne_zero_iff.mp ((stereo_norm p).trans_ne one_ne_zero)
    have hcap := (chart_cap_le b (f.good b hb).1 (radius_lt_one (f.good b hb).1 (f.good b hb).2) p).2 hp
    have hr := f.center_reaches i hne (by simpa only [i,stereo_norm,mul_one,params,center] using hcap)
    have base := Relation.EqvGen.trans _ _ _ (f.seed_center i) hr
    have pos (a : ℝ) (ha : 0 < a) : Relation.EqvGen (Edge f.H) (axis seed) (a • stereo p) := by
      refine .trans _ _ _ base (.rel _ _ ⟨hne,smul_ne_zero ha.ne' hne,Or.inr ?_⟩)
      rw [show stereo p + a • stereo p = (1+a) • stereo p by module, f.H_hom _ (by linarith),f.H_hom _ ha.le]
      ring
    refine ⟨smul_ne_zero ht hne,?_⟩
    rcases lt_or_gt_of_ne ht with h | h
    · exact .trans _ _ _ (pos (-t) (neg_pos.mpr h))
        (.rel _ _ ⟨smul_ne_zero (neg_ne_zero.mpr ht) hne,smul_ne_zero ht hne,Or.inl (by simp)⟩)
    · exact pos _ h
  have closedRay {p : Plane} (hp : p ∈ ball 0 1) {t : ℝ} (ht : t ≠ 0) :
      t • stereo p ∈ closure D := by
    have hm := mem_closure_image (stereo_continuous.const_smul t).continuousAt (f.cover hp)
    apply closure_mono (s := (fun q => t • stereo q) '' occupied f.disks) _ hm
    rintro _ ⟨q,hq,rfl⟩; exact radial ht hq
  have north {x : Space} (hz : 0 < x 2) : ∀ t : ℝ, t ≠ 0 → t • x ∈ closure D := by
    have hx : x ≠ 0 := by rintro rfl; simp at hz
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖=1 := by simp [u,norm_smul,hx]
    have hn := norm_pos_iff.mpr hx
    have huz : 0 < u 2 := mul_pos (inv_pos.mpr hn) hz
    have hp : unproject u ∈ ball 0 1 := by
      rw [mem_ball,dist_zero_right]
      have h := unproject_sq hu (by linarith)
      have hh : (1-u 2)/(1+u 2)<1 := (div_lt_one (by linarith)).2 (by linarith)
      nlinarith
    intro t ht
    have h := closedRay hp (mul_ne_zero ht hn.ne')
    rw [stereo_unproject hu (by linarith)] at h
    simpa [u,smul_smul,mul_assoc,hn.ne'] using h
  intro x
  rcases lt_trichotomy (x 2) 0 with hz | hz | hz
  · have hh := north (x := -x) (neg_pos.mpr hz) (-1) (by norm_num)
    simpa using hh
  · let e : Space := !₂[0,0,1]
    have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e ∈ closure D := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      have hh : 0 < (x+t • e) 2 := by change 0 < x 2 + t*1; linarith
      simpa using north hh 1 one_ne_zero
    apply isClosed_closure.mem_of_tendsto _ hn
    have h : Tendsto (fun t : ℝ => x+t • e) (𝓝[>] 0) (𝓝 (x+(0 : ℝ) • e)) :=
      (show Continuous (fun t : ℝ => x+t • e) by fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  · simpa using north hz 1 one_ne_zero

end PackingFamily
end Hynd
end

section
open Set Metric Filter
open scoped Topology
open OMA.S_arxiv_2501_16940

namespace Hynd.PackingFamily

variable (f : PackingFamily)

theorem corr_cont (i : f.disks) : Continuous (correction (f.params i) (f.center i)) :=
  (continuous_bump _ (f.center_unit i)).sub ((continuous_bump _ (f.center_unit i)).comp continuous_neg)

theorem Hn_cont (F : Finset f.disks) : Continuous (f.Hn F) :=
  (continuous_norm.div_const 2).add (continuous_finsetSum _ fun i _ => f.corr_cont i)

theorem Hn_eq_single (F : Finset f.disks) {i : f.disks} (hi : i ∈ F) {x : Space}
    (h : correction (f.params i) (f.center i) x ≠ 0) :
    f.Hn F x = single (f.params i) (f.center i) x := by
  classical
  unfold Hn finiteProfile single
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
    by_contra fun hn => hj (f.corrections_separate x j i hn h))]

theorem Hn_unit_support (F : Finset f.disks) {u : Space} (hu : ‖u‖=1) :
    ∃ p : Space, inner ℝ p u = f.Hn F u ∧ ∀ᶠ y in 𝓝 u, inner ℝ p y ≤ f.Hn F y := by
  classical
  have data (i : f.disks) := signed_support (f.params i) (f.center_unit i) hu
  by_cases hh : ∃ i ∈ F, correction (f.params i) (f.center i) u ≠ 0
  · obtain ⟨i,hi,hne⟩ := hh
    obtain ⟨p,_,h⟩ := data i
    refine ⟨p,?_,?_⟩
    · obtain ⟨hl,hr⟩ := h.self_of_nhds
      rw [inner_sub_left,real_inner_self_eq_norm_sq,hu] at hr
      rw [f.Hn_eq_single F hi hne]
      linarith
    · have hne' := (f.corr_cont i).continuousAt.eventually_ne hne
      filter_upwards [h,hne'] with y hy hy'
      rw [f.Hn_eq_single F hi hy']
      exact hy.1
  · push Not at hh
    let p := (1/2 : ℝ) • u
    have hh' (i : f.disks) (hi : i ∈ F) : ∀ᶠ y in 𝓝 u, inner ℝ p y ≤ single (f.params i) (f.center i) y := by
      obtain ⟨q,hq,h⟩ := data i
      rw [hq (hh i hi)] at h
      exact h.mono (fun _ hy => hy.1)
    refine ⟨p,?_,?_⟩
    · simp [p,Hn,finiteProfile,Finset.sum_eq_zero hh,hu,real_inner_smul_left]
    · filter_upwards [(eventually_all_finset F).2 hh'] with y hy
      by_cases hj : ∃ i ∈ F, correction (f.params i) (f.center i) y ≠ 0
      · obtain ⟨i,hi,hne⟩ := hj
        exact (hy i hi).trans_eq (f.Hn_eq_single F hi hne).symm
      · push Not at hj
        have h := real_inner_le_norm u y
        rw [hu,one_mul] at h
        simp only [p,real_inner_smul_left,Hn,finiteProfile,Finset.sum_eq_zero hj,add_zero]
        linarith

theorem Hn_convex (F : Finset f.disks) : ConvexOn ℝ univ (f.Hn F) := by
  apply convex_of_local_support _ (f.Hn_cont F)
  intro x
  by_cases hx : x=0
  · subst x
    refine ⟨0,Eventually.of_forall fun y => ?_⟩
    have lo := finite_lower f.params f.center f.center_unit f.corrections_separate F y
    have he : f.Hn F 0 = 0 := by
      simpa only [Hn,zero_smul,zero_mul] using finite_hom f.params f.center F 0 (le_refl (0 : ℝ))
    rw [he,inner_zero_left,add_zero]
    exact (mul_nonneg (by norm_num) (norm_nonneg y)).trans lo
  · have hn := norm_pos_iff.mpr hx
    let a := ‖x‖⁻¹
    have ha : 0 < a := inv_pos.mpr hn
    have hu : ‖a • x‖=1 := by simp [a,norm_smul,hx]
    obtain ⟨p,he,hp⟩ := f.Hn_unit_support F hu
    have hom (y : Space) : f.Hn F (a • y)=a*f.Hn F y := finite_hom _ _ _ _ ha.le
    rw [real_inner_smul_right,hom] at he
    have contact := (mul_right_inj' ha.ne').1 he
    refine ⟨p,?_⟩
    have cont : Continuous (fun y : Space => a • y) := continuous_const_smul a
    filter_upwards [cont.continuousAt.eventually hp] with y hy
    change inner ℝ p (a • y) ≤ f.Hn F (a • y) at hy
    rw [real_inner_smul_right,hom,mul_le_mul_iff_right₀ ha] at hy
    rw [inner_sub_right,contact]
    linarith

theorem Hn_subadd (F : Finset f.disks) (x y : Space) :
    f.Hn F (x+y) ≤ f.Hn F x + f.Hn F y := by
  have h := (f.Hn_convex F).2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add,show f.Hn F ((1/2 : ℝ) • (x+y)) = (1/2)*f.Hn F (x+y) from
    finite_hom _ _ _ _ (by norm_num), smul_eq_mul,smul_eq_mul] at h
  linarith

end Hynd.PackingFamily
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_16940.main) := by
  intro h
  let f := Hynd.packingFamily
  obtain ⟨K, hw, he, hn⟩ := f.counterexample f.Hn_subadd f.reachable_dense
  exact hn ((h K hw).mp he)
