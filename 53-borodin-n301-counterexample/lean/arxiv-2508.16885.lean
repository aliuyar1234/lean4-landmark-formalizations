import OMAStatements.S_arxiv_2508_16885

open Polynomial Complex OMA.S_arxiv_2508_16885
open scoped ComplexConjugate BigOperators
namespace BorodinExample

abbrev K := ZMod 3

structure E2 where
  a : K
  b : K
  deriving DecidableEq, Fintype
namespace E2
instance : Zero E2 := ⟨⟨0,0⟩⟩
instance : One E2 := ⟨⟨1,0⟩⟩
instance : Neg E2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Add E2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul E2 := ⟨fun x y => ⟨x.a*y.a - x.b*y.b, x.a*y.b + x.b*y.a⟩⟩

private theorem byCoords {u v : E2} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u
  cases v
  congr

@[local simp] private theorem zero_a  : (0 : E2).a = 0 := rfl
@[local simp] private theorem zero_b  : (0 : E2).b = 0 := rfl
@[local simp] private theorem one_a  : (1 : E2).a = 1 := rfl
@[local simp] private theorem one_b  : (1 : E2).b = 0 := rfl
@[local simp] private theorem neg_a (x : E2) : (-x : E2).a = -x.a := rfl
@[local simp] private theorem neg_b (x : E2) : (-x : E2).b = -x.b := rfl
@[local simp] private theorem add_a (x y : E2) : (x + y : E2).a = x.a + y.a := rfl
@[local simp] private theorem add_b (x y : E2) : (x + y : E2).b = x.b + y.b := rfl
@[local simp] private theorem mul_a (x y : E2) : (x * y : E2).a = x.a*y.a - x.b*y.b := rfl
@[local simp] private theorem mul_b (x y : E2) : (x * y : E2).b = x.a*y.b + x.b*y.a := rfl

instance ringStruct : CommRing E2 := by
  apply CommRing.ofMinimalAxioms
  all_goals intros
  all_goals apply byCoords <;> simp only [zero_a, zero_b, one_a, one_b, neg_a, neg_b, add_a, add_b, mul_a, mul_b] <;> ring

noncomputable instance : Field E2 :=
  IsField.toField (R := E2) {
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_comm := mul_comm
    mul_inv_cancel := by decide }

noncomputable instance : Algebra K E2 :=
  RingHom.toAlgebra {
    toFun := fun x => ⟨x, 0⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := by decide
    map_mul' := by decide }

end E2

structure E3 where
  a : K
  b : K
  c : K
  deriving DecidableEq, Fintype
namespace E3
instance : Zero E3 := ⟨⟨0,0,0⟩⟩
instance : One E3 := ⟨⟨1,0,0⟩⟩
instance : Neg E3 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Add E3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Mul E3 := ⟨fun x y => ⟨x.a*y.a - (x.b*y.c + x.c*y.b),
  x.a*y.b + x.b*y.a + (x.b*y.c + x.c*y.b) - x.c*y.c,
  x.a*y.c + x.b*y.b + x.c*y.a + x.c*y.c⟩⟩

private theorem byCoords {u v : E3} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u
  cases v
  congr

@[local simp] private theorem zero_a  : (0 : E3).a = 0 := rfl
@[local simp] private theorem zero_b  : (0 : E3).b = 0 := rfl
@[local simp] private theorem zero_c  : (0 : E3).c = 0 := rfl
@[local simp] private theorem one_a  : (1 : E3).a = 1 := rfl
@[local simp] private theorem one_b  : (1 : E3).b = 0 := rfl
@[local simp] private theorem one_c  : (1 : E3).c = 0 := rfl
@[local simp] private theorem neg_a (x : E3) : (-x : E3).a = -x.a := rfl
@[local simp] private theorem neg_b (x : E3) : (-x : E3).b = -x.b := rfl
@[local simp] private theorem neg_c (x : E3) : (-x : E3).c = -x.c := rfl
@[local simp] private theorem add_a (x y : E3) : (x + y : E3).a = x.a + y.a := rfl
@[local simp] private theorem add_b (x y : E3) : (x + y : E3).b = x.b + y.b := rfl
@[local simp] private theorem add_c (x y : E3) : (x + y : E3).c = x.c + y.c := rfl
@[local simp] private theorem mul_a (x y : E3) : (x * y : E3).a = x.a*y.a - (x.b*y.c + x.c*y.b) := rfl
@[local simp] private theorem mul_b (x y : E3) : (x * y : E3).b = x.a*y.b + x.b*y.a + (x.b*y.c + x.c*y.b) - x.c*y.c := rfl
@[local simp] private theorem mul_c (x y : E3) : (x * y : E3).c = x.a*y.c + x.b*y.b + x.c*y.a + x.c*y.c := rfl

instance ringStruct : CommRing E3 := by
  apply CommRing.ofMinimalAxioms
  all_goals intros
  all_goals apply byCoords <;> simp only [zero_a, zero_b, zero_c, one_a, one_b, one_c, neg_a, neg_b, neg_c, add_a, add_b, add_c, mul_a, mul_b, mul_c] <;> ring

noncomputable instance : Field E3 :=
  IsField.toField (R := E3) {
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_comm := mul_comm
    mul_inv_cancel := by decide }

noncomputable instance : Algebra K E3 :=
  RingHom.toAlgebra {
    toFun := fun x => ⟨x, 0, 0⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := by decide
    map_mul' := by decide }

end E3



noncomputable def curve : K[X] := X ^ 7 + X + 1

theorem curveDegree : curve.natDegree = 7 := by
  unfold curve
  rw [← C_1, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

theorem curveSep : curve.Separable := by
  have hd : derivative curve = X ^ 6 + 1 := by
    simp [curve, derivative_pow]
    ring_nf
    exact (congrArg C (show (7 : K) = 1 by decide)).trans C_1
  change IsCoprime curve (derivative curve)
  rw [hd]
  exact ⟨1, -X, by unfold curve; ring⟩

theorem countFormula (L : Type) [Field L] [Fintype L] [DecidableEq L] [Algebra K L] :
    pointCount K L curve =
      (Finset.univ.filter (fun p : L × L => p.2 ^ 2 = p.1 ^ 7 + p.1 + 1)).card + 1 := by
  unfold pointCount
  rw [if_pos curveDegree]
  simp only [curve, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
    eval_add, eval_pow, eval_X, eval_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem countK : pointCount K K curve = 4 := by rw [countFormula]; decide
theorem count2 : pointCount K E2 curve = 10 := by rw [countFormula]; decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem count3 : pointCount K E3 curve = 46 := by rw [countFormula]; decide


private theorem traceSum (w : Fin 3 → ℂ) (k : ℕ) :
    powerSum w k = (∑ i, w i ^ k) + conj (∑ i, w i ^ k) := by
  simp [powerSum, Finset.sum_add_distrib]

private theorem witnesses : ∃ w : Fin 3 → ℂ,
    (∀ i, normSq (w i) = 3) ∧ powerSum w 1 = 0 ∧ powerSum w 2 = 0 ∧
    powerSum w 3 = -18 ∧ ∀ i, (18 : ℂ) = -(w i ^ 6 + conj (w i) ^ 6) := by
  let z : ℂ := ⟨-3, Real.sqrt 18⟩
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 18 by norm_num)
  have hz : normSq z = 27 := by norm_num [z, normSq_mk, hs]
  have ht : z + conj z = -6 := by rw [Complex.add_conj]; norm_num [z]
  have ht₂ : z ^ 2 + conj (z ^ 2) = -18 := by
    rw [Complex.add_conj]
    norm_num [z, pow_two, Complex.mul_re, hs]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 3 by decide)
  have un : normSq u = 3 := by
    apply (pow_left_inj₀ (normSq_nonneg _) (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [← map_pow, hu, hz]
    norm_num
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  have h3 := hω.pow_eq_one
  have h4 : ω ^ 4 = ω := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have wn : normSq ω = 1 := by
    apply (pow_left_inj₀ (normSq_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← map_pow, h3, map_one, one_pow]
  let w : Fin 3 → ℂ := ![u, ω * u, ω ^ 2 * u]
  have cube : ∀ i, w i ^ 3 = z := by
    intro i
    fin_cases i <;> simp [w, mul_pow, hu, pow_right_comm ω 2 3, h3]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [w, map_mul, map_pow, un, wn]
  · have H : (∑ i, w i ^ 1) = 0 := by
      simp only [pow_one, Fin.sum_univ_three]
      change u + ω * u + ω ^ 2 * u = 0
      linear_combination u * hsum
    rw [traceSum, H, map_zero, add_zero]
  · have H : (∑ i, w i ^ 2) = 0 := by
      rw [Fin.sum_univ_three]
      change u ^ 2 + (ω * u) ^ 2 + (ω ^ 2 * u) ^ 2 = 0
      simp only [mul_pow, ← pow_mul, show 2 * 2 = 4 by decide, h4]
      linear_combination u ^ 2 * hsum
    rw [traceSum, H, map_zero, add_zero]
  · rw [traceSum]
    simp only [cube, Fin.sum_univ_three, map_add]
    linear_combination 3 * ht
  · intro i
    have sixth : w i ^ 6 = z ^ 2 := by rw [show 6 = 3 * 2 by decide, pow_mul, cube]
    rw [← map_pow, sixth, ht₂]
    norm_num

end BorodinExample

open BorodinExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro claim
  obtain ⟨w, hn, h1, h2, h3, h6⟩ := witnesses
  have ck : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card E2 = 9 := by rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card E3 = 27 := by rw [Nat.card_eq_fintype_card]; decide
  apply claim K E2 E3 3 1 6 (by decide) (by decide) (by decide) (by decide)
    (by rw [ck]; decide) (by rw [ck, c2]; decide) (by rw [ck, c3]; decide)
    curve curveSep (Or.inl curveDegree) w (by simpa [ck] using hn)
    (by rw [h1, countK, ck]; norm_num) (by rw [h2, count2, ck]; norm_num)
    (by rw [h3, count3, ck]; norm_num) (fun _ => 18) monotone_const
    (by simpa using h6) (fun _ => by decide)
  exact Or.inr ⟨rfl, rfl⟩
