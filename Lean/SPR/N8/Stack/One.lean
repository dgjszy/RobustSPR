import SPR.N8.Stack.Origin

/-!
# One residual centre to the right

The logarithmic loss of the earlier factor divided by the left gap is
added to that of the decreasing quadratic.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Twin Middle

variable {A B : Pair} {a b r x y : ℝ}

private theorem first (ha : r < a) (hab : a < b) (hp : 0 < A.val a)
    (hq : 0 < A.val b) (h : (b - r) ^ 2 < A.val r) :
    let f := fun z => 1/(z-r)-A.rate z
    0 < f a ∧ 0 < f b ∧ f b - f a ≤ (b - a) * (f a * f b) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr (ha.trans hab)
  let z := fun t u => A.val r/((t-r)*(u-r))-1
  have hy : 0 < z b b := sub_pos.mpr ((one_lt_div (by positivity)).2 (by rwa [← sq]))
  have ht := (sq_nonneg _).trans h.le
  have he : z b b ≤ z a b := sub_le_sub_right (div_le_div_of_nonneg_left ht (by positivity)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hab.le _) h₂.le)) _
  have hf : z a b ≤ z a a := sub_le_sub_right (div_le_div_of_nonneg_left ht (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hab.le _) h₁.le)) _
  have eq (u) (hu : 0 < u-r) (hh : 0 < A.val u) :
      1/(u-r)-A.rate u = z u u/(A.val u/(u-r)) := by
    unfold z Pair.rate
    field_simp
    unfold Pair.val quad
    ring
  dsimp only
  rw [eq _ h₁ hp,eq _ h₂ hq]
  refine ⟨div_pos (hy.trans_le (he.trans hf)) (div_pos hp h₁),div_pos hy (div_pos hq h₂),
    logarithmic (div_pos hp h₁) (div_pos hq h₂) hy (sub_pos.mpr hab) he hf ?_⟩
  unfold z
  field_simp
  linarith only [change (r := r) (x := a) (y := b) A]

theorem one (ha : r < a) (hab : a < b) (hp : 0 < A.val a)
    (hq : 0 < A.val b) (hp' : 0 < B.val a) (hq' : 0 < B.val b)
    (h : (b - r) ^ 2 < A.val r) (hm : b < B.m) :
    0 < lose A B r a ∧ 0 < lose A B r b ∧
      lose A B r b - lose A B r a ≤ (b - a) * (lose A B r a * lose A B r b) := by
  obtain ⟨hu,hv,hh⟩ := first ha hab hp hq h
  have hm' : 0 < 2*(B.m-b) := mul_pos two_pos (sub_pos.mpr hm)
  have he := logarithmic hp' hq' hm' (sub_pos.mpr hab)
    (m := 2*B.m-a-b) (d := 2*(B.m-a)) (by linarith only [hab]) (by linarith only [hab])
    (by linarith only [B.delta a b])
  change 0 < 1/(a-r)-A.rate a at hu
  change 0 < 1/(b-r)-A.rate b at hv
  have h₁ := div_pos (mul_pos two_pos (sub_pos.mpr (hab.trans hm))) hp'
  have h₂ := div_pos hm' hq'
  have hh' (x : ℝ) : B.rate x = -(2*(B.m-x)/B.val x) := by unfold Pair.rate; ring
  simp only [lose,hh',sub_neg_eq_add]
  refine ⟨add_pos hu h₁,add_pos hv h₂,?_⟩
  linarith only [he,hh,mul_pos (sub_pos.mpr hab) (mul_pos hu h₂),
    mul_pos (sub_pos.mpr hab) (mul_pos hv h₁)]

end
end SPR.N8.Stack
