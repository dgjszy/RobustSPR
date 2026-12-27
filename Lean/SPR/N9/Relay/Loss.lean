import SPR.N9.Relay.Scalar

/-!
# The constant coefficient difference costs a nonnegative amount
-/

namespace SPR.N9.Relay

noncomputable section


/-- The loss of a product is at most the sum of its individual losses. -/
structure Bound (x y t : ℝ) : Prop where
  pos : 0 < y
  high : x ^ 2 ≤ y
  low : y - x ^ 2 ≤ t * y

namespace Bound

variable {x y t a b c : ℝ}

theorem start (ha : 0 ≤ a) (hb : a < b) (hu : b < 1) :
    Bound (1-b) (1-a) (2*b-a) := by
  refine ⟨sub_pos.mpr (hb.trans hu),?_,?_⟩
  · linarith only [hb,mul_pos (ha.trans_lt hb) (sub_pos.mpr hu)]
  linarith only [sq_nonneg (b-a)]

theorem mul (h : Bound x y t) (g : Bound a b c) : Bound (x*a) (y*b) (t+c) := by
  refine ⟨mul_pos h.pos g.pos,?_,?_⟩
  · rw [mul_pow]
    exact mul_le_mul h.high g.high (sq_nonneg _) h.pos.le
  have h₁ := mul_le_mul_of_nonneg_right h.low g.pos.le
  have h₂ := mul_le_mul_of_nonneg_left g.low h.pos.le
  have h₃ := mul_nonneg (sub_nonneg.mpr h.high) (sub_nonneg.mpr g.high)
  linarith only [h₁,h₂,h₃]

theorem budget (h : Bound x y t) {u : ℝ} (hp : 0 < u) (hu : u ≤ y) :
    0 ≤ x^2+(t-1)*u := by
  rcases le_total 1 t with ht|ht
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ht) hp.le)
  linarith only [h.low,mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)]

end Bound

end
end SPR.N9.Relay

