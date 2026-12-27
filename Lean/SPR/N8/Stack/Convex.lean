import SPR.N8.Stack.Origin

/-!
# When both centres precede the middle pair

A lower bound at the base point controls every divided difference of the
two-factor quotient. The four-term arithmetic inequality is used before
clearing the rational denominators.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Twin Middle

private theorem arithmetic {u v w b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : b ^ 4 ≤ c) : 4 * b ≤ u + v + w + c / (u * v * w) := by
  have h₁ := mul_pos hu hv
  let t := Real.sqrt (u*v)
  have ht : 0 < t := Real.sqrt_pos.mpr h₁
  have hs : t^2 = u*v := Real.sq_sqrt h₁.le
  have hvw : 2*t ≤ u+v := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,sq_nonneg (u-v)]
  field_simp
  rw [← hs]
  linarith only [h,congrArg (fun z => b*w*z) hs,sq_nonneg (b^2-t*w),mul_nonneg
    (mul_pos ht hw).le (sq_nonneg (t-b)),
    mul_le_mul_of_nonneg_left hvw (mul_nonneg (sq_nonneg t) hw.le)]

variable {A B : Pair} {a b r x y t : ℝ}

theorem rise (h : A.m ≤ b) (k : B.m ≤ b)
    (ha : r < x) (hx : x ≤ y) (ht : r < t)
    (hp : (b - r) ^ 4 ≤ A.val r * B.val r) :
    slope₂ A B r x t ≤ slope₂ A B r y t := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr (ha.trans_le hx)
  have h₃ := sub_pos.mpr ht
  have e := arithmetic h₁ h₂ h₃ hp
  have hl : 0 ≤ x+y+t+r-2*(A.m+B.m)+A.val r*B.val r/((x-r)*(y-r)*(t-r)) := by
    linarith only [h,k,e]
  rw [← sub_nonneg]
  refine le_trans (mul_nonneg (sub_nonneg.mpr hx) hl) (le_of_eq ?_)
  unfold slope₂
  field_simp
  ring

theorem slope_order (ha : r < a) (hab : a < b) (hx : b < x) (hy : x < y)
    (hm : A.m ≤ b) (hn : B.m ≤ b)
    (hp : (b - r) ^ 4 ≤ A.val r * B.val r) :
    slope₂ A B r a a ≤ slope₂ A B r a b ∧ slope₂ A B r a b ≤ slope₂ A B r b b ∧
      slope₂ A B r b b ≤ slope₂ A B r x y := by
  have hb := ha.trans hab
  have hf := hb.trans hx
  have h₁ (u v : ℝ) : slope₂ A B r u v = slope₂ A B r v u := by unfold slope₂; ring
  refine ⟨(rise hm hn ha hab.le ha hp).trans_eq (h₁ b a),rise hm hn ha hab.le hb hp,?_⟩
  exact (rise hm hn hb hx.le hb hp).trans ((h₁ x b).trans_le
    ((rise hm hn hb (hx.trans hy).le hf hp).trans_eq (h₁ y x)))

end
end SPR.N8.Stack
