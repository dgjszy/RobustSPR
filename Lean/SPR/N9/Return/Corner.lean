import SPR.N9.Normal.Chords

/-!
# One weak comparison against a contact of the lower corner
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial Normal Ratio

theorem balance {D : Data} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 ≤ (D.Q false false).eval x) (hz : (D.Q false false).eval y = 0)
    (hc : 0 < (D.P true).eval x) (hd : 0 < (D.P true).eval y)
    (ha : (D.A true false).eval x < 0) (hb : (D.A true false).eval y < 0) :
    growth x y (D.P false) + growth x y (D.A false false) ≤
      step x y 0 + growth x y (D.P true) + growth x y (D.A true false) ∧
      ((D.P false).eval x ≠ 0 ∧ (D.A false false).eval x ≠ 0) ∧
      ((D.P false).eval y ≠ 0 ∧ (D.A false false).eval y ≠ 0) := by
  let B := X * D.P true * D.A true false
  let A := D.P false * D.A false false
  have hx' : (X : ℝ[X]).eval x ≠ 0 := by rw [eval_X]; exact hx.ne'
  have hy' : (X : ℝ[X]).eval y ≠ 0 := by rw [eval_X]; exact hy.ne'
  have hl : B.eval x < 0 := by
    unfold B
    rw [eval_mul,eval_mul,eval_X]
    exact mul_neg_of_pos_of_neg (mul_pos hx hc) ha
  have hr : B.eval y < 0 := by
    unfold B
    rw [eval_mul,eval_mul,eval_X]
    exact mul_neg_of_pos_of_neg (mul_pos hy hd) hb
  rw [Data.Q,eval_add] at hs hz
  have hi : -B.eval x ≤ A.eval x := by
    change 0 ≤ A.eval x + B.eval x at hs
    linarith only [hs]
  have he : A.eval y = -B.eval y := eq_neg_of_add_eq_zero_left hz
  have hp := (neg_pos.mpr hl).trans_le hi
  have hq := he.trans_gt (neg_pos.mpr hr)
  have hf : growth x y A ≤ growth x y B := by
    rw [growth,growth,he,← change_neg (B.eval x) (B.eval y)]
    exact sub_le_sub_left (Real.log_le_log (neg_pos.mpr hl) hi) _
  unfold A at hp hq hf
  rw [eval_mul] at hp hq
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp.ne'
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hq.ne'
  refine ⟨?_,⟨h₁,h₂⟩,h₃,h₄⟩
  unfold B at hf
  rwa [growth_mul h₁ h₃ h₂ h₄,growth_mul (by rw [eval_mul]; exact mul_ne_zero hx' hc.ne')
    (by rw [eval_mul]; exact mul_ne_zero hy' hd.ne') ha.ne hb.ne,
    growth_mul hx' hy' hc.ne' hd.ne',growth_X] at hf
end
end SPR.N9.Return

