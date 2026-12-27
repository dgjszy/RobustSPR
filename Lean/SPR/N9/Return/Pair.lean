import SPR.N9.Ratio.Log

/-!
# Comparing two logarithmic distances with the change of frequency
-/

namespace SPR.N9.Return

noncomputable section

open Ratio

variable {x y a b : ℝ}

theorem pair (hx : (x - a) * (x - b) ≠ 0) (hy : (y - a) * (y - b) ≠ 0) :
    step x y a + step x y b =
      changeLog ((x - a) * (x - b)) ((y - a) * (y - b)) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hy
  exact (change_mul ha hc hb hd).symm

theorem straddle (h : 0 < a) (ha : a < x) (he : x < y) (hb : y < b) :
    step x y 0 < step x y a + step x y b ↔ x * y < a * b := by
  have hp := h.trans ha
  have hq := hp.trans he
  have hx := mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr (he.trans hb))
  have hy := mul_neg_of_pos_of_neg (sub_pos.mpr (ha.trans he)) (sub_neg.mpr hb)
  rw [pair hx.ne hy.ne,← change_neg,step,sub_zero,sub_zero]
  constructor
  · intro hk
    by_contra! hs
    apply hk.not_ge
    have hi : -((y-a)*(y-b))*x ≤ -((x-a)*(x-b))*y := by
      linarith only [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hs)]
    have hu := Real.log_le_log (mul_pos (neg_pos.mpr hy) hp) hi
    rw [Real.log_mul (neg_ne_zero.mpr hy.ne) hp.ne',
      Real.log_mul (neg_ne_zero.mpr hx.ne) hq.ne'] at hu
    unfold changeLog
    linarith only [hu]
  intro hk
  apply change_lt hp hq (neg_pos.mpr hx) (neg_pos.mpr hy)
  linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr hk)]

theorem inner (h : 0 < x) (he : x < y)
    (hx : 0 < (x - a) * (x - b)) (hy : 0 < (y - a) * (y - b)) :
    step x y 0 < step x y a + step x y b ↔ a * b < x * y := by
  have hp := h.trans he
  rw [pair hx.ne' hy.ne',step,sub_zero,sub_zero]
  constructor
  · intro hk
    by_contra! hs
    apply hk.not_ge
    have hi : (y-a)*(y-b)*x ≤ (x-a)*(x-b)*y := by
      linarith only [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hs)]
    have hu := Real.log_le_log (mul_pos hy h) hi
    rw [Real.log_mul hy.ne' h.ne',Real.log_mul hx.ne' hp.ne'] at hu
    unfold changeLog
    linarith only [hu]
  intro hk
  apply change_lt h hp hx hy
  linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr hk)]

end
end SPR.N9.Return

