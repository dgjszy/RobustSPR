import SPR.N9.Revisit.Free

/-!
# Transfer of the strict signs at zeros of the second summand
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

variable {t g e : ℝ} (ht : 0 < t) (he : t < C.η) (hg : 0 < g) (hp : 0 < e)
include ht he hg hp

omit ht in
theorem early_pair {x : ℝ} (hx : 0 ≤ x) (hxt : x < t) (hs : C.second x = 0)
    (hb : 0 < C.base.eval x) : 0 < (C.trial t g e).eval x := by
  have hη := hxt.trans he
  have ho := hη.trans (C.ηv.trans (C.vy.trans C.yO))
  rw [C.trial_read,hs,add_zero,mul_right_comm]
  rw [C.base_read,hs,add_zero,mul_right_comm] at hb
  exact mul_pos (pos_of_mul_pos_left hb
    (mul_pos_of_neg_of_neg (sub_neg.mpr hη) (sub_neg.mpr ho)).le)
    (mul_pos (sub_pos.mpr hxt) (add_pos_of_nonneg_of_pos (mul_nonneg hg.le hx) hp))

omit he in
theorem mid_pair {x : ℝ} (hx : t < x) (hi : x < C.η) (hs : C.second x = 0)
    (hb : 0 < C.base.eval x) : (C.trial t g e).eval x < 0 := by
  have ho := hi.trans (C.ηv.trans (C.vy.trans C.yO))
  rw [C.trial_read,hs,add_zero,mul_right_comm]
  rw [C.base_read,hs,add_zero,mul_right_comm] at hb
  exact mul_neg_of_pos_of_neg (pos_of_mul_pos_left hb
    (mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr ho)).le)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (add_pos (mul_pos hg (ht.trans hx)) hp))

theorem late_pair {x : ℝ} {s : Bool} (hx : C.η < x) (ho : x < C.O) (hs : C.second x = 0)
    (hb : Signed s (C.base.eval x)) : Signed s ((C.trial t g e).eval x) := by
  have h := he.trans hx
  have ha := mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr ho)
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) (add_pos (mul_pos hg (ht.trans h)) hp)
  rw [C.trial_read,hs,add_zero,mul_right_comm]
  rw [C.base_read,hs,add_zero,mul_right_comm] at hb
  cases s
  · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left hb ha.le) hn
  exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hb ha.le) hn

end Layout

end
end SPR.N9.Relocate
