import SPR.N8.Bridge112.Ratios
import SPR.N8.Bridge112.Scalar

/-!
# Comparing the chord in inverse distances at the odd contact
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

namespace Positions

variable (P : Positions)

def left (x : ℝ) := 1/(P.w-x)
def right (x : ℝ) := 1/(x-P.w)
def line (x : ℝ) := (x-P.b)/(x-P.a)

theorem left_lt {x y : ℝ} (h : x < y) (hy : y < P.w) : P.left x < P.left y :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hy) (sub_lt_sub_left h _)

theorem right_lt {x y : ℝ} (h : P.w < x) (hy : x < y) : P.right y < P.right x :=
  one_div_lt_one_div_of_lt (sub_pos.mpr h) (sub_lt_sub_right hy _)

theorem line_formula {x : ℝ} (h : P.w < x) :
    P.line x = P.left P.a / P.left P.b *
      ((P.left P.b + P.right x) / (P.left P.a + P.right x)) := by
  have ha := sub_pos.mpr P.aw
  have hb := sub_pos.mpr P.bw
  have hx := sub_pos.mpr h
  have hh := sub_pos.mpr (P.aw.trans h)
  unfold line left right
  field_simp
  ring

theorem line_first :
    P.line P.c = (P.w - P.b) / (P.w - P.a) *
      ((P.left P.c - P.left P.b) / (P.left P.c - P.left P.a)) := by
  have ha := sub_pos.mpr P.aw
  have hb := sub_pos.mpr P.bw
  have hx := sub_pos.mpr P.cw
  have hh := sub_pos.mpr (P.ab.trans P.bc)
  have hp := sub_pos.mpr (P.left_lt (P.ab.trans P.bc) P.cw)
  rw [line,mul_div_assoc',div_eq_div_iff hh.ne' hp.ne']
  unfold left
  field_simp
  ring

theorem weak_factor : P.line P.s * P.line P.h / P.line P.d < P.gain P.b := by
  have hk : 1 < (P.b-P.r)/(P.a-P.r)*(P.a/P.b) := by
    rw [div_mul_div_comm,one_lt_div (mul_pos (sub_pos.mpr P.ra) P.bp)]
    linarith only [mul_pos P.rp (sub_pos.mpr P.ab)]
  have hb := P.bw.trans P.wd
  have h₁ := div_pos (sub_pos.mpr P.bs) (sub_pos.mpr (P.ab.trans P.bs))
  have h₂ := div_pos (sub_pos.mpr (P.bw.trans P.wh)) (sub_pos.mpr (P.aw.trans P.wh))
  have h₃ := div_pos (sub_pos.mpr (P.aw.trans P.wd)) (sub_pos.mpr hb)
  unfold line gain margin
  rw [div_eq_mul_inv _ ((_ - _)/(_ - _)),inv_div]
  linarith only [mul_lt_mul_of_pos_right hk (mul_pos (mul_pos h₁ h₂) h₃)]

theorem wedge_of
    (hc : P.gain P.b * ((P.w - P.b) / (P.w - P.a)) < (P.c - P.b) / (P.c - P.a)) :
    2 * P.left P.a < P.left P.c - P.left P.a - P.left P.b +
      (P.right P.s - P.right P.d + P.right P.h) := by
  have ha : 0 < P.left P.a := one_div_pos.mpr (sub_pos.mpr P.aw)
  have hab := P.left_lt P.ab P.bw
  have hbc := P.left_lt P.bc P.cw
  have hh : 0 < P.right P.h := one_div_pos.mpr (sub_pos.mpr P.wh)
  have hd := P.right_lt P.wd P.dh
  have hs := P.right_lt P.ws P.sd
  apply scalar ha hab hbc hh hd hs
  have hj := hc
  change _ < P.line P.c at hj
  rw [P.line_first,mul_comm ((P.w-P.b)/(P.w-P.a))] at hj
  have hu := lt_of_mul_lt_mul_right hj (div_pos (sub_pos.mpr P.bw) (sub_pos.mpr P.aw)).le
  refine lt_of_eq_of_lt ?_ (P.weak_factor.trans hu)
  rw [P.line_formula P.ws,P.line_formula P.wh,P.line_formula P.wd]
  have hb := ha.trans hab
  have he := hh.trans hd
  have hf := he.trans hs
  field_simp
  ring

end Positions

namespace Data

variable (P : Data)

theorem wedge :
    2 * P.left P.a < P.left P.c - P.left P.a - P.left P.b +
      (P.right P.s - P.right P.d + P.right P.h) :=
  P.wedge_of P.chord

end Data

end
end SPR.N8.Bridge112
