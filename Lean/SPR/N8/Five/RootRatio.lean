import SPR.N8.Five.Fraction
import SPR.N8.Five.Signs

/-!
# The growth of a cubic after its third positive root
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

theorem growth {m p u v x a y : ℝ} {f : ℝ → ℝ}
    (R : Form.Rising f a u v x y) (hm : y < m) (hp : m < p) :
    f m / ( (m - u) * (m - v)) < (m - x) / (p - x) * (f p / ((p - u) * (p - v))) := by
  have hk := R.ky.trans hm
  have hx := R.xk.trans hk
  have hj := R.jx.trans hx
  have hv := R.vj.trans hj
  have hi := R.iv.trans hv
  have hu := R.ui.trans hi
  have ht := fracFront hp R.ui hi
  have hs := fracFront hp R.vj hj
  have hw := fracFront hp R.xk hk
  have pos {z : ℝ} (h : z < m) : 0 < (m-z)/(p-z) :=
    div_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hp))
  have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht (pos hj)) (pos hk)
  have h₂ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (pos hu)) (pos hk)
  have h₃ := mul_lt_mul_of_pos_left hw (mul_pos (pos hu) (pos hv))
  have he := (h₁.trans h₂).trans h₃
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at he
  rw [div_lt_div_iff₀
    (mul_pos (mul_pos (sub_pos.mpr (hi.trans hp)) (sub_pos.mpr (hj.trans hp)))
      (sub_pos.mpr (hk.trans hp)))
    (mul_pos (mul_pos (sub_pos.mpr (hu.trans hp)) (sub_pos.mpr (hv.trans hp)))
      (sub_pos.mpr (hx.trans hp)))] at he
  rw [R.eq,R.eq,div_mul_div_comm,div_lt_div_iff₀
    (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv))
    (mul_pos (sub_pos.mpr (hx.trans hp))
      (mul_pos (sub_pos.mpr (hu.trans hp)) (sub_pos.mpr (hv.trans hp))))]
  linarith only [mul_lt_mul_of_pos_left he R.pos]

end
end SPR.N8.Five
