import SPR.N8.Five.Pole

/-!
# Comparing a cubic before and after all three roots
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

private theorem compare {m t a b : ℝ} (ht : t < a) (ha : a < b) (hb : b < m) :
    (m - b) * (a - t) < (m - a) * (b - t) := by
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ht.trans (ha.trans hb)))]

theorem cross {u v x y t m a : ℝ} {f : ℝ → ℝ}
    (R : Form.Rising f a u v x y) (ht : t < u) (hm : y < m) :
    f m * ((u - t) * (v - t) * (x - t)) < (-f t) * ((m - u) * (m - v) * (m - x)) := by
  have tv := ht.trans (R.ui.trans R.iv)
  have tx := tv.trans (R.vj.trans R.jx)
  have km := R.ky.trans hm
  have xm := R.xk.trans km
  have jm := R.jx.trans xm
  have vm := R.vj.trans jm
  have im := R.iv.trans vm
  have h₁ := compare ht R.ui im
  have h₂ := compare tv R.vj jm
  have h₃ := compare tx R.xk km
  have hg := mul_lt_mul_of_pos_right h₁ (mul_pos (sub_pos.mpr jm) (sub_pos.mpr tv))
  have hh := mul_lt_mul_of_pos_left h₂ (mul_pos (sub_pos.mpr (R.ui.trans im))
    (sub_pos.mpr (ht.trans R.ui)))
  have hf := mul_lt_mul_of_pos_right (hg.trans hh) (mul_pos (sub_pos.mpr km) (sub_pos.mpr tx))
  have he := mul_lt_mul_of_pos_left h₃ (mul_pos (mul_pos (sub_pos.mpr (R.ui.trans im))
    (sub_pos.mpr (ht.trans R.ui))) (mul_pos (sub_pos.mpr vm) (sub_pos.mpr (tv.trans R.vj))))
  rw [R.eq,R.eq]
  linarith only [mul_lt_mul_of_pos_left (hf.trans he) R.pos]

end
end SPR.N8.Tail56
