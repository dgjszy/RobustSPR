import SPR.N8.QuarticCost.Expand

/-!
# Relative distance to the projected root in the second branch
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

def delta (W : Window) := W.x*W.v/((1+W.P)*(W.v+W.L))

theorem pv (W : Window) : 0 < 1 + W.P := add_pos zero_lt_one (W.po.trans_le W.op)

theorem dn (W : Window) : 0 ≤ delta W :=
  div_nonneg (mul_nonneg (xn W) (vp W).le) (mul_pos (pv W) (add_pos (vp W) (lp W))).le

include Q

theorem late' : W.L < W.v := by
  unfold Window.L Window.v
  exact sub_lt_sub_right Q.late _

theorem square (h : W.O < 2 * W.J) :
    W.x * W.v < W.L ^ 2 ∧ W.x ≤ 2 * W.O := by
  have hh : 1+3*W.O/2 < W.L := by
    unfold Window.L Window.H
    linarith only [W.om,h]
  have hb := (Q.cap.trans (mul_le_mul_of_nonneg_right Q.k2 (add_pos zero_lt_one W.po).le))
  have he := mul_le_mul_of_nonneg_right hb W.po.le
  rw [bo] at he
  constructor
  · nlinarith only [he,W.po,sq_nonneg W.O,
      pow_lt_pow_left₀ hh (by have := W.po; positivity) (by decide : 2 ≠ 0)]
  · apply le_of_mul_le_mul_right _ (vp W)
    linarith only [he,mul_lt_mul_of_pos_left (hh.trans Q.late') W.po,sq_nonneg W.O]

theorem d1 (h : W.O < 2 * W.J) : Q.r + delta W ≤ 1 := by
  have hl : delta W ≤ W.x/(1+W.P) := by
    rw [delta,div_le_div_iff₀ (mul_pos (pv W) (add_pos (vp W) (lp W))) (pv W)]
    linarith only [mul_nonneg (mul_nonneg (xn W) (pv W).le) (lp W).le]
  refine (add_le_add_right hl Q.r).trans ?_
  rw [← le_sub_iff_add_le',div_le_iff₀ (pv W)]
  have hi := (Q.square h).2
  unfold Window.x at *
  linarith only [Q.frac,mul_le_mul_of_nonneg_left hi Q.rp.le]

end Quote

end
end SPR.N8.QuarticCost
