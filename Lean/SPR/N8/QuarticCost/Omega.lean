import SPR.N8.QuarticCost.Expand

/-!
# The scalar contradiction for a reading at the interpolating root
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

def scale (W : Window) := 2*W.O^2/(1+W.O)^2
def charge (W : Window) := W.b*scale W*w W/(1+w W)

theorem firstBranch : charge W < bound W Q.r := by
  have ho := add_pos zero_lt_one W.po
  have he : 0 < main W Q.r+slope W Q.r*W.L+
      Q.t*(1+W.O)*(1-Q.r-scale W) := by
    have hv : (1+W.O)*scale W = 2*W.O^2/(1+W.O) := by
      unfold scale
      field_simp
    linarith only [Q.second,congrArg (fun a : ℝ => Q.t*a) hv]
  have hs := mul_pos Q.sk (lp W)
  have hi := segment (add_pos Q.first hs) Q.cap' (bn W) he
  have hp := add_pos zero_lt_one Q.wp
  rw [charge,div_lt_iff₀ hp,Q.expand]
  linarith only [Q.first,mul_pos hi Q.wp,
    mul_nonneg hs.le (sq_nonneg (w W)),mul_nonneg (sub_pos.mpr Q.hi).le (bn W),
    mul_nonneg (mul_nonneg Q.sk.le (xn W)) hp.le]

end Quote

end
end SPR.N8.QuarticCost
