import SPR.N8.QuarticCost.Positive

/-!
# The projected root satisfies the second scalar inequality
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

theorem secondBranch : 0 < bound W (Q.r + delta W) := by
  have he : bound W (Q.r+delta W) = bound W Q.r-delta W*bracket W := by
    unfold bound bracket
    ring
  have hl := add_pos (vp W) (lp W)
  have ha := (le_div_iff₀ hl).mp (discounted W)
  have hh := mul_nonneg (mul_nonneg Q.sk.le (xn W)) (lp W).le
  have hs := congrArg (fun x : ℝ => slope W Q.r*x) (bo W)
  have hp := Q.polynomial
  rw [he,Q.expand]
  apply pos_of_mul_pos_left _ hl.le
  unfold slope at *
  linarith only [hp,hh,hs,ha]

end Quote

end
end SPR.N8.QuarticCost
