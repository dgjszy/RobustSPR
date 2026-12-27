import SPR.N9.TailQuad.Peel

/-!
# Reading the terminal growth on both physical axes
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

def cost := step M.seven.t M.sevenH.t
def Fcost := M.cost (M.D.z true true 0) + M.cost (M.D.z true true 1) +
    M.cost (M.D.z true true 2) + M.cost (M.D.z true true 3)
def Hcost := M.cost (M.D.z false false 0) + M.cost (M.D.z false false 1) +
    M.cost (M.D.z false false 2) + M.cost (M.D.z false false 3)
def Xcost := M.cost (M.D.w 2) + M.cost (M.D.w 4) + M.cost (M.D.w 6) + M.cost (M.D.w 8)

theorem balance_cost :
    growth M.seven.t M.sevenH.t (M.D.P false) + M.Hcost = M.Xcost + M.Fcost := by
  have h := M.seven.balance M.sevenH M.ok false true (by decide) (by decide)
  rw [M.seven.edge_growth M.sevenH M.ok false false (by decide),
      M.seven.edge_growth M.sevenH M.ok true true (by decide),
      M.seven.odd_growth M.sevenH M.ok] at h
  exact h

theorem power_cost :
    growth M.seven.t M.sevenH.t (M.D.W false) ≤ 4*M.cost 0 := by
  have hd := natDegree_sub_le _ _ |>.trans
    (max_le (M.ok.deg false true) (M.ok.deg false false))
  have he := (coeff_bounds (M.ok.widths false) hd M.seven.pos M.order_pq
    (M.ok.pos false _ M.seven.pos)).2
  norm_num at he
  exact he

theorem Tail.total {M : Layout} {L : ℝ[X]} (h : M.Tail L) :
    growth M.seven.t M.sevenH.t L +
      2*(M.cost M.low.t + M.cost M.high.t + M.cost M.six.t) + M.Hcost ≤
      M.Xcost + M.Fcost + 4*M.cost 0 := by
  have hi := h.stripped.rate (M.upper_positive M.seven) (M.upper_positive M.sevenH)
  rw [M.upper_chord] at hi
  unfold cost
  have hw := M.power_cost
  unfold cost at hw
  linarith only [hi,M.balance_cost,hw]

end
end SPR.N9.FreePin.Layout
