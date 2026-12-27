import SPR.N8.Projection445.TerminalCheap

/-!
# Normalized coordinates for an arbitrary point of the odd window
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445


/-- A point of the open window before the first lower even root after s. -/
structure Sample (P : Profile) where
  β : ℝ
  bp : 0 < β
  b1 : β < 1

namespace Sample

variable {P : Profile} (S : Sample P)

def R := S.β * P.G.t
def gap := 1-S.R
def t := S.R/S.gap
def den := 1-P.G.p*S.R
def cost := 1-(1-P.G.Δ)*S.R
def u := 1-S.β*P.G.k
def v := 1-S.β*P.G.v
def q := 1-S.R/P.n
def Y := S.R/P.M

theorem Rp : 0 < S.R := mul_pos S.bp P.G.tpos
theorem Rt : S.R < P.G.t := mul_lt_of_lt_one_left P.G.tpos S.b1
theorem RJ : S.R < P.G.J := S.Rt.trans P.G.tj
theorem Rn : S.R < P.n := S.RJ.trans P.Jn
theorem RM : S.R < P.M := S.Rn.trans P.nM
theorem gp : 0 < S.gap := sub_pos.mpr (S.RM.trans P.M1)
theorem tp : 0 < S.t := div_pos S.Rp S.gp
theorem dp : 0 < S.den :=
  sub_pos.mpr ((mul_lt_of_lt_one_left S.Rp P.G.p1).trans (S.RM.trans P.M1))
theorem cp : 0 < S.cost := sub_pos.mpr
  ((mul_lt_of_lt_one_left S.Rp (sub_lt_self _ P.G.Δp)).trans (S.RM.trans P.M1))
theorem up : 0 < S.u := sub_pos.mpr ((mul_lt_of_lt_one_left P.G.kp S.b1).trans P.G.kl)
theorem vp : 0 < S.v := sub_pos.mpr
  ((mul_lt_of_lt_one_left P.G.vp S.b1).trans (P.G.vk.trans P.G.kl))
theorem qp : 0 < S.q := sub_pos.mpr ((div_lt_one P.np).mpr S.Rn)
theorem Yp : 0 < S.Y := div_pos S.Rp P.Mp
theorem Y1 : S.Y < 1 := (div_lt_one P.Mp).mpr S.RM

theorem at_gap : S.t*S.gap = S.R := div_mul_cancel₀ _ S.gp.ne'
theorem step (e : ℝ) : (1-e*S.t)*S.gap = 1-(1+e)*S.R := by
  rw [sub_mul,one_mul,mul_assoc,S.at_gap,gap]
  ring

theorem at_d : (1-P.G.d*S.t)*S.gap = 1-S.β := by
  rw [S.step,R,mul_left_comm,Geometry.t,mul_one_div_cancel (add_pos zero_lt_one P.G.dp).ne',
    mul_one]

theorem inside : P.G.d*S.t < 1 :=
  sub_pos.mp (pos_of_mul_pos_left (S.at_d.trans_gt (sub_pos.mpr S.b1)) S.gp.le)

theorem v_eq : S.v = 1-S.R/P.G.J := by rw [v,R,Geometry.v,mul_div_assoc]

theorem at_j : (1-P.G.j*S.t)*S.gap = S.q := by
  rw [S.step,q,Profile.n,one_div,div_inv_eq_mul,mul_comm S.R]

theorem at_x : (1-P.G.x*S.t)*S.gap = S.u := by
  rw [S.step,u,R,Geometry.k,mul_left_comm]

theorem at_y : (1-P.G.y*S.t)*S.gap = S.v := by
  rw [S.step,S.v_eq,Geometry.J,one_div,div_inv_eq_mul,mul_comm S.R]

end Sample

end
end SPR.N8.Window445
