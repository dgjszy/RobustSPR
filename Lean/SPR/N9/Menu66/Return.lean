import SPR.N9.Menu66.Box

/-!
# Undo the clearing of denominators for the shifted derivative
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66
open Cross.Cone (N)
namespace Point
variable (P : Point ℝ)

def o := P.x/P.L
def i := P.I/P.r
def a := P.A*P.L/P.B
def v := P.y/P.n

structure Regular : Prop where
  r_eq : P.r = 1+P.q
  rp : 0 < P.r
  q1 : 0 < 1-P.q
  lp : 0 < P.L
  gap : 0 < P.L-P.x
  np : 0 < P.n
  y : 0 ≤ P.y
  bp : 0 < P.B
  dp : 0 < P.D

def whole := P.r*(P.L-P.x)*P.n^3

theorem whole_pos (h : P.Regular) : 0 < P.whole :=
  mul_pos (mul_pos h.rp h.gap) (pow_pos h.np 3)

theorem coord (h : P.Regular) : 1-P.o = (P.L-P.x)/P.L := by
  have := h.lp
  rw [o]
  field_simp

set_option maxHeartbeats 1200000 in
-- The (1+v)^3 factor cancels the pole in v/(1+v).
theorem signed (h : P.Regular) :
    P.X = 9*P.B^2*(1-P.q)*P.whole*Neg66.xi₀ P.q P.o P.i P.v P.a := by
  have hv := h.np
  have hr := h.rp
  have hl := h.lp
  have hq := h.q1
  have hg := h.gap
  have hb := h.bp
  have hv' := h.y
  rw [Neg66.xi₀,Late66.r,Late66.r,coord P h]
  unfold whole X o a v i
  norm_num [N]
  field_simp
  ring

end Point

end
end SPR.N9.Menu66
