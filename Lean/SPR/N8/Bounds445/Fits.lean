import SPR.N8.Bounds445.Round
import SPR.N8.Early445.Reading
import SPR.N8.Window445.Cube

/-!
# Reference points for the closed subdivision
-/

namespace SPR.N8.Projection445.Profile

noncomputable section

variable (P : Profile)

def xp := max P.ξ 0
def up := max P.U 0
def f := P.G.w/P.G.b

theorem xnn : 0 ≤ P.xp := le_max_right _ _
theorem unn : 0 ≤ P.up := le_max_right _ _
theorem xp1 : P.xp ≤ 1 := max_le P.ξ1.le zero_le_one
theorem un : P.up ≤ P.n := max_le P.Un.le P.np.le
theorem u1 : P.up ≤ 1 := P.un.trans (P.nM.trans P.M1).le
theorem fp : 0 < P.f := div_pos P.G.wp P.G.bp
theorem f1 : P.f < 1 := (div_lt_one P.G.bp).mpr P.G.wb

theorem ux : P.up = P.n*P.xp := by
  rw [xp,mul_max_of_nonneg _ _ P.np.le,ξ,mul_div_cancel₀ _ P.np.ne',mul_zero,up]

theorem up_var : P.up^2 ≤ P.V := by
  unfold up
  rcases max_choice P.U 0 with he|he
  · rw [he]
    exact P.variance
  · rw [he]
    simpa using P.Vp.le

theorem up_sum : 2*P.up ≤ P.G.J+P.n := by
  rw [up,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
  exact max_le P.upper (add_pos P.G.Jpos P.np).le

end
end SPR.N8.Projection445.Profile

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic Scale44 Shared44 Projection445

/-- Membership of one fixed actual profile in a box of scalar estimates. -/
structure Fits (P : Profile) (c : Cell) : Prop where
  sign : if c.pos then 0 ≤ P.U else P.U ≤ 0
  i : Lo c.i P.G.i
  I : Hi c.I P.G.i
  b : Lo c.b P.G.b
  B : Hi c.B P.G.b
  d : Lo c.d P.G.δ
  D : Hi c.D P.G.δ
  j : Lo c.j P.G.J
  J : Hi c.J P.G.J
  h : Lo c.h P.G.H
  H : Hi c.H P.G.H
  x : Lo c.x P.xp
  X : Hi c.X P.xp
  t : Lo c.t P.G.t
  T : Hi c.T P.G.t
  r : Lo c.r P.r
  R : Hi c.R P.r
  l : Lo c.l P.lam₀
  L : Hi c.L P.lam₀
  q : Lo c.q P.χ
  Q : Hi c.Q P.χ
  z : Lo c.z P.G.z
  Z : Hi c.Z P.G.z
  m : Lo c.m P.M
  M : Hi c.M P.M
  n : Lo c.n P.n
  N : Hi c.N P.n
  v : Lo c.v P.V
  V : Hi c.V P.V
  k : Lo c.k P.G.k
  K : Hi c.K P.G.k
  u : Lo c.u P.up
  U : Hi c.U P.up
  w : Hi c.w P.G.w
  f : Hi c.f P.f
  cost : Hi c.cost P.G.F
  wide : Hi c.wide P.G.U

end
end SPR.N8.Bounds445
