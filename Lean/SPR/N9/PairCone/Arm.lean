import SPR.N9.PairCone.Mix

/-!
# The two repeated nodes and the affine endpoint choice
-/
namespace SPR.N9.PairCone
noncomputable section

structure Arm extends Gaps where
  right : Bool
  finite : Bool

namespace Arm
variable (P : Arm)

def d := P.D + P.c
def a := P.t + P.w
def b := P.a + P.r + P.j
def u := P.t + P.c
def U := P.b + P.c
def v := P.d + P.t
def V := P.d + P.b
def L := P.a + P.c + P.r
def M := P.d + P.a + P.r
def Z := if P.right then P.V else P.v
def y := if P.right then P.U else P.u
def h := if P.right then P.M else P.V

def S := P.u*P.U + P.u*P.y + P.U*P.y + P.D*(P.u+P.U+P.y) + P.D^2
def W := P.u*P.U*P.y
def A₀ := P.c*P.L*P.S - (P.L+P.d)*P.W
def factor := if P.finite then P.b^2 else (↑(1:ℕ) : ℝ)
def A := P.factor*P.A₀
def rate := if P.finite then P.a else (↑(0:ℕ) : ℝ)
def Q := if P.finite then P.b*(P.r+P.j) else (↑(1:ℕ) : ℝ)
def B := (P.a+P.c)*P.v + P.w*P.y
def K₀ := (P.a+P.c)*P.S - P.W
def K := P.Q*P.K₀ + P.rate*P.U*P.V*P.B
def C := P.Q*P.B + P.rate*((P.V-P.Z)*P.B + P.w*P.y*P.Z)
def n := (P.Q + P.rate*(P.V-P.v))*P.w
def T := P.U*P.V*P.C
def J := P.n*P.U*P.y*P.V
def K₁ := P.v*P.Z*P.K + P.v*P.T + P.Z*P.J
def R := (P.d+P.L)*P.Z + P.c*P.L
def Y := P.Z^2 + P.c*P.Z + P.d*P.c
def H := P.c*P.d^2*P.L*P.M

theorem lane0 : P.a*P.Z*P.A ≤ P.c*P.d*P.L*P.K :=
  sub_nonneg.mp (P.toGaps.checked .base P.right P.finite (show (0:ℝ) ≤ 0 from le_rfl))

theorem lane1 : P.a*P.R*P.A*P.v*P.Z*P.V ≤ P.H*P.K₁ :=
  sub_nonneg.mp (P.toGaps.checked .one P.right P.finite (show (0:ℝ) ≤ 0 from le_rfl))

def numerator (I : ℝ) := (P.v+I)*(P.Z+I)*P.K₁ +
  P.V*(P.v+I)*(P.v*P.T+P.Z*P.J) + P.V*P.Z^2*P.J

def coefficient (I : ℝ) :=
  P.R*(P.d+I)*(P.Z+I) + P.L*P.M*((P.Z+P.c)*(P.Z+I)+P.d*P.c)

theorem front {I : ℝ} (hi : 0 ≤ I) :
    P.a*P.A*P.V*P.v*P.Z*(P.V+I)*(P.v+I)*P.coefficient I ≤
      P.H*(P.d+I)*(P.M+I)*P.numerator I :=
  sub_nonneg.mp (P.toGaps.checked .two P.right P.finite hi)

end Arm
end
end SPR.N9.PairCone
