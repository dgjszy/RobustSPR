import SPR.N8.Corridor566.Head
import SPR.N8.Corridor566.Ratios

/-!
# The seven independent coordinates of the 011234566 projection
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

/-- All quantities come from the same scene. Their individual bounds
will be evaluated on closed subintervals of the seven coordinates
p, e, u, σ, X, I, M. -/
structure Profile where
  src : Scene
  valid : src.Valid
  head : src.Head

namespace Profile

variable (P : Profile)

def a := P.src.a
def b := P.src.b
def c := P.src.c
def e := P.src.η
def g := P.src.s
def r := P.src.r
def p := P.a/P.e
def q := P.r/P.a
def o := P.g-1
def ε := 1-P.e
def u := P.o/(1-P.a)
def σ := (P.g-P.a)*(1-P.c)/((P.c-P.a)*P.ε)
def G := (1-P.r)/(1-P.q)
def L := P.u*P.G/P.σ
def μ := P.src.μ
def X := 1/P.src.x
def I := 1/P.src.i
def D := 1/P.src.d
def V := 1/P.src.v
def κ := 1/P.src.k
def N := 1/P.src.n
def M := z P.src.x P.src.n
def K := z P.src.x P.src.k
def H := z P.src.x P.src.h
def Z := z P.src.x P.src.δ
def R (y : ℝ) := P.a*y^2/((1-P.a*y)*(1-y))
def gap := (P.D-P.N)/((1-P.g*P.D)*(1-P.N))
def β := (P.g*(1-P.σ)/(P.σ*(P.g-P.e))-P.a/(1-P.a))/(1+P.u)
def Θ := P.β*(1-P.N)
def Λ := P.L*(1-P.κ)*(1-P.N)/((1+P.u)*(1+P.e*(P.κ+P.N)))
def invf (y t : ℝ) := (1-P.r*t)*(1-P.g*t)/((1-P.c*t)*(1-y*t))

theorem rp : 0 < P.r := P.src.rp
theorem ra : P.r < P.a := P.src.ra
theorem ap : 0 < P.a := P.src.ap
theorem ae : P.a < P.e := P.src.ae
theorem ep : 0 < P.e := P.src.ep
theorem eb : P.e < P.b := P.src.ηb
theorem bp : 0 < P.b := P.src.bp
theorem bc : P.b < P.c := P.src.bc
theorem cp : 0 < P.c := P.src.cp
theorem c1 : P.c < 1 := P.src.cw
theorem g1 : 1 < P.g := P.src.ws
theorem gp : 0 < P.g := P.src.sp
theorem a1 : P.a < 1 := P.src.aw
theorem e1 : P.e < 1 := P.src.ηw
theorem μp : 0 < P.μ := P.src.μp
theorem op : 0 < P.o := sub_pos.mpr P.g1
theorem εp : 0 < P.ε := sub_pos.mpr P.e1
theorem pp : 0 < P.p := div_pos P.ap P.ep
theorem p1 : P.p < 1 := (div_lt_one P.ep).mpr P.ae
theorem qp : 0 < P.q := div_pos P.rp P.ap
theorem q1 : P.q < 1 := (div_lt_one P.ap).mpr P.ra
theorem up : 0 < P.u := div_pos P.op (sub_pos.mpr P.a1)
theorem σp : 0 < P.σ := div_pos
  (mul_pos (sub_pos.mpr (P.a1.trans P.g1)) (sub_pos.mpr P.c1))
  (mul_pos (sub_pos.mpr P.src.ac) P.εp)
theorem Gp : 0 < P.G := div_pos (sub_pos.mpr (P.ra.trans P.a1)) (sub_pos.mpr P.q1)
theorem Lp : 0 < P.L := div_pos (mul_pos P.up P.Gp) P.σp

end Profile

end
end SPR.N8.Projection566
