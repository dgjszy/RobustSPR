import SPR.N8.Bounds445.ProjectionPass

/-!
# Terminal tables and the residual at the last weak root
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def simple :=
  let x := unit-b.t
  if 3*b.i ≥ unit then 25*x/24+1
  else if 4*b.i ≥ unit then 11*x/10+1
  else if 10*b.i ≥ unit then 5*x/4+1
  else 6*x

def index (d : Nat) :=
  if d ≥ 19*unit then 90
  else if d ≥ 18*unit then 93
  else if d ≥ 16*unit then 97
  else if d ≥ 14*unit then 105
  else if d ≥ 12*unit then 116
  else if d ≥ 10*unit then 131
  else if d ≥ 8*unit then 160
  else 210

def table :=
  let d := 10*b.dg
  let v := high (unit-b.t/2) b.M
  if d ≥ 6*unit then min b.simple (index d * v / 100 + 1) else b.simple

def late := quoHi (high b.table (mixH b.I b.M)) (unit+down b.r (unit-b.M))
def scale := high b.late (b.M+b.wide)
def terminalCost := high b.L b.scale
def terminalV := b.terminalCost+sqH b.U-sqL (b.m-b.U)
def massHi :=
  let num := high (high b.L b.I) (high (high b.cost b.mh) (high (sqH b.K) (high b.M b.N)))
  bound num (down (down (unit+b.r) b.j) b.d) b.V

def vTop := min b.terminalV b.massHi
def xTop := min b.X (min (cap (topRoot b.vTop) b.n) ((unit+cap b.J b.n)/2+1))
def rise := unit-cap (topRoot b.terminalCost) b.m
def ridge := quot (sqL (down b.m (unit-b.xTop))) b.scale

/-- Solve M²(1-x)² ≤ λ Ω (M+bF) for M. -/
def peak :=
  let a := high b.L b.late
  let g := sqH (unit-b.xTop)
  let v := sqH a + 4*high (high g a) b.wide
  cap (a+topRoot v) (2*sqL (unit-b.xTop))

def terminal : Cell :=
  { b with
    v := max b.v (sqL b.u)
    V := b.vTop
    X := b.xTop
    x := max b.x b.rise
    M := min b.M b.peak
    l := max b.l b.ridge }

end Cell

end
end SPR.N8.Bounds445
