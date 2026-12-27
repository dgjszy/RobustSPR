import SPR.N8.Certificate.Grid

/-!
# The two four-variable covers

Axes 0,1,2,3 denote ξ, σ, U, v. The first cover only uses the initial
upper bound on w. The second uses a tighter bound and retains the possible
positive difference of the two late centres.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def initial (extra : Bool) : Cell
  | 0 => if extra then ⟨1,64,64⟩ else ⟨1,32,32⟩
  | 1 => ⟨0,1,1⟩
  | 2 => ⟨0,6,1⟩
  | 3 => ⟨0,1,1⟩
  | _ => ⟨0,0,1⟩

def ql (b : Cell) := (b 0).lo^2 / (1+(b 2).hi)
def qh (b : Cell) := (b 0).hi^2 / (1+(b 2).lo)
def pl (b : Cell) := (1-1/(1+(b 2).lo))*(b 0).lo^2
def ph (b : Cell) := (1-1/(1+(b 2).hi))*(b 0).hi^2

def coarse (b : Cell) :=
  ((b 2).hi * (b 3).hi / (1 + pl b)).upper ((1 / (b 1).lo - ql b) / (1 + pl b))

def improved (b : Cell) :=
  let w := coarse b
  w / (1 + (b 1).lo * (b 0).lo ^ 2 / ((1 + ph b) * (w - (b 1).lo * (1 + pl b))))

def bottom (b : Cell) :=
  let s := (b 1).lo
  let t := (b 1).hi
  (3 / 4 + s).lower (1 + s * (1 - 2 * qh b) - t * (2 * qh b - 1))

def cost (b : Cell) (w : Fr) :=
  let x := (b 0).lo
  let s := (b 1).lo
  let t := (b 1).hi
  let d := bottom b
  let k := (1-x^2)*t^2*(w-s*(1-qh b))^2
  t * (2 - (x ^ 2 + pl b + (b 3).lo)) + k * (5 / d ^ 3 + w / d ^ 4) / 2

def anchor (b : Cell) := (b 1).lo*(1+pl b+2*(b 0).lo)
def slack (b : Cell) := ((3:Fr)/4).lower (1-2*(b 1).hi*qh b)

def first (b : Cell) :=
  let v := (b 3).lo
  let k := 2/(v+ql b)+4/(1+v+ql b)+5*(b 1).hi/slack b
  (1 + (b 0).hi ^ 2 * k).valid (b 2).lo

def second (b : Cell) (w j : Fr) :=
  let t := (b 1).hi
  let k := 2/((b 3).lo+ql b)+4*t/slack b+j-(b 1).lo/(w+t*qh b)
  (1 + (b 0).hi ^ 2 * k).valid (b 2).lo

/-- Codes 4 through 11 select an inequality, all other codes are rejected. -/
def ok (extra : Bool) (tag : ℕ) (b : Cell) : Bool :=
  match tag with
  | 4 => (1:Fr).valid (8*ql b*(b 1).lo)
  | 5 => (b 3).hi.valid (pl b) || (1:Fr).valid ((b 3).lo+ql b)
  | 6 => (1:Fr).valid ((b 1).lo*(ql b+(b 2).lo*(b 3).lo))
  | 7 => (coarse b).valid (anchor b)
  | 8 => extra && (improved b).valid (anchor b)
  | 9 => if extra then
      (cost b (improved b)+2*(improved b-(b 1).lo*(1+pl b))/5).valid 1
    else (cost b (coarse b)).valid 1
  | 10 => if extra then second b (improved b) 1 else first b
  | 11 => extra && second b (improved b) (1/(1+2*(1-cost b (improved b))/(b 1).hi))
  | _ => false

end Test

end
end SPR.N8.Twin
