import SPR.N8.Certificate.Grid

/-!
# Seven rational tests for the four-parameter cover

Coordinates are t, r, y, s. Increments are evaluated as reciprocal sums
so each argument occurs once. A zero denominator cannot certify a leaf.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def initial : Cell
  | 0 => ⟨0,2,1⟩
  | 1 => ⟨0,10,1⟩
  | _ => ⟨0,1,1⟩

def inc (x : Fr) := 1/(1/x+1)
def gap (x : Fr) := x/(1-x)

def kl (b : Cell) := (1+(b 3).lo)^2
def dl (b : Cell) := 1-(b 3).hi^2
def vl (b : Cell) := dl b*(b 2).lo
def vh (b : Cell) := (1-(b 3).lo^2)*(b 2).hi
def xl (b : Cell) := (b 0).lo*(b 1).lo
def xh (b : Cell) := (b 0).hi*(b 1).hi
def ul (b : Cell) := xl b*vl b
def uh (b : Cell) := xh b*vh b
def zl (b : Cell) := xl b*(b 2).lo
def zh (b : Cell) := xh b*(b 2).hi
def bl (b : Cell) := (b 0).lo*vl b
def al (b : Cell) := kl b*(b 1).lo
def fee (b : Cell) := 2*inc (al b*vl b)+inc (bl b)+gap (ul b)
def ml (b : Cell) := 2*(1/(1/al b+vh b))+1/(1/(b 0).lo+vh b)+xl b/(1-ul b)
def Rh (b : Cell) :=
  ((b 3).hi * (1 + (b 0).hi * (b 2).hi)) ^ 2 / ((1 - zh b) * (1 - (b 2).hi))
def share (b : Cell) := 2*inc ((b 0).hi/kl b)

/-- Each comparison would contradict one of the strict physical readings. -/
def ok (i : ℕ) (b : Cell) : Bool :=
  match i with
  | 4 => ((999:Fr)/1000).valid (vl b)
  | 5 => (1:Fr).valid (ul b+vl b+bl b)
  | 6 => (1:Fr).valid (fee b)
  | 7 => (Rh b*(b 1).hi).valid
      ((b 0).lo+(kl b-Rh b)*dl b*((b 1).lo-2*(b 0).hi/kl b))
  | 8 => (share b/(1+al b)+2*inc (b 1).hi/(1+(b 0).lo)+4*gap (uh b)*gap (vh b)).valid
      (1+gap (zl b)*gap (b 2).lo)
  | 9 => (share b+2*inc (b 1).hi+gap (zh b)).valid (1+2*gap (ul b))
  | 10 => (4*inc ((1-fee b)/ml b)+2*inc (b 0).hi+4*gap (vh b)).valid
      (1+gap (b 2).lo)
  | 11 => (1:Fr).valid (xl b)
  | _ => false

end Test

end
end SPR.N8.Fourth
