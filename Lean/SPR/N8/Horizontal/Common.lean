import SPR.N8.Certificate.Grid

/-!
# Directed rational bounds on the five-parameter cells

Coordinates are a, η, k, w, τ, in this order. When a denominator vanishes
the corresponding directed bound can still be propagated algebraically.
Only terminal tests with positive denominators succeed.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def initial : Cell
  | 2 => ⟨0,3,1⟩
  | _ => ⟨0,1,1⟩

def valid (b : Cell) : Bool := decide (0 < (b 0).d*(b 1).d*(b 2).d*(b 3).d*(b 4).d)

def oh (b : Cell) := (b 0).hi*(b 1).hi
def ml (b : Cell) := (b 0).lo*((b 2).lo/(b 3).hi)^2
def zl (b : Cell) := (b 1).lo*(b 3).lo*(b 4).lo
def zh (b : Cell) := (b 1).hi*(b 3).hi*(b 4).hi
def sl (b : Cell) := (b 3).lo*zl b
def sh (b : Cell) := (b 3).hi*zh b
def jh (b : Cell) := (b 1).hi*(b 3).hi^2
def height (b : Cell) := 1+(b 3).hi^2+(b 2).hi*(1+oh b)
def charge (b : Cell) := zh b+(1+oh b)*((b 2).hi/(b 3).lo)

def loss (b : Cell) :=
  (1 : Fr).upper ((charge b / (1 + 3 * zl b)).upper ((1 - (b 4).lo) * charge b / (1 - zh b)))

def pay (b : Cell) :=
  let m := ml b
  let g := (1-(b 1).hi)*m+(b 2).lo*(b 4).lo*((b 0).lo+(b 1).lo)
  let p := (1-(b 1).hi)*((1-loss b)/2)+(b 2).lo*(b 4).lo*((b 0).lo+(b 1).lo)
  (zh b ^ 2 * height b).valid (m * g) || (zh b ^ 2 * height b).valid (m * p)

def small (b : Cell) :=
  let g := jh b/(b 2).lo
  (b 1).hi * (3 + 3 * g + g ^ 2 + (b 3).hi ^ 2 * (b 4).hi * height b / (b 2).lo ^ 2) / (1 -
      (b 0).hi)

def half (b : Cell) :=
  let j := jh b
  let t : Fr := 1/2
  let c := (1-j)*(1-j*t)*(1+(b 2).lo*t)*(1+(b 0).lo*(b 2).lo)
  ((1 - 1 / small b * t) ^ 2).valid (t * (1 - (b 3).hi ^ 2 * small b) * c)

def near (b : Cell) := 1/(1+(b 2).hi/sl b)
def far (b : Cell) := 1/(1+(b 2).lo/sh b)

def mid (b : Cell) :=
  let p := 1-1/(1+(b 2).hi/(b 3).lo)
  let q := 1-1/(1+((b 2).hi/(b 3).lo+zh b))
  let r := 1/(2+(b 2).lo/sh b)
  let u := 1/(2+(b 2).hi/sl b)
  let v := 1-far b
  let num := q*(1-u)*(1-(b 0).lo*v)*(1-(b 1).lo*v)
  let d := 2*q*(1-(1-q)*(1-zh b))*(2+p*(1+oh b))
  let lhs := ((1-r)*(1-loss b*r))^2
  decide (0 < lhs.d * (num ^ 2 + d).d) &&
    decide ((num ^ 2 + d).n * lhs.d < lhs.n * (num ^ 2 + d).d)

end Test

end
end SPR.N8.Horizontal
