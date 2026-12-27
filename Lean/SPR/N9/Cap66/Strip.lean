import SPR.N9.Cap66.Compact

/-!
# Two polynomial prices on the unbounded strip
-/
namespace SPR.N9.Cap66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

inductive Band | low | mid | high

def left : Band → ℕ
  | .low => 210
  | .mid => 504
  | .high => 575

def size : Band → ℕ
  | .low => 294
  | .mid => 71
  | .high => 25

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def offset (b : Band) (large : Bool) (r : R) : R :=
  if large then match b with
    | .high => N 700
    | _ => N 3000-N 4*r
  else N 700

def fee (b : Band) (r : R) := match b with
  | .low => r
  | _ => N 504

def checkPrice (large paid : Bool) (r v d : R) :=
  let a := (N 1800+N 3*v)^4
  let b := (N 3*v+N 2*r)^4
  let j := N 16*r*v^2 - if paid then N 12*r*(d*v-N 360000) else N 0
  let m := N 3240000*v
  if large then j*(a-b)-m*a else j*a-N 4*m*b

def strip (b : Band) (large paid : Bool) (x y : R) :=
  let r := N (left b)+N (size b)*x
  let v := offset b large r+N 600*y
  checkPrice large paid r v (fee b r)

end

def formula (b : Band) (large paid : Bool) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  (N 1+y)^16*strip b large paid x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem strip_check (b : Band) (large paid : Bool) :
    Good (project 1 (formula b large paid)) := by
  cases b <;> cases large <;> cases paid <;> exact Radix.sound (n := 2) (by decide +kernel)

end
end SPR.N9.Cap66
