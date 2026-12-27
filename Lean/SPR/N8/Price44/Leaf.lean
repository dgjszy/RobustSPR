import SPR.N8.Certificate.Grid

/-!
# Rational cell tests for the early chord and the late double contacts
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def initial : Cell := fun _ => ⟨0,1,1⟩

variable (c : Cell)

def i := ((c 0).lo).lower (c 1).lo
def I := (c 0).hi
def b := (c 1).lo
def B := ((c 1).hi).upper (I c)
def J := (c 2).hi
def d := (c 3).lo
def D := (c 3).hi
def h := (c 4).lo
def H := (c 4).hi

def m := 1-(1-b c)*D c
def M := 1-(1-B c)*d c
def t := b c*d c/M c
def T := (J c).upper (B c*D c/(1-(1-B c)*D c))
def j := (c 2).lo.lower (t c)
def v := t c/J c
def V := (1:Fr).upper (T c/j c)

def mix (a u : Fr) := 1-(1-a)*(1-u)
def l := mix (b c) (j c)
def L := mix (B c) (J c)
def U := mix (B c) (T c)
def Z := ((B c).upper (1-i c)).upper (U c*L c/(1-T c*J c))
def room := 1-h c-(m c-Z c*H c)*(j c-T c)
def rho := (1:Fr).lower (i c/B c)
def alpha (w : Fr) := 1-(i c-w)*(1-J c)/(J c+w*(1-J c))
def rate (w : Fr) :=
  (2 : Fr).upper (alpha c w * room c / ((1 - room c) * rho c + i c * room c))
def twice (w : Fr) :=
  let r := B c*rate c w
  (B c).upper (r / (1 + r))
def w₁ := twice c (B c)
def e := rate c (w₁ c)
def w := twice c (w₁ c)
def F := (1/(1-B c) : Fr).upper (room c*(1+alpha c (w₁ c)/rho c))

def theta :=
  let r := (e c/(rho c*(1+b c*e c)) : Fr).upper (w c/i c)
  1 - r * (1 - (i c - w c) * (1 - J c) / J c)

def ZT (x : Fr) := 1-Z c*(1-x)
def gain :=
  let x := 1-T c*J c+(b c-Z c)*(1-T c)*(1-J c)
  let y := h c*ZT c (t c)*ZT c (j c)/B c
  (((l c) ^ 2 : Fr).lower ((l c) ^ 2 * (1 - I c) / B c)).lower ((1 - I c) * (x + y)) / I c

def db := ((1+l c)^2-(1-(2*b c+l c))^2)/4

def psi (p : Fr) :=
  let u := if (1:Fr).le (3*i c) then t c else T c
  2 * p + u / i c - (1 + 3 * u)
def cost (p : Fr) := (3*M c+1 : Fr).upper (M c*psi c p)
def price (p : Fr) :=
  let x := d c+M c*F c*psi c p
  let y := D c+(1-(1-B c)*D c)*F c*psi c p
  e c + (D c + F c * cost c p : Fr).upper (x.lower y)

def test (idx : ℕ) (p : Fr) :=
  match idx with
  | 10 => p.valid (v c)
  | 11 => (F c*H c*L c*(1-b c)*p^3 : Fr).valid
      (27/4*gain c*(1-Z c*H c)*t c*j c*d c)
  | 12 => (H c*price c p).valid
      (gain c*db c*(1+(1-M c)*(1/p-1))^2)
  | _ => ((D c+e c+F c*cost c p)*I c).valid
      ((1-I c)*ZT c (t c)*ZT c (j c))

def cubic (p : Fr) :=
  let k := 1-2*v c/3
  let K := 1-2*V c/3
  let z := if (2*p : Fr).le 3 then k else K
  let a := 2+z-(1+z)*(2*p/3)
  let r := theta c*(1-2*T c/3)^5*(1+2*d c/(3*M c*F c))
  (4 * k * a ^ 3 : Fr).valid (9 * r * (1 + k) ^ 2)

def ok (idx guess : ℕ) (c : Cell) :=
  match idx with
  | 5 => (I c).valid (b c)
  | 6 => (J c).valid (t c)
  | 7 => (room c).valid 0
  | 8 => (alpha c (B c)).valid 0
  | 9 => (alpha c (w₁ c)).valid 0
  | _ =>
    if guess == 0 then test c idx (1+V c)
    else
      let p := (⟨guess-1,32⟩ : Fr)
      cubic c p && test c idx p

end Test

end
end SPR.N8.Price44
