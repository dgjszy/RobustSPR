import SPR.N8.Dyadic.Arithmetic

/-!
# Three-coordinate subdivision for the single-end comparison
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic

/-- Closed intervals for l, o and a. -/
structure Cell where
  l : Nat
  L : Nat
  o : Nat
  O : Nat
  a : Nat
  A : Nat

namespace Cell
def root : Cell := ⟨0,unit,0,unit,0,unit⟩
variable (b : Cell)

def order : Cell := {b with L := min b.L (unit-b.o), O := min b.O (unit-b.l)}

def rad :=
  let x := high b.O b.O
  topRoot (x + x + high (high b.L b.L) (unit + x + x))

/-- Bound the signed product (2l-1)o by separating its two parts. -/
def base := b.rad + b.L + b.L + high b.O (b.L + b.L - unit)
def debt := unit + down b.o (unit - (b.L + b.L))

def gain :=
  high (unit + unit + high b.A b.O) (min (unit / 4) (high b.O (unit-b.o)))
def cost :=
  let y := unit + down b.a b.o
  let v := down (unit-b.O) y
  quot (down b.l (down v v)) (unit - down (down b.a b.o) b.l)

def J :=
  let v := if b.cost ≤ b.gain then unit-b.a else unit-b.A
  b.base + high v b.gain - (b.debt + down v b.cost)

def T := max (unit / 5) (unit - quoHi (16 * high b.L b.O) (5 * unit))
def J₂ := b.base + b.T - (b.debt + b.o)

def U :=
  let y := down b.a b.o
  let v := unit-b.O
  let p := down (down b.l b.l) (unit - high b.O b.O)
  let q := high (high b.O b.O) (high (unit-b.o) (unit-b.l))
  let r := down (down (down y b.l) (down (b.l+b.o) v))
    (unit - b.L + down b.o (unit - high b.A b.L))
  p + r - q

def s := unit - (b.l + b.o)
def S := quoHi (high b.s b.O) b.T
def F := high (4 * high b.O (high b.L b.L)) (cap (unit-b.a) (unit-b.O))
def G := quoHi b.L (unit + quot (4 * (unit-b.O)) (5 * b.A))

def reject (m j v : Nat) : Bool :=
  let u := quot m b.A
  j ≤ u || high v j + min b.F (high (b.G-v) (j-u)) ≤ b.U

def done : Bool :=
  high b.O b.s ≤ down b.a (b.U-b.F) ||
    (b.reject b.o b.J b.s && b.reject b.T b.J₂ b.S)

def cut : Cell × Cell :=
  let x := 4 * (b.L-b.l)
  let y := 4 * (b.O-b.o)
  let z := b.A-b.a
  if max y z ≤ x then
    let i := (b.l+b.L)/2
    ({b with L := i},{b with l := i})
  else if z ≤ y then
    let i := (b.o+b.O)/2
    ({b with O := i},{b with o := i})
  else
    let i := (b.a+b.A)/2
    ({b with A := i},{b with a := i})

/-- Check both halves. An endpoint on the cut belongs to both. -/
def scan : Nat → Cell → Bool
  | 0, b => b.order.done
  | n+1, b =>
    let t := b.order
    if t.done then true else scan n t.cut.1 && scan n t.cut.2

end Cell

end
end SPR.N9.FifthBox
