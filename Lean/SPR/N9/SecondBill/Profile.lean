import SPR.N9.SecondBill.Pack
import SPR.N9.SecondBill.Basis

/-!
# The four factors on the radius chart
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace Pack

def raw (e : Expr) : Pack := ⟨⟨0,0,0,0⟩,e⟩
def offset : Pack := ⟨⟨1,0,0,0⟩,N 1⟩
def radial : Pack := ⟨⟨0,1,0,0⟩,N 1⟩
def scale : Pack := ⟨⟨0,0,1,0⟩,N 1⟩
def excess : Pack := ⟨⟨0,0,0,1⟩,N 1⟩

def atChart (high lower small : Bool) :=
  let h := scale * (if small then excess else N 1)
  let d := h * offset
  let i := d * (raw (.var 1) * (raw (.var 1) + N 2))
  let g := d * radial^2
  let j := offset * radial^3 * (if small then N 1 else excess)
  let t := j * raw (.var 2)
  let R := j * raw (.var 3)
  let b := j * scale
  let z := basis high lower h (h * raw (.var 0)) i t R j d g b
    (if small then g^3 else b^2) (if small then d else N 1)
  if lower && small then (h*d+t*b)*z else z

def check (high lower small : Bool) := Radix.check 5 (atChart high lower small).core

end Pack

end
end SPR.N9.SecondBill
