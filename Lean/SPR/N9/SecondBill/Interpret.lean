import SPR.N9.SecondBill.Map
import SPR.N9.Radial.Region

/-!
# Recover the original uncompressed comparison
-/
namespace SPR.N9.SecondBill
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace Pack

def formula (high l s : Bool) (h D i t R j : ℝ) :=
  let d := h + D
  let g := d + i
  let b := t + R + j
  let z := basis high l h D i t R j d g b (if s then g^3 else b^2) (if s then d else N 1)
  if l && s then (h*d+t*b)*z else z

theorem chart (high l s : Bool) (D x t R y : ℝ) :
    eval (Radial.args D x t R y) (atChart high l s) =
      Radial.chart (formula high l s) s D x t R y := by
  have hd (h : ℝ) : h + h * D = h * (1+D) := by ring
  have hg (d : ℝ) : d + d * (x * (x + ↑(2 : ℕ))) = d * (1+x)^2 := by push_cast; ring
  have hb (j : ℝ) : j*t + j*R + j = j * (t+R+1) := by ring
  cases l <;> cases s <;>
    simp only [atChart,Radial.chart,formula,Bool.and_true,Bool.and_false,Bool.false_eq_true,
      if_true,if_false,map,product,power,sum,var,off,mag,rad,extra,numeric,Radial.args] <;>
    simp only [Cross.Cone.N,Nat.cast_one,hd,hg,hb]

theorem valid {high l s : Bool} (hc : check high l s = true) :
    Radial.cone (formula high l s) s := by
  intro D x t R y hd hx ht hr hy
  rw [← chart]
  exact sound _ _ (Radial.inputs hd hx ht hr hy) hc

end Pack

end
end SPR.N9.SecondBill
