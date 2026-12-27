import SPR.N9.Large66.Test
import SPR.N9.Short66.Price

/-!
# Reciprocal chart of the exact lower-bound polynomial
-/
namespace SPR.N9.Large66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

open Set

set_option maxHeartbeats 1500000 in
-- Interpret the polynomial with the five given real coordinates.
theorem box {z l s u t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ tab z l s u t := by
  have h (j : ℕ) : Short66.args z l s u t j ∈ Icc (0:ℝ) 1 := by
    match j with
    | 0 => exact hz
    | 1 => exact hl
    | 2 => exact hs
    | 3 => exact hu
    | j+4 => exact ht
  exact cube (e := entry) (n := 5) check (Short66.args z l s u t) (fun j => (h j).1) (fun j _ => (h j).2)

def estimate (z l s x y : ℝ) :=
  (1-s)*(l-s*x/9)^2/4 + s*((9+z*y*x)*(9+y*x)*(9*l+(2-s)*x)/(18*(9+x)^2))^2

set_option maxHeartbeats 1500000 in
-- Work with B and J independent until the positive denominator has been cleared.
theorem table_spec (z l s x J B : ℝ) (hz : 0 < z) (hx : 0 < x) (hb : 0 < B) :
    table z l s x J B = (price z l (J/B)-estimate z l s x (J/B)) *
      (4*81*(1+z)^2*B^4*(9+x)^4) := by
  simp only [table,N,price,root,estimate]
  norm_num
  field_simp
  ring

end
end SPR.N9.Large66
