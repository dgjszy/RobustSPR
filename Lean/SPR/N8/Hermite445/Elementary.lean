import SPR.N8.Hermite445.Differences
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Elementary factors with positive divided differences
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial


namespace Jet

variable {a b : ℝ}

def constant {c : ℝ} (hc : 0 ≤ c) : Jet a b (fun _ => c) := by
  refine ⟨0,0,0,0,0,0,hc,hc,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩ <;> ring

def axis (ha : 0 < a) (hb : a < b) : Jet a b (fun t => t) := by
  refine ⟨1,1,1,0,0,0,ha.le,(ha.trans hb).le,zero_le_one,zero_le_one,zero_le_one,
    le_rfl,le_rfl,le_rfl,hasDerivAt_id' _,hasDerivAt_id' _,?_,?_,?_,?_⟩ <;> ring

def power (ha : 0 < a) (hb : a < b) (n : ℕ) : Jet a b (fun t => t^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact constant zero_le_one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (axis ha hb)

private theorem recip_slope {x t : ℝ} (h : t < x) :
    HasDerivAt (fun r : ℝ => 1/(x-r)) (1/(x-t)^2) t := by
  simp only [one_div]
  convert ((hasDerivAt_id' t).const_sub x).inv (sub_pos.mpr h).ne' using 1
  ring

def recip {x : ℝ} (hab : a < b) (h : b < x) : Jet a b (fun t => 1/(x-t)) := by
  have ha := sub_pos.mpr (hab.trans h)
  have hb := sub_pos.mpr h
  refine ⟨1/(x-a)^2, 1/((x-a)*(x-b)), 1/(x-b)^2,
    1/((x-a)^2*(x-b)), 1/((x-a)*(x-b)^2), 1/((x-a)^2*(x-b)^2),
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, recip_slope (hab.trans h), recip_slope h, ?_,?_,?_,?_⟩
  all_goals
    field_simp
    ring

def fraction {x y : ℝ} (hab : a < b) (hx : b < x) (hy : x ≤ y) :
    Jet a b (fun t => 1+(y-x)*(1/(x-t))) :=
  (constant zero_le_one).add ((constant (sub_nonneg.mpr hy)).mul (recip hab hx))

end Jet

end
end SPR.N8.Hermite445
