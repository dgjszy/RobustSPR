import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Products and first derivatives at a pole

Jet f a b records a value a and derivative ab, so relative derivatives
of the nonvanishing factors are added, without expanding the product.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


open Filter Topology

structure Jet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  val : f 0 = a
  diff : HasDerivAt f (a*b) 0

namespace Jet
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem mul (h : Jet f a b) (k : Jet g c d) :
    Jet (fun x => f x * g x) (a * c) (b + d) := by
  refine ⟨by rw [h.val,k.val],?_⟩
  convert h.diff.mul k.diff using 1
  rw [h.val,k.val]
  ring

theorem square (h : Jet f a b) : Jet (fun x => f x ^ 2) (a ^ 2) (2 * b) := by
  simpa only [pow_two,two_mul] using h.mul h

theorem head (v : ℝ) : Jet (fun x => 1 + v * x) 1 v := by
  refine ⟨by ring,?_⟩
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul v).const_add 1)

theorem minus (v : ℝ) : Jet (fun x => 1 - v * x) 1 (-v) := by
  simpa only [neg_mul,← sub_eq_add_neg] using head (-v)

theorem tail {v : ℝ} (hv : v ≠ 0) : Jet (fun x => x + v * 1) v (1 / v) := by
  refine ⟨by ring,?_⟩
  rw [mul_one_div,div_self hv]
  simpa using (hasDerivAt_id' (0:ℝ)).add_const v

theorem sub {v : ℝ} (hv : v ≠ 0) : Jet (fun x => x - v * 1) (-v) (-(1 / v)) := by
  simpa [sub_eq_add_neg] using tail (neg_ne_zero.mpr hv)

theorem same (h : Jet f a b) (k : Jet g c d)
    {u : ℝ → ℝ} (hp : DifferentiableAt ℝ u 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), f x = g x + x * u x) :
    a * b = c * d + u 0 := by
  have hh := k.diff.add ((hasDerivAt_id' (0:ℝ)).mul hp.hasDerivAt)
  have hi := h.diff.unique (hh.congr_of_eventuallyEq he)
  simpa using hi

end Jet

end
end SPR.N8.Horizontal
