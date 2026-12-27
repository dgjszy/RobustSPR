import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Nonnegative divided differences at the repeated nodes a, a, b, b
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial


/-- The divided differences at all contiguous sublists of the four nodes.
The product rule uses only these ten quantities. -/
structure Jet (a b : ℝ) (f : ℝ → ℝ) where
  l : ℝ
  c : ℝ
  r : ℝ
  p : ℝ
  q : ℝ
  u : ℝ
  ap : 0 ≤ f a
  bp : 0 ≤ f b
  lp : 0 ≤ l
  cp : 0 ≤ c
  rp : 0 ≤ r
  pp : 0 ≤ p
  qp : 0 ≤ q
  up : 0 ≤ u
  left : HasDerivAt f l a
  right : HasDerivAt f r b
  base : f b - f a = (b-a)*c
  lo : c-l = (b-a)*p
  hi : r-c = (b-a)*q
  diff : q-p = (b-a)*u

namespace Jet

variable {a b : ℝ} {f g : ℝ → ℝ} (F : Jet a b f) (G : Jet a b g)

def add : Jet a b (fun t => f t + g t) := by
  refine ⟨F.l+G.l, F.c+G.c, F.r+G.r, F.p+G.p, F.q+G.q, F.u+G.u,
    add_nonneg F.ap G.ap, add_nonneg F.bp G.bp, add_nonneg F.lp G.lp, add_nonneg F.cp G.cp,
    add_nonneg F.rp G.rp, add_nonneg F.pp G.pp, add_nonneg F.qp G.qp, add_nonneg F.up G.up,
    F.left.add G.left, F.right.add G.right, ?_, ?_, ?_, ?_⟩
  · linear_combination F.base + G.base
  · linear_combination F.lo + G.lo
  · linear_combination F.hi + G.hi
  · linear_combination F.diff + G.diff

/-- Leibniz rule on each contiguous sublist. -/
def mul : Jet a b (fun t => f t * g t) := by
  have := F.ap
  have := F.bp
  have := G.ap
  have := G.bp
  have := F.lp
  have := F.rp
  have := F.cp
  have := F.pp
  have := F.qp
  have := F.up
  have := G.lp
  have := G.rp
  have := G.cp
  have := G.pp
  have := G.qp
  have := G.up
  refine ⟨F.l*g a+f a*G.l, f a*G.c+F.c*g b, F.r*g b+f b*G.r,
    f a*G.p+F.l*G.c+F.p*g b, f a*G.q+F.c*G.r+F.q*g b,
    f a*G.u+F.l*G.q+F.p*G.r+F.u*g b, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    F.left.mul G.left, F.right.mul G.right, ?_, ?_, ?_, ?_⟩
  · linear_combination f a * G.base + g b * F.base
  · linear_combination f a * G.lo + F.l * G.base + g b * F.lo
  · linear_combination f a * G.hi + G.r * F.base + g b * F.hi
  · linear_combination f a * G.diff + F.l * G.hi + G.r * F.lo + g b * F.diff

end Jet

end
end SPR.N8.Hermite445
