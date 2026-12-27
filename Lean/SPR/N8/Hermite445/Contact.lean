import SPR.N8.Hermite445.Width
import SPR.N8.Twin.Factor

/-!
# Separating the first Taylor terms at a double contact
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial


open Filter Topology

/-- A monic quartic with a distinguished double root, compared to
a function with the first two weak even factors removed. -/
structure Arc where
  r : ℝ
  s : ℝ
  τ : ℝ
  L : Twin.Pair

namespace Arc

variable (A : Arc)

def D (t : ℝ) := (t-A.r)*(A.s-t)
def slope (t : ℝ) := A.r+A.s-2*t
def W (t : ℝ) := (t-A.τ)^2*A.L.val t
def grad (t : ℝ) :=
  2*(t-A.τ)*A.L.val t + (t-A.τ)^2*(2*t-2*A.L.m)

theorem dD (t : ℝ) : HasDerivAt A.D (A.slope t) t := by
  convert! ((hasDerivAt_id' t).sub_const A.r).mul ((hasDerivAt_id' t).const_sub A.s) using 1
  unfold slope
  ring

theorem dW (t : ℝ) : HasDerivAt A.W (A.grad t) t := by
  have hL : HasDerivAt A.L.val (2*t-2*A.L.m) t := by
    convert! (((hasDerivAt_id' t).pow 2).sub
      ((hasDerivAt_id' t).const_mul (2*A.L.m))).add_const A.L.p using 1
    ring
  convert! (((hasDerivAt_id' t).sub_const A.τ).pow 2).mul hL using 1
  simp only [grad, Pi.pow_apply]
  ring

/-- Both contact conditions refer to the same scalar function. -/
structure Touch (k : ℝ → ℝ) (a : ℝ) : Prop where
  eq : A.W a = A.D a*k a
  near : ∀ᶠ t in 𝓝 a, A.D t*k t ≤ A.W t

theorem tangent {k : ℝ → ℝ} {a d : ℝ} (H : A.Touch k a) (h : HasDerivAt k d a) :
    A.grad a = A.slope a*k a + A.D a*d := by
  have hm : IsLocalMin (fun t => A.W t - A.D t*k t) a := by
    filter_upwards [H.near] with t ht
    change A.W a - A.D a*k a ≤ A.W t - A.D t*k t
    rw [H.eq,sub_self]
    exact sub_nonneg.mpr ht
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((A.dW a).sub ((A.dD a).mul h)))

end Arc

end
end SPR.N8.Hermite445
