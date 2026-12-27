import SPR.N8.Hermite445.Contact

/-!
# The monic quadratic left by the first double contact
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial

namespace Arc

variable {a b : ℝ} {k : ℝ → ℝ} (A : Arc) (F : Jet a b k)

def linear := 2*(a-A.τ) + 2*a-2*A.L.m + F.l

def rem (t : ℝ) :=
  A.L.val a + 2*(a-A.τ)*(2*a-2*A.L.m) + (a-A.τ)^2 + k a - A.slope a*F.l +
    (t-a)*A.linear F + (t-a)^2

def rise (t : ℝ) := A.linear F + 2*(t-a)

theorem expand (h : A.Touch k a) (t : ℝ) :
    A.W t = A.D t*(k a + (t-a)*F.l) + (t-a)^2*A.rem F t := by
  have he := h.eq
  have hg := A.tangent h F.left
  unfold W D at he
  unfold grad slope D at hg
  unfold W rem linear D slope
  unfold Twin.Pair.val Twin.quad at *
  linear_combination he + (t-a)*hg

theorem expand_grad (h : A.Touch k a) (t : ℝ) :
    A.grad t = A.slope t*(k a + (t-a)*F.l) + A.D t*F.l +
      2*(t-a)*A.rem F t + (t-a)^2*A.rise F t := by
  have hg := A.tangent h F.left
  unfold grad slope D at hg
  unfold grad rem rise linear D slope
  unfold Twin.Pair.val Twin.quad at *
  linear_combination hg

theorem translate (t : ℝ) :
    A.rem F t = A.rem F b + (t-b)*A.rise F b + (t-b)^2 := by
  unfold rem rise
  ring

end Arc

end
end SPR.N8.Hermite445
