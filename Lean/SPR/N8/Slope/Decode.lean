import SPR.N8.Slope.Unpack

/-!
# Reversing the scale and paying the correction with the width inequality
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue

namespace Test

theorem decode {h u t V z : ℝ} (hp : 0 ≤ h) (h1 : h < 1) (up : 0 ≤ u)
    (u1 : u < 1) (tp : 0 ≤ t) (t1 : t < 1) (vp : 0 ≤ V) (zp : 0 ≤ z)
    {x n a w k D : ℝ} (he : x = t * V) (hn : n = x * (1 + z)) (ha : a = 2 + V)
    (hk : x = a * k) (hw : u * x = a * w) (hh : 0 < H h t w)
    (hd : H h t w * D = L h t n x w) (hl : (1 - h) * x * z ≤ 1) :
    0 ≤ total h t n x w k D := by
  have hc := evaluated hp h1 up u1 tp t1 vp zp
  simp only [form,N,Nat.cast_one,Nat.cast_ofNat,← he,← hn,← ha] at hc
  have hh' :
      a*(coeff h t+t*(2-h*t))+(3-2*h*t)*(u*x) = a*H h t w := by
    rw [hw,H]; ring
  have hl' : a*(t*(3-h*t)+t^2)*delta h n x+
      (3-2*h*t)*(a*(n*x)+u*x*(n*x-(n+x)-h*(n*x))) = a*H h t w*D := by
    rw [hw,mul_assoc a _ D,hd,L,cost]
    ring
  have hm : 0 ≤ 48*V*z*u*a^4*(1-u)*(1-h)^3*(1-t)^5*x^2*t*(1-(1-h)*x*z) := by
    have := sub_pos.mpr u1
    have := sub_pos.mpr h1
    have := sub_pos.mpr t1
    have := sub_nonneg.mpr hl
    positivity
  have ht := hm.trans (sub_nonneg.mp hc)
  unfold coeff at hh'
  unfold delta at hl'
  rw [hh',hl',hw] at ht
  apply nonneg_of_mul_nonneg_right _ (mul_pos (pow_pos
    (show 0 < a by linarith only [ha,vp]) 6) hh)
  rw [← packed h t x n a w k D hk]
  exact ht

end Test

end
end SPR.N8.Slope
