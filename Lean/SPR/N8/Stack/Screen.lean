import SPR.N8.Stack.Scale

/-!
# The simultaneous tests retained in the compressed cover

The two inequalities in W use the true third upper root G. It need not
follow the third weak even root.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

def tangent (a b c s : ℝ) :=
  let h := 1-s
  let p := 2*(a+b)+c
  let e := a^2+4*a*b+b^2+2*(a+b)*c
  let f := 2*a*b*(a+b)+(a^2+4*a*b+b^2)*c
  let g := (a*b)^2+2*a*b*(a+b)*c
  let v := e*s^3+f*h*s^2+g*h^2*s+(a*b)^2*c*h^3
  s * v < (p - 1) * (p * s ^ 4 + h * v)

/-- Each field follows from a comparison at an actual contact or root. -/
structure Observations (F : Scale) : Prop where
  ba : F.b < F.a
  ab : F.b ≤ 1-F.a
  gp : 0 < F.g
  early : F.A ≤ 2*F.b
  late : F.A < F.E
  total : 1 < 2*(F.a+F.b)+F.A
  test : ∀ a b c s : ℝ, F.a ≤ a → F.b ≤ b → F.A ≤ c → 0 < s → s ≤ F.s →
    tangent a b c s
  inner : ∀ l, 0 ≤ l → l ≤ F.A →
    (F.a-F.D l)*F.I ≤ F.q*(1-F.a+F.D l)+F.R*(1-F.s)*F.D l
  edge : F.q < F.G
  outer : F.G-F.q ≤ F.R*(1-F.s)/(1-F.δ)
  remote : F.G < F.W
  high : F.R < F.W
  mass : F.W ≤ F.V*(F.s+1/F.d)
  width : 2*(1-F.I)*(1+F.q)+(max 0 (1-F.I-(F.G-F.q)))^2 < (F.W-F.q)*(F.W+F.I)
  peak : ∀ t, F.I < t → t < 1 →
    (1-t)*(t-F.I)*(t+F.q)*(F.W+t) < (F.G-F.q)*(1+F.G)*(F.I+F.G)*(F.W-F.G)

/-- The long gap case used in the octic, also available after translation
when the same two-factor reach bound holds. -/
structure Screen (F : Scale) : Prop extends Observations F where
  small : F.d < 1
  span : F.d*F.s*(1-F.m) < F.m*(1-F.d)
  extra : F.I ≤ 4*F.s*(F.V/(1+(1-F.y)/2))^2

namespace Screen

variable {F : Scale} (h : Screen F)

include h

theorem start : 1 / 2 < F.a + 2 * F.b := by linarith only [h.early,h.total]
theorem first : 1 / 8 < F.a := by linarith only [h.start,h.ba]
theorem second : F.b ≤ 1 / 2 := by linarith only [h.ba,h.ab]
theorem dp : 0 < F.δ := mul_pos F.yp h.gp
omit h in
theorem dt : F.δ < 1 := (mul_lt_of_lt_one_right F.yp F.gt).trans F.yt
theorem mpos : 0 < F.m := by
  have hm : F.m < 1 := sub_lt_self _ (div_pos
    (mul_pos (sub_pos.mpr F.at') (sub_pos.mpr (pow_lt_one₀ F.kp.le F.kt (by decide))))
    (add_pos one_pos F.qp))
  exact pos_of_mul_pos_left ((mul_pos F.zp (sub_pos.mpr hm)).trans h.span)
    (sub_pos.mpr h.small).le

theorem ceiling : F.z / (1 - F.y) < F.m := by
  rw [div_lt_iff₀ (sub_pos.mpr F.yt),Scale.z,Scale.y]
  linarith only [h.span]

end Screen

end
end SPR.N8.Stack
