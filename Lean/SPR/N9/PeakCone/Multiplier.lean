import SPR.N9.PeakCone.Right

/-!
# The quadratic error is paid by the same profitable term
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Params
variable (P : Params)

theorem right {m : ℕ} (hm : P.live m) (hr : P.a^2 < P.reward m P.l)
    {x b : ℝ} (hx : x*P.l = 2) (hl : 10 < P.l) (hb : b = P.reward m P.l - P.a^2) :
    x*b < P.a ∧ 1 ≤ P.multiplier b x ∧
      x^2 * P.multiplier b x * total 4 P.a P.e P.l ≤ 1+x*slope 4 P.e := by
  have w := P.window hm hr
  have hp := pos_of_mul_pos_left (show 0 < x*P.l by linarith) P.lp.le
  have ht := P.positive4 hm hr
  have ha := P.ap
  have hs := P.slope4 w
  have hz : 0 < b := by linarith
  have hh := P.shifted_bound hm w (x := x/2) (by linarith) (by linarith)
    (by nlinarith) hb
  have h :
      x^2*(1+P.a*x)^2 * total 4 P.a P.e P.l * P.a ≤
        (1+x*slope 4 P.e)*(P.a-x*b) := by
    unfold total
    linear_combination hh + P.a*x*(1+P.a*x)^2*slope 4 P.e * hx
  have hd : 0 < P.a-x*b := pos_of_mul_pos_right
    ((by positivity : 0 < x^2*(1+P.a*x)^2 * total 4 P.a P.e P.l * P.a).trans_le h)
      (by positivity)
  have hy : 0 < 1-x*b/P.a := sub_pos.mpr ((div_lt_one ha).mpr (sub_pos.mp hd))
  refine ⟨sub_pos.mp hd,?_,?_⟩
  · apply (le_div_iff₀ hy).mpr
    nlinarith [div_pos (mul_pos hp hz) ha, mul_pos ha hp,sq_nonneg (P.a*x)]
  · unfold multiplier
    rw [← mul_div_assoc,div_mul_eq_mul_div,(div_le_iff₀ hy)]
    apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc (1+_), sub_mul, div_mul_cancel₀ _ ha.ne',one_mul]
    exact h

end Params

end
end SPR.N9.PeakCone
