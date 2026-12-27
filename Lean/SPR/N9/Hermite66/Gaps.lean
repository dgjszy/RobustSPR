import SPR.N9.Hermite66.Scale
import SPR.N9.Hermite66.Normalized

/-!
# Both Hermite tests in physical coordinates
-/
namespace SPR.N9.Hermite66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

variable (i : Fin 5) (j k : Fin 2) (t : Bool)
variable {H a b d e : ℝ}

private theorem liftTest {c : ℝ} (hc : 0 < c) (s : Bool)
    (h : 0 ≤ raw i j k s t (H/c) (a/c) (b/c) (d/c) (e/c)) :
    0 ≤ raw i j k s t H a b d e := by
  have hp := mul_nonneg (pow_pos hc (mass i j k + if t then 18 else 17)).le h
  rw [← homogeneous] at hp
  simpa only [mul_div_cancel₀ _ hc.ne'] using hp

/-- The two closed normalizations cover the equality a=H. -/
theorem general (hh : 0 < H) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ raw i j k false t H a b d e := by
  rcases le_total a H with h | h
  · apply liftTest i j k t ha
    have h₁ := near i j k t (sub_nonneg.mpr ((one_le_div ha).mpr h))
      (div_pos hb ha).le (div_nonneg hd ha.le) (div_nonneg he ha.le)
    rw [div_self ha.ne']
    simpa only [add_sub_cancel] using h₁
  · apply liftTest i j k t hh
    have h₁ := far i j k t (sub_nonneg.mpr ((one_le_div hh).mpr h))
      (div_pos hb hh).le (div_nonneg hd hh.le) (div_nonneg he hh.le)
    rw [div_self hh.ne']
    simpa only [add_sub_cancel] using h₁

theorem short (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : 5*(a+b) ≤ 2*H) : 0 ≤ raw i j k true t H a b d e := by
  have hc : 0 < a/2 := by positivity
  apply liftTest i j k t hc
  have h : 5*(1+b/a) ≤ H/(a/2) := by field_simp; linarith only [hs]
  have h₁ := narrow i j k t (sub_nonneg.mpr h) (div_pos hb ha).le
    (div_nonneg hd hc.le) (div_nonneg he hc.le)
  rw [show a/(a/2) = 2 by field_simp, show b/(a/2) = 2*(b/a) by ring]
  simpa only [add_sub_cancel] using h₁

end
end SPR.N9.Hermite66
