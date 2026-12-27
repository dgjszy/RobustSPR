import Mathlib.Tactic

/-!
# A single decreasing square for all three projected angular tests
-/
namespace SPR.N9.Projection
noncomputable section

/-- i is the fixed value of m² b. The distance variable x can decrease to s. -/
def curve (h s i x : ℝ) :=
  (s ^ 2 * (1 - h * x ^ 2) - (x - s) ^ 2 / (1 - i)) / (1 - h * s * x) ^ 2

def quotient (h s x : ℝ) := (x - s) / (1 - h * s * x)

theorem curve_eq {h s i x : ℝ} (hi : i < 1) (hs : h * s ^ 2 < 1) (hx : h * s * x < 1) :
    curve h s i x = s ^ 2 / (1 - h * s ^ 2) -
      (1 / (1 - i) + h * s ^ 2 / (1 - h * s ^ 2)) * quotient h s x ^ 2 := by
  have ha := sub_pos.mpr hi
  have hb := sub_pos.mpr hs
  have hc := sub_pos.mpr hx
  have he : s ^ 2 * (1 - h * x ^ 2) =
      s ^ 2 / (1 - h * s ^ 2) * (1 - h * s * x) ^ 2 -
      h * s ^ 2 / (1 - h * s ^ 2) * (x - s) ^ 2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,eq_div_iff hb.ne']
    ring
  rw [curve,quotient,div_pow,div_eq_iff (pow_pos hc 2).ne',sub_mul,
    mul_assoc _ (_ / _),div_mul_cancel₀ _ (pow_pos hc 2).ne',he]
  ring

theorem peak {h s i : ℝ} (hi : i < 1) (hs : h * s ^ 2 < 1) :
    curve h s i s = s ^ 2 / (1 - h * s ^ 2) := by
  rw [curve_eq hi hs (by rwa [mul_assoc,← sq]),quotient,sub_self,zero_div]
  ring

theorem curve_order {h s i x y : ℝ} (hh : 0 < h) (hi : i < 1) (hs : h * s ^ 2 < 1)
    (hx : h * s * x < 1) (hy : h * s * y < 1) (hl : s ≤ x) (hu : x ≤ y) :
    curve h s i y ≤ curve h s i x := by
  have he : quotient h s x ≤ quotient h s y := by
    rw [quotient,quotient,div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr hs).le]
  rw [curve_eq hi hs hy,curve_eq hi hs hx]
  have hn : 0 ≤ quotient h s x := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hx).le
  have ha := sub_pos.mpr hi
  have hb := sub_pos.mpr hs
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2)
    (by positivity)) _
end
end SPR.N9.Projection
