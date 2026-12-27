import SPR.N9.Opposed.Window

/-!
# Two endpoint principles for the cubic upper comparison
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Scalar

def rate (n b d : ℝ) := 6*n+22*b/5-3/2+3*d

def level (n b x : ℝ) := (2*n+x)^2-2*n^2-2*b^2-13/4

def raw (n b d x : ℝ) :=
  rate n b d * level n b x - 2*((2*n+x)^3-2*n^3-2*b^3+31/2)

def bonus (n b d : ℝ) := (b-1)^2*(rate n b d-2*b)/2

/-- The derivative changes sign at most once, from positive to negative.
This finite-difference identity also works when the two endpoints coincide. -/
theorem peak {n b d l u x c : ℝ} (hl : l ≤ x) (hu : x ≤ u) (hp : 0 < 2 * n + l)
    (ha : 0 < raw n b d l + c) (hb : 0 < raw n b d u + c) :
    0 < raw n b d x + c := by
  have hx : 0 < 2*n+x := by linarith only [hp,hl]
  have ht : 0 < 2*n+u := by linarith only [hx,hu]
  have diff (y : ℝ) : raw n b d x - raw n b d y =
      (x-y)*((2*n+x)+(2*n+y))*(rate n b d-3*(2*n+x))+
        (x-y)^2*((2*n+x)+2*(2*n+y)) := by
    unfold raw level
    ring
  rcases le_total (3*(2*n+x)) (rate n b d) with h|h
  · linarith only [ha,diff l,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (add_pos hx hp).le) (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg (x-l)) (add_pos hx (mul_pos (by norm_num : (0:ℝ)<2) hp)).le]
  linarith only [hb,diff u,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (add_pos hx ht).le) (sub_nonneg.mpr h),
    mul_nonneg (sq_nonneg (x-u)) (add_pos hx (mul_pos (by norm_num : (0:ℝ)<2) ht)).le]

/-- Apply the chord bound to a cubic with nonpositive high coefficients. -/
theorem chord (f : ℝ → ℝ) {l b h : ℝ} (hl : l < b) (hu : b < h)
    (ha : 0 < f l) (he : 0 < f h) {k : ℝ} (hk : 0 ≤ k)
    (hid : f b * (h - l) - f l * (h - b) - f h * (b - l) =
      (b - l) * (h - b) * (h - l) * k) : 0 < f b := by
  have hp := sub_pos.mpr hl
  have hq := sub_pos.mpr hu
  have hr := sub_pos.mpr (hl.trans hu)
  have hm := mul_nonneg (mul_pos (mul_pos hp hq) hr).le hk
  exact pos_of_mul_pos_left (by linarith only [hid,mul_pos ha hq,mul_pos he hp,hm]) hr.le

end Scalar

end
end SPR.N9.Opposed

