import SPR.N8.Infinity.SmallCost
import SPR.N8.Infinity.FixedTest

/-!
# Lower bound on u and upper bound on k from the right window

Only the band k ≥ 1/4 is involved here. Transfer the origin inequality
to the scale J before estimating the probe at one eighth.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

variable (M : Model) (hw : M.chart.w ≤ 1 / 10) (hk : 1 / 4 ≤ M.chart.k)
include hw hk

theorem r_small : M.chart.r < 3.3 * M.chart.J := by
  let c := M.chart
  have hj : c.J ≤ 0.04*c.k := by
    dsimp only [c]
    linarith only [M.j_bound hw,hk]
  have h₁ := mul_le_mul_of_nonneg_left hj (mul_pos c.k_pos c.J_pos).le
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.J_pos.le hj 2) c.J_pos.le
  have h₃ := mul_le_mul_of_nonneg_right (M.small_product hw hk).le (sq_nonneg c.k)
  have h₄ := mul_lt_mul_of_pos_right (M.smaller_alpha hw hk)
    (mul_pos c.r_pos (sq_pos_of_pos c.k_pos))
  have h₅ := mul_pos c.J_pos (sq_pos_of_pos c.k_pos)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg c.k)
  dsimp only [c] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,M.origin]

theorem u_lower : 0.30 < M.chart.u := by
  have h := M.chart.w_r.trans (M.r_small hw hk)
  rw [← M.chart.uw,← mul_assoc] at h
  have h' := lt_of_mul_lt_mul_right ((one_mul _).trans_lt h) (sq_nonneg _)
  linarith only [h']

omit hw hk in
private theorem fourth {w : ℝ} (hp : 0 < w) (hw : w ≤ 1 / 10) :
    (1 - w * (1 / 8)) ^ 4 ≤ 1 - 4.425 * w ^ 2 := by
  have h₁ := mul_nonneg hp.le (sub_nonneg.mpr hw)
  have h₂ := mul_nonneg (pow_nonneg hp.le 3) (sub_nonneg.mpr hw)
  linarith only [h₁,h₂,pow_pos hp 3,hp]

omit hw hk in
private theorem triple {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    1 - a - b - c ≤ (1 - a) * (1 - b) * (1 - c) := by
  linarith only [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc'),
    mul_nonneg (add_nonneg ha hb) hc]

theorem k_small : M.chart.k < 8 / 7 := by
  let c := M.chart
  let D := (1-c.J)*(1-c.J*(1/8))*(1-c.r)
  have hj := c.J_pos
  have hr := c.r_pos
  have hj₁ := sub_pos.mpr M.J_one
  have hj₂ := sub_pos.mpr ((mul_lt_of_lt_one_right hj (by norm_num : (1:ℝ)/8 < 1)).trans M.J_one)
  have hr₁ := sub_pos.mpr c.r_one
  have hp : 0 < D := by unfold D; positivity
  have h₁ : (1-c.w*(1/8))^4 ≤ D := by
    apply (fourth c.w_pos hw).trans
    apply le_trans _ (triple hj.le (by positivity) hr.le c.r_one.le)
    dsimp only [c]
    linarith only [M.J_w,M.r_small hw hk]
  have h₂ := (M.right_fixed (t := 1/8) (by constructor <;> norm_num)).trans_le h₁
  have h₃ : (1-1/8)*(1+c.k*(1/8))*D < D := by
    have ha := c.α_pos
    have hkp := c.k_pos
    apply lt_of_le_of_lt (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ 1+c.α*c.k by linarith only [mul_pos ha hkp]))
    convert h₂ using 1
    dsimp only [D,c]
    ring
  have hh := lt_of_mul_lt_mul_right (h₃.trans_eq (one_mul D).symm) hp.le
  dsimp only [c] at *
  linarith only [hh]

end
end SPR.N8.Infinity.Model
