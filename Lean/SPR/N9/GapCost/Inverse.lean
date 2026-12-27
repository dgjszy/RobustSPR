import SPR.N9.GapCost.Fall

/-!
# A linear fractional expression for the loss on the early pair

The reciprocal gain, after subtracting one and multiplying by t-s,
has just the pole r. Its residue is strictly positive.
-/
namespace SPR.N9.GapCost
noncomputable section
open GapRatio

variable {r s c e u v d h k : ℝ}

def discount (r c e t : ℝ) := 1 - (c - r) * (e - r) / (t - r) ^ 2

theorem reciprocal (hr : r < c) (hc : c < s) (he : e < s) (hu : s < u) :
    (u - s) * (1 / gain r s c e u - 1) =
      r + s - c - e + (c - r) * (e - r) / (u - r) := by
  have ha := sub_pos.mpr (hr.trans (hc.trans hu))
  have hb := sub_pos.mpr (hc.trans hu)
  have hx := sub_pos.mpr (he.trans hu)
  have ht := sub_pos.mpr hu
  unfold gain
  field_simp
  ring

theorem inverse (hr : r < c) (hc : c < s) (ha : r < e) (he : e < s)
    (hu : s < u) (hv : u < v) :
    (v - u) * (1 - gain r s c e v * discount r c e v) <
      (u - s) * (gain r s c e v / gain r s c e u - 1) := by
  have hp := sub_pos.mpr (hr.trans (hc.trans hu))
  have ht := sub_pos.mpr (hr.trans (hc.trans (hu.trans hv)))
  have hl := mul_pos (sub_pos.mpr hr) (sub_pos.mpr ha)
  have h₁ : (v - u) * ((c - r) * (e - r) / (v - r) ^ 2) <
      (u - s) * (1 / gain r s c e u - 1) - (v - s) * (1 / gain r s c e v - 1) := by
    rw [reciprocal hr hc he hu,reciprocal hr hc he (hu.trans hv)]
    field_simp
    linarith only [mul_pos hl (sq_pos_of_pos (sub_pos.mpr hv))]
  have hq := gain_pos (hr.trans hc) hc he (hu.trans hv)
  have hw := mul_lt_mul_of_pos_left h₁ hq
  have hq' : gain r s c e v * (1 / gain r s c e v) = 1 := by
    rw [mul_one_div,div_self hq.ne']
  rw [← mul_one_div (gain r s c e v)]
  unfold discount
  linarith only [hw,congrArg (fun t : ℝ => (v - s) * t) hq']

theorem tail_difference (hu : u < v) (hd : v < d) :
    tail h k d u - tail h k d v =
      (v - u) * (1 - ((h - d) * (k - d) / (d - v)) / (d - u)) := by
  have hx := sub_pos.mpr (hu.trans hd)
  have hy := sub_pos.mpr hd
  unfold tail
  field_simp
  ring

end
end SPR.N9.GapCost
