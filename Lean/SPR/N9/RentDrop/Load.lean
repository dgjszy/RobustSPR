import SPR.N9.RentDrop.Bound

/-!
# Monotonicity after division by the length to the fifth observation

Regrouping at the second price instead of the first leaves one term
which is decreasing from twice the first distance onwards.
-/
namespace SPR.N9.RentDrop
noncomputable section

variable {z a b t u A B : ℝ}

def load (z a b A B t : ℝ) :=
  B / (t - z) + (b - z) / (b - a) * (A - B) * ((t - a) / (t - z) ^ 2)

theorem rewrite_load (ha : a < b) (ht : z < t) (A B : ℝ) :
    (A + scale z a b t * (A - B)) / (t - z) = load z a b A B t := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr ht
  unfold load scale
  field_simp
  ring

private theorem distance (hz : z < a) (ha : 2 * a < t + z) (ht : t < u) :
    (u - a) / (u - z) ^ 2 < (t - a) / (t - z) ^ 2 := by
  have he : a - z < t - a := by linarith only [ha]
  have hp := sub_pos.mpr hz
  have hj := (hp.trans he)
  have h₁ := sub_pos.mpr (hz.trans (sub_pos.mp hj))
  have h₂ := sub_pos.mpr ((hz.trans (sub_pos.mp hj)).trans ht)
  have hm := mul_lt_mul he (he.trans (sub_lt_sub_right ht a)).le hp hj.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hm)]

theorem reduced (hz : z < a) (hb : a < b) (ha : 2 * a < t + z)
    (ht : t < u) (hp : 0 < B) (hw : B < A) :
    load z a b A B u < load z a b A B t := by
  have hv : z < t := by linarith only [hz,ha]
  exact add_lt_add (div_lt_div_of_pos_left hp (sub_pos.mpr hv) (sub_lt_sub_right ht z))
    (mul_lt_mul_of_pos_left (distance hz ha ht)
      (mul_pos (div_pos (sub_pos.mpr (hz.trans hb)) (sub_pos.mpr hb)) (sub_pos.mpr hw)))

def cut (a b r : ℝ) := b + (b - a) / (r - 1)

theorem under {r : ℝ} (ha : b < t) (hr : 1 < r) (he : r < ratio a b t) :
    t < cut a b r := by
  rw [ratio,lt_div_iff₀ (sub_pos.mpr ha)] at he
  rw [cut,← sub_lt_iff_lt_add',lt_div_iff₀ (sub_pos.mpr hr)]
  linarith only [he]

end
end SPR.N9.RentDrop
