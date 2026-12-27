import Mathlib.Tactic

/-!
# Endpoint tests for both inverse gain functions
-/

namespace SPR.N8.Projection566

noncomputable section


namespace Gain

def ratio (r g c y t : ℝ) := (1 - r * t) * (1 - g * t) / ((1 - c * t) * (1 - y * t))

private def score (r g c y k u : ℝ) :=
  1 - (g - r) * u - k * ((1 - (c - r) * u) * (1 - (y - r) * u))

private theorem switch {r g c y k t : ℝ}
    (hr : 0 < 1 - r * t) (hc : 0 < 1 - c * t) (hy : 0 < 1 - y * t) :
    k ≤ ratio r g c y t ↔ 0 ≤ score r g c y k (t / (1 - r * t)) := by
  rw [ratio, le_div_iff₀ (mul_pos hc hy), score]
  have he (b : ℝ) : 1 - (b - r) * (t / (1 - r * t)) = (1 - b * t) / (1 - r * t) := by
    rw [← mul_div_assoc, eq_div_iff hr.ne', sub_mul, div_mul_cancel₀ _ hr.ne']
    ring
  rw [he, he, he, sub_nonneg]
  rw [div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hr hr) hr]
  rw [← mul_assoc _ (1 - r * t), mul_le_mul_iff_left₀ hr, mul_comm (1 - g * t)]

private theorem chord {r g c y k a b t : ℝ} (hc : r ≤ c) (hy : r ≤ y)
    (hk : 0 ≤ k) (ha : a ≤ t) (hb : t ≤ b)
    (h₁ : 0 ≤ score r g c y k a) (h₂ : 0 ≤ score r g c y k b) :
    0 ≤ score r g c y k t := by
  rcases ha.eq_or_lt with h | h
  · rwa [← h]
  have hp := sub_pos.mpr (h.trans_le hb)
  apply nonneg_of_mul_nonneg_right _ hp
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    hp.le (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)) hk)
    (sub_nonneg.mpr hc)) (sub_nonneg.mpr hy)
  have h₄ := mul_nonneg (sub_nonneg.mpr hb) h₁
  have h₅ := mul_nonneg (sub_nonneg.mpr ha) h₂
  unfold score at *
  linarith only [h₃, h₄, h₅]

/-- After the increasing change of coordinate u=t/(1-rt), the
numerator of the desired comparison becomes a concave quadratic. -/
theorem endpoints {r g c y k a b t : ℝ} (hc : r ≤ c) (hy : r ≤ y)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (ha : a ≤ t) (hb : t ≤ b)
    (h₀ : r * b < 1) (h₁ : c * b < 1) (h₂ : y * b < 1)
    (hu : k ≤ ratio r g c y a) (hv : k ≤ ratio r g c y b) :
    k ≤ ratio r g c y t := by
  have h {x : ℝ} (hx : x ≤ b) := sub_pos.mpr ((mul_le_mul_of_nonneg_left hx hr).trans_lt h₀)
  have f {x : ℝ} (hx : x ≤ b) := switch (g := g) (k := k) (h hx)
    (sub_pos.mpr ((mul_le_mul_of_nonneg_left hx (hr.trans hc)).trans_lt h₁))
    (sub_pos.mpr ((mul_le_mul_of_nonneg_left hx (hr.trans hy)).trans_lt h₂))
  rw [f hb]
  apply chord hc hy hk _ _ ((f (ha.trans hb)).mp hu) ((f le_rfl).mp hv)
  · rw [div_le_div_iff₀ (h (ha.trans hb)) (h hb)]
    linarith only [ha]
  · rw [div_le_div_iff₀ (h hb) (h le_rfl)]
    linarith only [hb]

end Gain

end
end SPR.N8.Projection566
