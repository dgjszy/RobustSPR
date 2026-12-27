import SPR.N9.Cross.Ratio

/-!
# Elementary two-point slopes of the rational tangent bound
-/

namespace SPR.N9.Cross

noncomputable section

namespace Tangent

variable {k T : ℝ}

def R (T k : ℝ) := (1 - T * k) ^ 2

def L (T k x : ℝ) := x - R T k * (x / (1 - T * x))
def U (T k x : ℝ) := x - R T k * (x / (1 + T * x))

theorem small (ht : 0 < T) (hk : 0 < k) (hh : T * k < 1) :
    0 < 1 - R T k := by
  unfold R
  nlinarith only [mul_pos ht hk,hh,mul_pos (mul_pos ht hk) (sub_pos.mpr hh)]

theorem diagonal {x : ℝ} (ht : 0 < T) (hx : 0 ≤ x) (hk : x ≤ k) (hh : T * k < 1) :
    (1 - R T k) * (k - x) ≤ k * (1 - R T k / (1 - T * x) ^ 2) := by
  have hp := (mul_le_mul_of_nonneg_left hk ht.le).trans_lt hh
  have h₁ : 0 ≤ 3 - 2 * T * k - 2 * T * x + (T * k) * (T * x) := by
    linarith only [hh,hp,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hp)]
  have he := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx.trans hk) hx)
    (sq_nonneg T)) (sub_nonneg.mpr hk)) h₁
  have h₂ := sub_pos.mpr hp
  unfold R
  field_simp
  linarith only [he]

theorem avg {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    2 * (r / (a * b)) ≤ r / a ^ 2 + r / b ^ 2 := by
  field_simp
  nlinarith only [mul_nonneg hr (sq_nonneg (a - b))]

theorem diff {x z : ℝ} (ht : 0 < T) (hk : 0 < k) (hh : T * k < 1)
    (hx : 0 ≤ x) (hz : x ≤ z) (hl : z ≤ k) :
    (1 - R T k) * (2 * k * (z - x) - (z ^ 2 - x ^ 2)) ≤ 2 * k * (L T k z - L T k x) := by
  have hx₁ := sub_pos.mpr ((mul_le_mul_of_nonneg_left (hz.trans hl) ht.le).trans_lt hh)
  have hz₁ := sub_pos.mpr ((mul_le_mul_of_nonneg_left hl ht.le).trans_lt hh)
  have h₁ := diagonal ht hx (hz.trans hl) hh
  have h₂ := diagonal ht (hx.trans hz) hl hh
  have hm := avg hz₁ hx₁ (show 0 ≤ R T k by unfold R; positivity)
  have hc : (1 - R T k) * (2 * k - z - x) ≤
      2 * k * (1 - R T k / ((1 - T * z) * (1 - T * x))) := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hm hk.le]
  have e : L T k z - L T k x =
      (z - x) * (1 - R T k / ((1 - T * z) * (1 - T * x))) := by
    unfold L
    have h₃ := div_sub_div z x hz₁.ne' hx₁.ne'
    rw [show z - R T k * (z / (1 - T * z)) - (x - R T k * (x / (1 - T * x))) =
      (z - x) - R T k * (z / (1 - T * z) - x / (1 - T * x)) by ring, h₃]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz)]

end Tangent
end
end SPR.N9.Cross

