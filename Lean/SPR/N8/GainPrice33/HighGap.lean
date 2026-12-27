import SPR.N8.GainPrice33.ReadPrice
import SPR.N8.GainPrice33.Variation

/-!
# The exact square at the endpoint of the odd displacement
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem large_transfer (b : Bool) (h : R.early) (hz : 1 / 3 ≤ R.z)
    (he : R.z ≤ R.pay b R.M₀ * (R.C ^ 2 + squareCost R.M₀)) :
    R.Large R.H R.m b := by
  have hu := H.M₀_lt h
  have hp := H.mp.trans (H.m_lt h)
  rcases le_total R.M₀ R.H with h₁|h₁
  · apply le_trans _ (H.increasing b hz hp h₁ H.H_lt)
    linarith only [mul_le_mul_of_nonneg_left he hp.le,
      mul_lt_mul_of_pos_left (H.m_lt h) H.zp]
  have h₂ := mul_le_mul (H.pay_le b H.Hp h₁) (add_le_add le_rfl (sq_le h₁ hu))
    (add_nonneg (sq_nonneg R.C) (by unfold squareCost;positivity)) (H.pay_pos b H.Hp).le
  unfold Large
  linarith only [mul_le_mul_of_nonneg_left (he.trans h₂) H.Hp.le,
    mul_lt_mul_of_pos_left H.mH H.zp]

theorem endpoint_price (h : R.early) :
    R.z ≤ R.pay false R.M₀ * (R.C ^ 2 + squareCost R.M₀) := by
  have hm := H.mp.trans (H.m_lt h)
  have hn := H.np
  have hd := H.Dp
  have hz := H.zp
  have he : R.D = R.M₀ / (R.n + R.M₀) := by
    rw [eq_div_iff (add_pos hn hm).ne']
    have h₁ : R.M₀ * (1 - R.D) = R.n * R.D := div_mul_cancel₀ _ (sub_pos.mpr (H.D_lt h)).ne'
    linarith only [h₁]
  simp only [pay, Bool.false_eq_true, if_false, one_div, inv_mul_eq_div]
  rw [le_div_iff₀ (by positivity), ← sub_nonneg]
  have h₀ : R.C = R.z + R.D := R.gain_C.symm
  rw [h₀, he]
  convert sq_nonneg ((R.z * (R.z + R.M₀) - 1) / (R.n + R.M₀) + (1 - R.M₀) / 2) using 1
  unfold squareCost
  field_simp
  rw [← R.n_eq]
  ring

theorem triangle_or_pay (h : R.early) (hz : 1 / 3 ≤ R.z)
    (hu : 8 / 9 ≤ R.z + 2 * R.D) : R.pay false R.M₀ ≤ R.pay true R.M₀ := by
  have hm := H.mp.trans (H.m_lt h)
  have hn := H.np
  have hz' := H.zp
  have hd := H.Dp
  have he : 1 ≤ R.n * (R.z + R.M₀) := by
    have ht := sub_pos.mpr (H.D_lt h)
    have hw : R.z + R.M₀ = (R.z + R.D) / (1 - R.D) := by
      rw [M₀, ← R.n_eq]
      field_simp
      ring
    rw [hw, ← mul_div_assoc, le_div_iff₀ ht, ← R.n_eq]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ R.z + 2),
      hz, sq_nonneg R.z]
  simp only [pay, Bool.false_eq_true, if_false, if_true]
  rw [div_le_div_iff₀ (by positivity) H.δp]
  have hs : R.δ=R.n + R.D := by unfold D;ring
  linarith only [hs, mul_le_mul_of_nonneg_right he hd.le]

end Valid

end
end SPR.N8.Tail33
