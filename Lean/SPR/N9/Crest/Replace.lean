import SPR.N9.Crest.Tilt

/-!
# A square controls the full secant up to the upper endpoint
-/
namespace SPR.N9.Crest
noncomputable section

variable {a k b h s m : ℝ}

theorem peak_pos (hm : m ^ 2 ≤ 1) (hb : 0 < b) (hb' : b < 1) (he : m * s * b < 1) :
    0 < peak s m b :=
  div_pos (unit_mul hb hb' hm) (pow_pos (sub_pos.mpr he) 2)

/-- No assumption s ≤ 1. The transformed pole need only lie outside [b,h]. -/
theorem swap (ha : 0 < a) (hab : a < b) (hbh : b < h) (hh : h < 1)
    (hk : 0 < k) (hk' : k < 1) (hm : m ^ 2 ≤ 1)
    (he : m * s * b < 1) (hf : m * s * h < 1) (hs : b * h * s ^ 2 = k * a) :
    peak s m h * fee a k (m ^ 2) b ≤ peak s m b * fee a k (m ^ 2) h := by
  have hb := ha.trans hab
  have ht := hb.trans hbh
  have hs' := hbh.trans hh
  have hv := (mul_le_of_le_one_right hk.le hm).trans hk'.le
  have h₁ := unit_mul hb hs' hv
  have h₂ := unit_mul ht hh hv
  have h₃ := sub_pos.mpr he
  have h₄ := sub_pos.mpr hf
  have hw := sub_pos.mpr ((mul_le_of_le_one_right (mul_pos hk ha).le hm).trans_lt
    ((mul_lt_of_lt_one_left ha hk').trans (hab.trans hs')))
  have ha' : a = b * h * s ^ 2 / k := by rw [hs,mul_div_cancel_left₀ _ hk.ne']
  have hi : h * (1 - k * m ^ 2 * h) * ((b - a) * (1 - m * s * b) ^ 2) -
      b * (1 - k * m ^ 2 * b) * ((h - a) * (1 - m * s * h) ^ 2) =
      -(h - b) * (b * h) * (k * m - s) ^ 2 * (1 - k * a * m ^ 2) / k := by
    rw [ha']
    field_simp
    ring
  have hx : h * (1 - k * m ^ 2 * h) * ((b - a) * (1 - m * s * b) ^ 2) ≤
      b * (1 - k * m ^ 2 * b) * ((h - a) * (1 - m * s * h) ^ 2) := by
    rw [← sub_nonpos,hi]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_pos.mpr hbh).le) (mul_pos hb ht).le) (sq_nonneg _)) hw.le) hk.le
  rw [peak,peak,fee,fee,show 1 - a / b = (b - a) / b by field_simp,
    show 1 - a / h = (h - a) / h by field_simp]
  have hp := unit_mul hb hs' hm
  have hq := unit_mul ht hh hm
  field_simp
  rw [div_le_div_iff₀
    (mul_pos (pow_pos (by linarith only [h₄]) 2) (by linarith only [h₁]))
    (by linarith only [h₂])]
  linarith only [hx]

end
end SPR.N9.Crest
