import SPR.N9.SplitGain.Move

/-!
# A rising quadratic ratio forced by the transported tilt
-/

namespace SPR.N9.SplitGain

noncomputable section


variable {r c s u v d k h : ℝ}

theorem cross_rise (hr : r < c) (hc : c < s) (hs : s < v) (hv : v < d)
    (hk : d < k) (hh : k < h) (hp : 0 < s)
    (ht : tilt c r s v d h < tilt c r s v d k) :
    (d - s) * (d - v) < (k - d) * (h - d) := by
  have hsk := hs.trans (hv.trans hk)
  have hck := hc.trans hsk
  have hrk := hr.trans hck
  have h₁ := sub_pos.mpr hk
  have h₂ := sub_pos.mpr (hk.trans hh)
  have h₃ := sub_pos.mpr hsk
  have h₄ := sub_pos.mpr (hsk.trans hh)
  have h₅ := sub_pos.mpr (hv.trans hk)
  have h₆ := sub_pos.mpr ((hv.trans hk).trans hh)
  have h₇ := sub_pos.mpr hrk
  have h₈ := sub_pos.mpr (hrk.trans hh)
  have h₉ := sub_pos.mpr hck
  have hd := (hp.trans hs).trans hv
  have kp := hd.trans hk
  have hpa := kp.trans hh
  have hm : (k - c) / (k - r) < (h - c) / (h - r) := by
    rw [div_lt_div_iff₀ h₇ h₈]
    linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hh)]
  have he : h * (h - d) / ((h - s) * (h - v)) < k * (k - d) / ((k - s) * (k - v)) := by
    apply lt_of_mul_lt_mul_right _ (div_pos h₉ h₇).le
    refine lt_trans (mul_lt_mul_of_pos_left hm
      (div_pos (mul_pos hpa h₂) (mul_pos h₄ h₆))) ?_
    rw [tilt,tilt,fraction,fraction] at ht
    convert ht using 1 <;> field_simp
  rw [div_lt_div_iff₀ (mul_pos h₄ h₆) (mul_pos h₃ h₅)] at he
  have hm' : k * h * ((d - s) * (d - v)) < s * v * ((k - d) * (h - d)) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hh).le
    linarith only [mul_lt_mul_of_pos_right he hd]
  apply lt_of_mul_lt_mul_left _ (mul_pos kp hpa).le
  exact hm'.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul hsk ((hv.trans hk).trans hh).le (hp.trans hs) kp.le) (mul_pos h₁ h₂))

theorem ratio_rise (hu : s < u) (hv : u < v) (hd : v < d)
    (he : (d - s) * (d - v) < (k - d) * (h - d)) :
    (k - u) * (h - u) / (d - u) < (k - v) * (h - v) / (d - v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hv.trans hd)) (sub_pos.mpr hd)]
  have hm := lt_trans (mul_lt_mul_of_pos_right (sub_lt_sub_left hu d) (sub_pos.mpr hd)) he
  linarith only [mul_lt_mul_of_pos_left hm (sub_pos.mpr hv)]

end
end SPR.N9.SplitGain

