import SPR.N9.GapRatio.Quadratic

/-!
# Sending the two bounding points to zero and infinity
-/
namespace SPR.N9.GapRatio
noncomputable section

variable {s u v c ξ d h Y : ℝ}

private theorem pull (hc : c < s) (he : ξ < s) (hu : s < u) (huv : u < v)
    (hd : v < d) (hh : d < h) (hy : d < Y)
    (drop : core s c ξ h Y d v < core s c ξ h Y d u) :
    (u - c) / (v - c) * ((u - ξ) / (v - ξ)) * ((d - u) / (d - v)) <
    (u - s) / (v - s) * ((h - u) / (h - v)) * ((Y - u) / (Y - v)) := by
  have hc₁ := sub_pos.mpr (hc.trans hu)
  have hc₂ := sub_pos.mpr (hc.trans (hu.trans huv))
  have he₁ := sub_pos.mpr (he.trans hu)
  have he₂ := sub_pos.mpr (he.trans (hu.trans huv))
  have hv := sub_pos.mpr (hu.trans huv)
  have hd₁ := sub_pos.mpr (huv.trans hd)
  have hd₂ := sub_pos.mpr hd
  have hh' := sub_pos.mpr (hd.trans hh)
  have hy' := sub_pos.mpr (hd.trans hy)
  unfold core head tail at drop
  field_simp at drop ⊢
  exact drop

theorem necessary (hc : c < s) (he : ξ < s) (hu : s < u) (huv : u < v)
    (hd : v < d) (hh : d < h) (hy : d < Y)
    (drop : core s c ξ h Y d v < core s c ξ h Y d u) :
    escape (rel s v c) (rel s v ξ) (rel s v d) (rel s v h) (rel s v Y) := by
  have hs := hu.trans huv
  have hz := div_pos (sub_pos.mpr hu) (sub_pos.mpr huv)
  apply negative (rel_left hc hs) (rel_left he hs) (rel_right hs hd) hz
  have hx := div_pos (sub_pos.mpr hs) (sub_pos.mpr huv)
  have hlt := mul_lt_mul_of_pos_right (pull hc he hu huv hd hh hy drop) (pow_pos hx 3)
  have h₀ : (u - s) / (v - u) = (u - s) / (v - s) * ((v - s) / (v - u)) :=
    (div_mul_div_cancel₀ (sub_pos.mpr hs).ne').symm
  rw [identity huv (hc.trans hs).ne, identity huv (he.trans hs).ne,
    identity huv hd.ne', identity huv (hd.trans hh).ne', identity huv (hd.trans hy).ne',
    ← neg_sub u c, ← neg_sub v c, ← neg_sub u ξ, ← neg_sub v ξ,
    neg_div_neg_eq, neg_div_neg_eq, h₀]
  simp only [pow_succ, pow_zero, one_mul] at hlt
  convert hlt using 1 <;> ring

end
end SPR.N9.GapRatio
