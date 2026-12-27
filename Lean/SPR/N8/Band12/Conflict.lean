import SPR.N8.Band12.Caps

/-!
# Strict conflicts for each alternative in the band calculation
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem low_left {G : ℝ} (h : R.g < G) (hp : R.p ≤ 3 / 2) :
    R.R₀' G < R.slope R.p * R.scale G := by
  refine (H.r₀_le h).trans_lt ?_
  exact mul_lt_mul_of_pos (H.ell_small hp) (H.scale_lt h) H.ell_pos (H.scale_pos h)

theorem low_right {G : ℝ} (h : R.g < G) (hp : R.p ≤ 3 / 2) :
    R.R₁ R.p G < R.slope R.p * R.scale G :=
  (H.r₁_le h H.pp le_rfl).trans_lt
    (mul_lt_mul_of_pos (H.ell_small hp) (H.scale_lt h) H.ell_pos (H.scale_pos h))

theorem high_left {G : ℝ} (h : R.g < G) :
    R.R₀' G < R.ω * (1 + R.t) * R.scale G :=
  (H.r₀_le h).trans_lt
    (mul_lt_mul_of_pos H.ell_large (H.scale_lt h) H.ell_pos (H.scale_pos h))

theorem Φ_lt {G : ℝ} (h : R.g < G) : R.Φ R.g < R.Φ G := by
  have hs := H.capS_lt h
  have ha := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs H.ip) H.Vp
  have hb := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (sub_lt_sub_right hs R.q) H.q1') H.fp
  have hc := div_pos (mul_pos (mul_pos H.ωp H.Mp) H.Bp) H.Xp
  have hd := add_pos (div_pos (mul_pos H.ip H.Sp) H.Vp)
    (div_pos (mul_pos H.q1' (sub_pos.mpr H.qS)) H.fp)
  have he := sub_lt_sub_left (div_lt_div_of_pos_left H.rp H.Sp hs) 1
  exact mul_lt_mul_of_pos (mul_lt_mul_of_pos_left (add_lt_add ha hb) hc) he (mul_pos hc hd)
    ((sub_pos.mpr ((div_lt_one H.Sp).mpr H.rS)).trans he)

theorem far_conflict {G v : ℝ} (h : R.g < G) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v * R.R₀' G + (1 - v) * R.R₁ 1 G < R.Φ G := by
  have h₁ := mul_le_mul_of_nonneg_left (H.r₀_le h) hv
  have h₂ := mul_le_mul_of_nonneg_left (H.r₁_le h one_pos H.p1.le) (sub_nonneg.mpr hv')
  exact lt_of_le_of_lt (by linarith only [h₁, h₂]) (H.scale_far.trans (H.Φ_lt h))

end Valid

end
end SPR.N8.Head12
