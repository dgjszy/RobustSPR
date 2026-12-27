import SPR.N8.Scale44.Transport
import SPR.N8.Shared44.Shape

/-!
# Transport of the sharp harmonic inequality to the chart used for the slope
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

theorem cap_mono {j h y : ℝ} (hj : 0 < j) (hh : 0 < h) (hy : h < y) :
    cap h j < cap y j := by
  have hp := hh.trans hy
  unfold cap
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hy) (sq_pos_of_pos (add_pos zero_lt_one hj))]

theorem cap_distance (G : Geometry) :
    (G.h + G.j + 2 * G.s * G.h * G.j) < (2 + G.s * (G.h + G.j)) * cap G.y G.j := by
  have hp := G.hp
  have hj := G.jp
  have hs := G.sp
  rw [← div_lt_iff₀' (by positivity)]
  apply lt_trans _ (cap_mono hj hp G.hy)
  rw [cap,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr G.s1) (sq_pos_of_pos (sub_pos.mpr G.jh))]

/-- Product identities avoid unfolding the actual placements. -/
theorem distances {R S H J : ℝ} (G : Geometry) (hs : R * G.s = S)
    (hh : G.h * (H - S) = R) (hj : G.j * (J - S) = R) :
    G.h * G.j * (H + J) = R * (G.h + G.j + 2 * G.s * G.h * G.j) ∧
    G.h * G.j * (H * (J - S) + J * (H - S)) = R ^ 2 * (2 + G.s * (G.h + G.j)) := by
  have he : G.h*H = R+R*G.s*G.h := by rw [hs]; linarith only [hh]
  have hf : G.j*J = R+R*G.s*G.j := by rw [hs]; linarith only [hj]
  constructor
  · linear_combination G.j*he + G.h*hf
  · linear_combination G.h*H*hj + G.j*J*hh + R*he + R*hf

variable (U : Units)

theorem target :
    (U.P.s + U.R / cap U.G.y U.G.j) * (U.P.h + U.P.j) < 2 * U.P.h * U.P.j := by
  let G := U.G
  have hp := cap_pos G.jp G.yp
  have ⟨he,hf⟩ := distances G U.s U.h U.j
  change (U.P.s+U.R/cap G.y G.j)*_ < _
  rw [add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ (mul_pos G.hp G.jp).le
  linear_combination (mul_lt_mul_of_pos_left (cap_distance G) (sq_pos_of_pos U.rp)) +
    U.R*he - (cap G.y G.j)*hf

theorem sharper {m q : ℝ} (hq : 0 < q) (h : 2 * m * U.P.h * U.P.j < q * (U.P.h + U.P.j)) :
    m * (U.P.s + U.R / cap U.G.y U.G.j) < q := by
  have hs := U.P.wp.trans U.P.ws
  have hh := U.P.wp.trans U.P.wh
  have hj := U.P.wp.trans U.P.wj
  rcases le_or_gt m 0 with hm | hm
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hm
      (add_pos hs (div_pos U.rp (cap_pos U.G.jp U.G.yp))).le) hq
  apply lt_of_mul_lt_mul_right _ (add_pos hh hj).le
  linarith only [h,mul_lt_mul_of_pos_left (target U) hm]

end
end SPR.N8.Shared44
