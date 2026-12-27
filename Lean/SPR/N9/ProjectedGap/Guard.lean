import SPR.N9.ProjectedGap.Turn
import SPR.N9.ProjectedGap.Width
import SPR.N9.ProjectedGap.Physical

/-!
# A test independent of all four actual lower odd roots
-/
namespace SPR.N9.ProjectedGap
noncomputable section

theorem relax {s η ξ h e b : ℝ} (hs : η < s) (hx : η < ξ) (hh : s < h)
    (hc : (ξ - η) ^ 2 < (h - s) * (s - η + (ξ - η))) (hη : η ≤ b)
    (he : h - s ≤ e - b)
    (hb : (h - s) * (s - b + (e - b)) ≤ (e - b) ^ 2) : ξ < e := by
  have hp := sub_pos.mpr hh
  apply limit hs hx hh hc (by linarith only [hη, he, hp])
  linarith only [hb, sq_nonneg (b - η), mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hη)]

end
end SPR.N9.ProjectedGap

namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame GapCost GapRatio ProjectedGap
variable (C : Layout) {T b e : ℝ}

theorem projected_turn (ht : C.x - C.z < T) (hu : T ≤ C.lastReach) :
    angle C.r C.s C.c C.v C.ξ * (T * (C.h - C.v)) <
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) T := by
  have hsv := C.su.trans (C.ui.trans (C.iK.trans C.Kv))
  have hz := sub_pos.mpr (C.zr.trans
    (C.early_order.1.trans (C.strictCS.trans hsv)))
  have hw := (mul_le_mul_of_nonneg_right hu (sub_pos.mpr C.vd).le).trans_lt C.reach_bound.2.2
  have hp := C.pair_threshold
  unfold pairGain pairDiscount pairCost pairRebate pairRad tail at hp
  rw [← angle_eq C.early_order.1 C.strictCS hsv C.left_s.2] at hp
  have he := turn (U := angle C.r C.s C.c C.v C.ξ) (S := C.s - C.z)
    hz (sub_lt_sub_right C.vd C.z) (sub_lt_sub_right C.dx C.z)
    (sub_lt_sub_right (C.xk.trans C.kY) C.z) (sub_lt_sub_right (C.xk.trans C.kh) C.z) ht
  simp only [sub_sub_sub_cancel_right] at hp hw he ⊢
  exact he hw hp

/-- Any certified upper estimate b for η and lower estimate T for the
last reach work together, including equality in the quadratic guard. -/
theorem guarded_turn (ht : C.x - C.z < T) (hu : T ≤ C.lastReach) (hm : C.η ≤ b)
    (he : e < C.v) (hd : C.h - C.s ≤ e - b)
    (hb : (C.h - C.s) * (C.s - b + (e - b)) ≤ (e - b) ^ 2) :
    angle C.r C.s C.c C.v e * (T * (C.h - C.v)) <
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) T := by
  have hs := C.su.trans (C.ui.trans (C.iK.trans C.Kv))
  have hv := C.dx.trans (C.xk.trans C.kh)
  have hz := C.zr.trans (C.early_order.1.trans (C.strictCS.trans (C.strictSD.trans C.dx)))
  have h₁ := relax (C.ηξ.trans C.left_s.2) C.ηξ (C.strictSD.trans hv) C.lower_room hm hd hb
  have h₂ := lower_angle (c := C.c) (C.early_order.1.trans C.strictCS) hs he h₁.le
  exact (mul_le_mul_of_nonneg_right h₂ (mul_pos ((sub_pos.mpr hz).trans ht)
    (sub_pos.mpr (C.vd.trans hv))).le).trans_lt (C.projected_turn ht hu)

end
end SPR.N9.FreePin.Layout
