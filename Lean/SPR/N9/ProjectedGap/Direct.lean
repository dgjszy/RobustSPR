import SPR.N9.ProjectedGap.Weak

/-!
# Keeping the observed distance instead of its upper estimate

After estimating the lower root by the width, keep the actual d.
The two radicands now involve only six weak and six marked positions.
-/
namespace SPR.N9.ProjectedGap
noncomputable section
open GapCost

theorem direct {h Y d v x s a : ℝ} (hv : v < d) (hd : d < x)
    (hh : x < h) (hy : x < Y)
    (hp : a * ((h - v) * (Y - v) / (d - v)) < rebate (d - s) ((h - d) * (Y - d) / (d - v))) :
    a * ((h - v) * (x - v)) < rebate ((d - v) * (d - s)) ((h - d) * (x - d)) := by
  have hp₀ := sub_pos.mpr hv
  have hh₀ := sub_pos.mpr (hd.trans hh)
  have hm := sub_pos.mpr (hv.trans hd)
  rcases lt_or_ge a 0 with hu|hu
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hu (mul_pos (sub_pos.mpr
      ((hv.trans hd).trans hh)) hm)) (by unfold rebate; positivity)
  have hn := mul_lt_mul_of_pos_left hp hp₀
  rw [mul_left_comm, mul_div_cancel₀ _ hp₀.ne', scale_rebate hp₀,
    mul_div_cancel₀ _ hp₀.ne'] at hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hy.le v) (sub_pos.mpr ((hv.trans hd).trans hh)).le) hu) ?_
  exact hn.trans_le (rebate_mono le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.le d) hh₀.le))

end
end SPR.N9.ProjectedGap

namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame GapCost GapRatio ProjectedGap
variable (C : Layout) {b e q₀ : ℝ}

theorem actual_turn (he : e < C.v) (h₁ : C.ξ < e) :
    angle C.r C.s C.c C.v e * ((C.h - C.v) * (C.x - C.v)) <
      rebate ((C.d - C.v) * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) := by
  have hs := C.su.trans (C.ui.trans (C.iK.trans C.Kv))
  have hh := C.xk.trans C.kh
  have hv := C.vd.trans C.dx
  have h₂ := lower_angle (c := C.c) (C.early_order.1.trans C.strictCS) hs he h₁.le
  have hp := C.pair_threshold
  unfold pairGain pairDiscount pairCost pairRebate pairRad tail at hp
  rw [← angle_eq C.early_order.1 C.strictCS hs C.left_s.2] at hp
  exact (mul_le_mul_of_nonneg_right h₂ (mul_pos (sub_pos.mpr (hv.trans hh))
    (sub_pos.mpr hv)).le).trans_lt (ProjectedGap.direct C.vd C.dx hh (C.xk.trans C.kY) hp)

theorem direct_turn (hm : C.η ≤ b)
    (he : e < C.v) (hd : C.h - C.s ≤ e - b)
    (hb : (C.h - C.s) * (C.s - b + (e - b)) ≤ (e - b) ^ 2) :
    angle C.r C.s C.c C.v e * ((C.h - C.v) * (C.x - C.v)) <
      rebate ((C.d - C.v) * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) := by
  have hh := C.xk.trans C.kh
  have h₁ := relax (C.ηξ.trans C.left_s.2) C.ηξ (C.strictSD.trans (C.dx.trans hh))
    C.lower_room hm hd hb
  exact C.actual_turn he h₁

/-- The early origin may also be kept instead of the square root.
The bound uses the unshifted position of the first contact. -/
theorem origin_turn (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z)
    (he : e < C.v)
    (hs : C.weakCap q₀ + C.first.t + (C.h - C.s) ≤ e) :
    angle C.r C.s C.c C.v e * ((C.h - C.v) * (C.x - C.v)) <
      rebate ((C.d - C.v) * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, _⟩ := h.compare
  have ho := (Room115.odd_free C L).first_budget.open₀
  simp only [Twelve.Frame.Fifth.lost, realFifth, moved] at ho
  have hw : C.ω < C.first.t := by
    have hz := C.ωα.trans C.αz
    unfold z at hz
    exact hz.trans (sub_lt_self _ C.pos)
  apply C.actual_turn he
  have hk := C.su.trans (C.ui.trans C.iK)
  linarith only [hs, hw, ho, hk, C.kh, (C.weak_bounds hx hq).2.2.2.1]

theorem observed_turn (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z)
    (he : e < C.v) (hd : C.h - C.s ≤ e - C.weakCap q₀)
    (hb : (C.h - C.s) * (C.s - C.weakCap q₀ + (e - C.weakCap q₀)) ≤ (e - C.weakCap q₀) ^ 2) :
    angle C.r C.s C.c C.v e * ((C.h - C.v) * (C.x - C.v)) <
      rebate ((C.d - C.v) * (C.d - C.s)) ((C.h - C.d) * (C.x - C.d)) :=
  C.direct_turn (C.weak_bounds hx hq).2.2.2.1 he hd hb

end
end SPR.N9.FreePin.Layout
