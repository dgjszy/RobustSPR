import SPR.N9.FreeOptics.Angle

/-!
# One simultaneous multiplicative gain at both upper-even readings
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem angle_lower {t : ℝ} (ht : C.v ≤ t) (hp : t ≤ C.p) :
    1 + C.angleRise * C.relativeSpan < C.evenAngle t / C.evenAngle C.q := by
  have hq := sub_pos.mpr (C.Kv.trans C.vq)
  have h₁ := sub_pos.mpr (C.Kv.trans C.vp)
  have h₂ := sub_pos.mpr (C.Kv.trans_le ht)
  have hb := C.evenGap_pos
  have ha := C.evenBill_gt C.vq.le
  have hm : C.evenBill C.q < C.evenBill t := by
    apply add_lt_add_right
    exact div_lt_div_of_pos_left C.evenProduct_pos
      (sub_pos.mpr (C.α_v.trans_le ht)) (sub_lt_sub_right (hp.trans_lt C.pq) C.α)
  have hh := div_lt_div₀ hm (sub_le_sub_right hp C.K) (hb.trans (ha.trans hm)).le h₂
  have he := add_lt_add_right hh 1
  rw [C.angle_cost_eq,lt_div_iff₀ (one_pos.trans (C.evenAngle_gt C.vq.le))]
  apply lt_trans _ he
  rw [evenAngle]
  have := add_pos hq hb
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr ha) hq) (sub_pos.mpr C.pq)]

theorem relRate_lower {t r : ℝ} (ht : C.v ≤ t) (hp : t ≤ C.p) (hr : 0 ≤ r)
    (hh : r * C.leadingPart C.q < C.leadingPart t) :
    r * (1 + C.angleRise * C.relativeSpan) < C.relRate t := by
  have he := (lt_div_iff₀ (C.leadingPart_pos C.vq.le)).mpr hh
  rw [relRate,C.φ_eq ht,C.φ_eq C.vq.le,mul_div_mul_comm]
  exact mul_lt_mul he (C.angle_lower ht hp).le
    (add_pos one_pos (mul_pos C.angleRise_pos C.relativeSpan_pos)) (hr.trans he.le)

theorem slope_bound {ε : ℝ} (hε : 1 - ε * C.relativeSpan ≥ 0)
    (hh : (1 - ε * C.relativeSpan) * C.leadingPart C.q < C.leadingPart C.p) :
    C.chord.d * C.chord.S < ε - (1 - ε * C.relativeSpan) * C.angleRise := by
  have h := C.relRate_lower C.vp.le le_rfl hε hh
  have he : 1 - C.chord.d * (C.chord.S - C.chord.T) = C.relRate C.p := C.slope_eq
  rw [← C.relativeSpan_eq] at he
  apply lt_of_mul_lt_mul_right _ C.relativeSpan_pos.le
  linarith only [he,h]


end SPR.N9.FreePin.Layout
end
