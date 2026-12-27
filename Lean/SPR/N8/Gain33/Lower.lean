import SPR.N8.Gain33.Span

/-!
# Selecting either of the two prices below the large gap threshold
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

theorem from_panel {p : Panel} {q : Kind} {z D t u w : ℝ}
    (he : p.kind = q) (hc : p.InChart z D) (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (data q z D t u w).standard.Good := by
  have h := Panel.apply_chart (Panel.verified p) hc ht hu hw
  rw [he] at h
  exact h

namespace Scene.Valid

variable {B : Scene} (H : B.Valid)

include H

variable {w : ℝ} (hw : 0 ≤ w) (he : B.z * (1 - B.D) + B.C * w = (1 - B.D) * (1 + w) * B.E)
  (hd : (B.n + 1) * B.D < 1)

include hw he hd

theorem small_ticket (hz : B.z < 1 / 3) : Ticket B (data .small B.z B.D B.t B.u w) := by
  have hm := sub_pos.mpr H.D1
  have hp : 0 < 4 * B.D := mul_pos (by norm_num) H.dp
  refine ⟨H, rfl, rfl, rfl, rfl, mul_pos hm (by positivity), he, hp, ?_, by
    apply le_of_eq
    simp only [data, Input.L, add_assoc], ?_⟩
  · change 0 < B.C * (B.C + B.t) - 4 * B.D * B.z
    have h := mul_pos H.cp H.tp
    unfold C at *
    linarith only [h, sq_nonneg (B.z - B.D)]
  · change B.C ≤ B.price * (B.z * (4 * B.D))
    rw [price, if_neg hd.not_ge, if_pos hz, div_mul_cancel₀ _ (mul_pos H.zp hp).ne']

theorem mid_ticket (hz : 1 / 3 ≤ B.z) : Ticket B (data .mid B.z B.D B.t B.u w) := by
  have hm := sub_pos.mpr H.D1
  refine ⟨H, rfl, rfl, rfl, rfl, mul_pos hm (by positivity), he, H.cp, ?_, by
    apply le_of_eq
    simp only [data, Input.L, add_assoc], ?_⟩
  · change 0 < B.z * (B.C + B.t) - B.C * B.z
    linarith only [mul_pos H.zp H.tp]
  · change B.z ≤ B.price * (B.z * B.C)
    rw [price, if_neg hd.not_ge, if_neg hz.not_gt]
    have hc := H.cp
    field_simp
    exact le_rfl

omit hw he in
theorem below : ∃ r, Ticket B r ∧ r.standard.Good := by
  obtain ⟨v, hv, ev⟩ := H.span
  have hd' : (2 + B.z) * B.D < 1 := by unfold n at hd; linarith only [hd]
  rcases lt_or_ge B.z (1 / 3) with hz|hz
  · refine ⟨_, H.small_ticket hv ev hd hz, ?_⟩
    rcases lt_or_ge B.D B.z with h|h
    · exact from_panel (p := .A) rfl (Panel.a H.zp hz H.dp h) H.tp.le H.up hv
    · exact from_panel (p := .B) rfl (Panel.b H.zp hz h hd') H.tp.le H.up hv
  · exact ⟨_, H.mid_ticket hv ev hd hz, from_panel (p := .C) rfl
      (Panel.c H.zp hz H.z1 H.dp hd') H.tp.le H.up hv⟩

end Scene.Valid

end
end SPR.N8.Gain33
