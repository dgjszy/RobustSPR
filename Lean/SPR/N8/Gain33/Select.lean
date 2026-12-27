import SPR.N8.Gain33.Lower

/-!
# At and beyond the large gap threshold
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Scene.Valid

variable {B : Scene} (H : B.Valid)

include H

variable {w : ℝ} (hw : 0 ≤ w) (he : B.z + B.n * w = (1 + w) * B.E)
  (hd : 1 ≤ (B.n + 1) * B.D)

include hw he hd

theorem large_ticket : Ticket B (data .large B.z B.D B.t B.u w) := by
  have hn := H.np
  have hz := H.zp
  have hf := H.fp
  have hc := H.cp
  have hδ := H.δp
  have hm : 0 < (2 * B.n + 1) * B.δ := by positivity
  refine ⟨H, rfl, rfl, rfl, rfl, by change 0 < 1 + w; positivity, he, hm, ?_, ?_, ?_⟩
  · have h := H.shift_large hd
    have hp := (mul_nonneg hf.le (sq_nonneg (B.z * B.n - 1))).trans h
    have h₁ : 0 ≤ B.C * B.f * B.C - B.z * ((2 * B.n + 1) * B.δ) := by
      apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (B.n + 1) ^ 2)
      linarith only [hp]
    change 0 < B.C * B.f * (B.C + B.t) - (2 * B.n + 1) * B.δ * B.z
    linarith only [h₁, mul_pos (mul_pos hc hf) H.tp]
  · apply le_of_eq
    simp only [data, Input.L, add_assoc]
  · change B.C * B.f ≤ B.price * (B.z * ((2 * B.n + 1) * B.δ))
    rw [price, if_pos hd, div_mul_cancel₀ _ (mul_pos hz hm).ne']

theorem edge_ticket : Ticket B (data .edge B.z B.D B.t B.u w) := by
  have hn := H.np
  have hz := H.zp
  have hf := H.fp
  have hc := H.cp
  have hδ := H.δp
  have hm : 0 < (2 * B.n + 1) * B.δ * (B.n + 1) ^ 2 := by positivity
  refine ⟨H, rfl, rfl, rfl, rfl, by change 0 < 1 + w; positivity, he, hm, ?_, ?_, ?_⟩
  · change 0 < B.C * B.f * (B.n + 1) ^ 2 * (B.C + B.t) -
      B.z * ((2 * B.n + 1) * B.δ * (B.n + 1) ^ 2) -
      B.f * (B.z * B.n - 1) ^ 2
    linarith only [H.shift_large hd, mul_pos (by positivity : 0 < B.C * B.f * (B.n + 1) ^ 2) H.tp]
  · change B.C * B.f * (B.n + 1) ^ 2 * (B.C + B.t) - B.z * ((2 * B.n + 1) * B.δ * (B.n + 1) ^ 2) -
      B.f * (B.z * B.n - 1) ^ 2 ≤ B.C * B.f * (B.n + 1) ^ 2 * (B.z + B.L) -
        (2 * B.n + 1) * B.δ * (B.n + 1) ^ 2 * B.z
    unfold C L
    linarith only [mul_nonneg hf.le (sq_nonneg (B.z * B.n - 1))]
  · change B.C * B.f * (B.n + 1) ^ 2 ≤ B.price * (B.z * ((2 * B.n + 1) * B.δ * (B.n + 1) ^ 2))
    rw [price, if_pos hd]
    exact le_of_eq (by field_simp)

omit hw he hd in
theorem select : ∃ r, Ticket B r ∧ (B.Clash (r.G / r.H) → False) := by
  suffices ∃ r, Ticket B r ∧ r.standard.Good by
    obtain ⟨r, h, hs⟩ := this
    exact ⟨r, h, fun c => h.standard (div_mul_cancel₀ _ h.hp.ne').symm c hs⟩
  rcases lt_or_ge ((B.n + 1) * B.D) 1 with h|h
  · exact H.below h
  obtain ⟨v, hv, ev⟩ := H.full
  have hd' : 1 ≤ (2 + B.z) * B.D := by unfold n at h; linarith only [h]
  rcases lt_or_ge B.z (1 / 3) with hz|hz
  · exact ⟨_, H.large_ticket hv ev h, from_panel (p := .E) rfl
      (Panel.e H.zp hz hd') H.tp.le H.up hv⟩
  · exact ⟨_, H.edge_ticket hv ev h, from_panel (p := .D) rfl
      (Panel.edge H.zp hz H.short hd') H.tp.le H.up hv⟩

end Scene.Valid

end
end SPR.N8.Gain33
