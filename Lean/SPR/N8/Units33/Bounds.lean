import SPR.N8.Units33.Order

/-!
# Homogeneity of the two width budgets
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p


theorem tail_debit : (B.tail u).debit = B.debit / B.scale u ^ 2 := by
  simp only [Tail33.Frame.debit, Frame.tail, Frame.atCoord, Frame.debit]
  have h := H.scale_pos p
  field_simp
  ring

theorem tail_free : (B.tail u).free = B.free / B.scale u := by
  simp only [Tail33.Frame.free, Frame.tail, Frame.atCoord, Frame.free]
  have h := H.scale_pos p
  field_simp
  ring

theorem tail_slack : (B.tail u).slack = B.slack / B.scale u := by
  rw [Tail33.Frame.slack, H.tail_free p]
  simp only [Frame.tail, Frame.atCoord, Frame.slack]
  have h := H.scale_pos p
  field_simp
  ring

theorem tail_bounds : Tail33.Bounds (B.tail u) := by
  have h := H.scale_pos p
  refine ⟨H.θpos, H.θone, div_pos H.Gp (H.W_pos p.upper.le), div_pos H.gap_pos h,
    div_pos H.prod_pos (pow_pos h 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.tail_debit p]
    simp only [Frame.tail, Frame.atCoord]
    field_simp
    linarith only [H.debit_bound]
  · rw [H.tail_slack p, H.tail_free p, H.tail_debit p]
    simp only [Frame.tail, Frame.atCoord]
    field_simp
    linarith only [H.debit_paid]
  · rw [H.tail_slack p]
    exact div_nonneg H.slack_nonneg h.le
  · simp only [Tail33.Frame.K, Frame.tail, Frame.atCoord]
    have hc := H.jump_cost
    unfold Frame.jump at hc
    field_simp
    linarith only [hc, mul_le_mul_of_nonneg_left p.lower H.shift_pos.le]
  · simp only [Tail33.Frame.K, Frame.tail, Frame.atCoord]
    have he := H.payment (H.pivot_pos p).le
    unfold Frame.jump at he
    field_simp
    linarith only [he]

end Valid

end
end SPR.N8.Data33
