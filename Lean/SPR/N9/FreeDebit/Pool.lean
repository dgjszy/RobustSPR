import SPR.N9.Ratio115.Physical

/-!
# Charge the actual first-root displacement in the sixth reading
-/

noncomputable section
namespace SPR.N9.Twelve.Frame.Fifth
open SPR.N8 Chord12 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def shiftFactor := D.τ * (F.v - D.α) / ((D.τ - D.α) * F.v)

theorem shiftFactor_gt : 1 < F.shiftFactor := by
  rw [shiftFactor,one_lt_div (mul_pos (sub_pos.mpr D.ατ) F.vp)]
  linarith only [mul_pos (sub_pos.mpr F.tv) D.αp]

theorem shiftFactor_pos : 0 < F.shiftFactor := one_pos.trans F.shiftFactor_gt

theorem shift_first :
    F.shiftFactor * Chord12.first D.α F.v = Chord12.first D.α D.τ := by
  have ha := sub_pos.mpr D.ατ
  have hb := sub_pos.mpr (D.ατ.trans F.tv)
  have hc := F.vp
  unfold shiftFactor Chord12.first
  field_simp

theorem shifted_strong {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    F.shiftFactor * D.pool p F.v ≤ D.pool p D.τ := by
  have h₂ := Bill.down F.tv (F.vx.trans D.xγ) (D.γν.trans hn)
  have h₃ := Bill.down F.tv (F.vx.trans D.xν') hn
  have h₄ := Bill.down F.tv (F.vx.trans (D.xν'.trans D.νδ)) D.δn
  have h₅ := Bill.down F.tv F.vj hj
  have h := ((h₂.mul h₃).mul h₄).mul h₅
  have he := le_trans (le_mul_of_one_le_left h.last.le (le_add_of_nonneg_right
    (mul_nonneg (sub_pos.mpr F.tv).le h.amount))) h.compare
  have hf : 0 < Chord12.first D.α D.τ :=
    div_pos (D.αp.trans D.ατ) (sub_pos.mpr D.ατ)
  have hh := mul_le_mul_of_nonneg_left he hf.le
  unfold pool reserve
  simp only [← mul_assoc] at hh ⊢
  rw [F.shift_first]
  exact hh

theorem shifted_fee {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    F.shiftFactor * (D.window * D.latePenalty) < D.denomCost p D.τ / F.upperPool p := by
  have hp := F.shifted hn hj
  have he := F.shifted_strong hn hj
  have hu := mul_le_of_le_one_left hp.1.le D.before_small
  rw [lt_div_iff₀ (F.upper_pos hn hj),denomCost,D.before_window,
    mul_assoc (D.window * D.latePenalty) (D.pool p D.τ)]
  have hs := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu F.shiftFactor_pos.le).trans he) D.gp.le).trans_lt
    (mul_lt_mul_of_pos_left D.first_credit (hp.1.trans_le hp.2))
  unfold upperPool
  exact lt_of_eq_of_lt (by ring)
    (mul_lt_mul_of_pos_left hs (mul_pos D.window_pos D.penalty_pos))


end SPR.N9.Twelve.Frame.Fifth
end
