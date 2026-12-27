import SPR.N9.FreeTail.Premium

/-!
# Retain the j to p transfer on the other side of the same secant
-/

noncomputable section
namespace SPR.N9.Twelve.Frame.Fifth
open SPR.N8 Chord12 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def pairedMark (p : ℝ) := F.mark p * F.shiftFactor

theorem pairedMark_pos {p : ℝ} (hj : D.j < p) : 0 < F.pairedMark p :=
  mul_pos (F.mark_pos hj) F.shiftFactor_pos

theorem mark_p {p : ℝ} (hj : D.j < p) :
    F.mark p * ((D.j - F.v) / (p - F.v)) = (D.j - D.τ) / (p - D.τ) := by
  have ha := sub_pos.mpr F.vj
  have hb := sub_pos.mpr (F.vj.trans hj)
  unfold mark
  field_simp

theorem shifted_reserve (hn : D.ν < D.m) :
    F.shiftFactor * D.reserve F.v ≤ D.reserve D.τ := by
  have h₂ := Bill.down F.tv (F.vx.trans D.xγ) (D.γν.trans hn)
  have h₃ := Bill.down F.tv (F.vx.trans D.xν') hn
  have h₄ := Bill.down F.tv (F.vx.trans (D.xν'.trans D.νδ)) D.δn
  have h := (h₂.mul h₃).mul h₄
  have he := le_trans (le_mul_of_one_le_left h.last.le (le_add_of_nonneg_right
    (mul_nonneg (sub_pos.mpr F.tv).le h.amount))) h.compare
  have hf : 0 < Chord12.first D.α D.τ :=
    div_pos (D.αp.trans D.ατ) (sub_pos.mpr D.ατ)
  have hh := mul_le_mul_of_nonneg_left he hf.le
  unfold reserve
  simp only [← mul_assoc] at hh ⊢
  rw [F.shift_first]
  exact hh

theorem mark_price {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    F.pairedMark p * (D.window * D.latePenalty) < D.denomCost p D.τ / F.upperPool p := by
  have hp := F.shifted hn hj
  have he : F.pairedMark p * D.pool p F.v ≤ D.pool p D.τ := by
    rw [pairedMark,pool,pool,mul_comm (F.mark p),mul_mul_mul_comm,F.mark_p hj]
    have ha := div_pos (sub_pos.mpr D.τj) (sub_pos.mpr (D.τj.trans hj))
    exact mul_le_mul_of_nonneg_right (F.shifted_reserve hn) ha.le
  have hu := mul_le_of_le_one_left hp.1.le D.before_small
  rw [lt_div_iff₀ (F.upper_pos hn hj),denomCost,D.before_window,
    mul_assoc (D.window * D.latePenalty) (D.pool p D.τ)]
  have hs := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu (F.pairedMark_pos hj).le).trans he) D.gp.le).trans_lt
    (mul_lt_mul_of_pos_left D.first_credit (hp.1.trans_le hp.2))
  unfold upperPool
  exact lt_of_eq_of_lt (by ac_rfl)
    (mul_lt_mul_of_pos_left hs (mul_pos D.window_pos D.penalty_pos))

theorem mark_six {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    F.pairedMark p * (D.window * D.latePenalty) * F.lateWeight q < F.secondDebit p q := by
  have h := mul_lt_mul_of_pos_right (F.mark_price hn hj)
    (mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi))
      (div_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τk)))
      (div_pos (sub_pos.mpr (qb hj hq)) (sub_pos.mpr (D.τj.trans (hj.trans hq))))) F.point_pos)
  have ht := mul_lt_mul_of_pos_left (F.weight_lt (qb hj hq))
    (mul_pos (F.pairedMark_pos hj) (mul_pos D.window_pos D.penalty_pos))
  have hr : F.pairedMark p * (D.window * D.latePenalty) * F.carry q <
      F.draw p q * (q - D.β) * F.point := by
    unfold carry draw
    convert h using 1
    ring
  apply (ht.trans hr).trans
  have he : F.point ≤ (D.x - D.i) / (D.x - F.v) * D.risk D.x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.vx),mul_comm F.point]
    exact F.optimum_bound
  have hd := F.draw_pos hn hj hq
  exact mul_lt_mul (mul_lt_mul_of_pos_left (sub_lt_sub_left D.xβ _) hd)
    he F.point_pos (mul_pos hd (sub_pos.mpr (D.xβ.trans (qb hj hq)))).le


end SPR.N9.Twelve.Frame.Fifth
end
