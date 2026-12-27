import SPR.N9.FreeDebit.Pool

/-!
# The sixth debit retains the shift factor even after optimizing over x
-/

noncomputable section
namespace SPR.N9.Twelve.Frame.Fifth
open SPR.N8 Chord12 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def lateWeight (q : ℝ) :=
  (F.v - D.τ) / (D.i - D.τ) * ((D.β - D.i) / (D.β - F.v)) * ((q - D.β) / (q - D.τ))

theorem weight_pos {q : ℝ} (hq : D.β < q) : 0 < F.lateWeight q :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi))
    (div_pos (sub_pos.mpr ((F.iu.trans F.uv).trans F.vb)) (sub_pos.mpr F.vb)))
    (div_pos (sub_pos.mpr hq) (sub_pos.mpr (D.τβ.trans hq)))

theorem weight_lt {q : ℝ} (hq : D.β < q) : F.lateWeight q < F.carry q := by
  have he := F.last_lower hq
  rw [F.mix,lastRate] at he
  apply lt_of_mul_lt_mul_left _ D.penalty_pos.le
  unfold lateWeight
  linarith only [he]

theorem shift_draw {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    F.shiftFactor * (D.window * D.latePenalty) * F.carry q <
      F.draw p q * (q - D.β) * F.point := by
  have h := mul_lt_mul_of_pos_right (F.shifted_fee hn hj)
    (mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi))
      (div_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τk)))
      (div_pos (sub_pos.mpr (qb hj hq)) (sub_pos.mpr (D.τj.trans (hj.trans hq))))) F.point_pos)
  unfold carry draw
  convert h using 1
  ring

theorem sixth_debit {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    F.shiftFactor * (D.window * D.latePenalty) * F.lateWeight q < F.secondDebit p q := by
  have ht := mul_lt_mul_of_pos_left (F.weight_lt (qb hj hq))
    (mul_pos F.shiftFactor_pos (mul_pos D.window_pos D.penalty_pos))
  apply (ht.trans (F.shift_draw hn hj hq)).trans
  have he : F.point ≤ (D.x - D.i) / (D.x - F.v) * D.risk D.x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.vx),mul_comm F.point]
    exact F.optimum_bound
  have hd := F.draw_pos hn hj hq
  exact mul_lt_mul (mul_lt_mul_of_pos_left (sub_lt_sub_left D.xβ _) hd)
    he F.point_pos (mul_pos hd (sub_pos.mpr (D.xβ.trans (qb hj hq)))).le


end SPR.N9.Twelve.Frame.Fifth
end
