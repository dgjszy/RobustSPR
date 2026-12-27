import SPR.N8.Recovery.First

/-!
# Recovering the nonzero constant only when it is needed

If any row reaches zero then the first does. Its positive height
makes the weak even value positive near zero, so that this row uses
the lower side. This argument also covers a starting cell above zero.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

theorem sides (n : ℕ) (j : Fin 9) :
    (u.sideE j = true ↔ (evenAxis (u.s n).weak).eval (u.point n j) < 0) ∧
    (u.sideH j = true ↔ (oddAxis (u.s n).weak).eval (u.point n j) < 0) := by
  let W := (u.s n).witness
  have hm := (u.live n).all_mem j
  have hw := (W.rows.physical _ hm).1
  have ⟨he,ho⟩ := axis_values_of_phase hw (W.phase.value (W.rows.frequency j))
  have hc := (W.rows.phase_cells W.stable W.failed W.cert W.phase hm).1.trig_signs
  have h : phaseCell (W.phase.angle (W.rows.frequency j)) = u.digit j := by
    have heq : PhaseChart.positive.rowIndex j = j := Fin.ext (Nat.zero_add _)
    have hr := (u.live n).cells j
    rw [heq] at hr
    exact hr
  rw [h] at hc
  change (u.sideE j = true ↔ (evenAxis (numeratorPoly W.cert.weak)).eval
      ((W.rows.frequency j)^2) < 0) ∧ (u.sideH j = true ↔
      (oddAxis (numeratorPoly W.cert.weak)).eval ((W.rows.frequency j)^2) < 0)
  have negative {a b : ℝ} (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
    exact ⟨fun h ↦ neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
  rw [he,ho,negative (W.phase.amplitude_pos hw),
    negative (div_pos (W.phase.amplitude_pos hw) hw),
    sideE,sideH,← hc.1,← hc.2]
  simp

theorem positive_at_zero {j : Fin 9} (hx : Tendsto (fun n ↦ u.point n j) atTop (𝓝 0)) :
    0 < u.P.eval 0 := by
  have h : Tendsto (fun n ↦ u.point n 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun n ↦ (u.point_pos n 0).le) (fun n ↦ (u.point_mono n).monotone (Fin.zero_le _))
  have hh := (u.tend_end h (u.sideH 0)).eventually (lt_mem_nhds (u.odd_zero _))
  obtain ⟨n,hn⟩ := hh.exists
  change 0 < (oddEnd (u.s n).source (u.sideH 0)).eval (u.point n 0) at hn
  rw [(u.readings n 0).2] at hn
  have ha := u.height_sign n 0
  norm_num at ha
  have he : u.sideE 0 = false := by
    apply Bool.eq_false_iff.mpr
    exact fun he ↦ (pos_of_mul_pos_left hn ha.le).not_gt ((u.sides n 0).1.mp he)
  exact (u.first_zero he h).2

end
end SPR.N8.Shift.Run
