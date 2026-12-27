import SPR.N9.FreeDebit.Long

/-!
# Read the two distinct losses at j in the unmodified physical chart
-/

noncomputable section
namespace SPR.N9.Twelve.Frame.Fifth
open SPR.N8 Chord12 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def mark (t : ℝ) := (t - F.v) / (t - D.τ) * ((D.j - D.τ) / (D.j - F.v))

theorem mark_pos {t : ℝ} (ht : D.j < t) : 0 < F.mark t :=
  mul_pos (div_pos (sub_pos.mpr (F.vj.trans ht)) (sub_pos.mpr (D.τj.trans ht)))
    (div_pos (sub_pos.mpr D.τj) (sub_pos.mpr F.vj))

theorem mark_gt {t : ℝ} (ht : D.j < t) : 1 < F.mark t := by
  rw [mark,div_mul_div_comm,one_lt_div
    (mul_pos (sub_pos.mpr (D.τj.trans ht)) (sub_pos.mpr F.vj))]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr ht)]

theorem mark_late :
    D.premium D.τ * F.mark D.l = D.premium F.v := by
  have ha := sub_pos.mpr D.τj
  have hb := sub_pos.mpr D.τl
  unfold premium mark
  field_simp

theorem mark_step :
    F.mark D.l * (D.premium D.τ * ((D.n - D.τ) / (F.N - D.τ))) < F.frontTail F.v := by
  rw [← mul_assoc,mul_comm (F.mark D.l),F.mark_late]
  exact mul_lt_mul_of_pos_left F.shift_step
    (div_pos (sub_pos.mpr (F.vj.trans (D.jδ.trans D.δl))) (sub_pos.mpr F.vj))

theorem cost_marked :
    F.mark D.l * F.frontCost * (D.initial * D.scaleRoot D.τ) < F.fifth := by
  rw [mul_assoc,F.frontCost_eq,mul_left_comm (F.mark D.l)]
  exact mul_lt_mul_of_pos_left F.mark_step
    (mul_pos (mul_pos F.front_pos (sub_pos.mpr F.vh)) (sub_pos.mpr D.τk))

theorem mark_five : F.mark D.l * F.frontCost < F.firstDebit := by
  have ha := mul_pos D.initial_pos (mul_pos (sub_pos.mpr D.τh) D.bundle_pos)
  rw [← D.unbundle] at ha
  rw [firstDebit,taken,div_mul_eq_mul_div,lt_div_iff₀ ha,← mul_div_assoc,
    lt_div_iff₀ (sub_pos.mpr F.vx),F.unroll]
  have h := (mul_lt_mul_of_pos_left F.cost_marked (sub_pos.mpr F.vx)).trans F.quote_first
  linarith only [h]


end SPR.N9.Twelve.Frame.Fifth
end
