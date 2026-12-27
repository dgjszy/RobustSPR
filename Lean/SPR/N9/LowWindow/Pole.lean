import SPR.N9.LowWindow.Map

/-!
# A lower bound with both distances to the high poles

After division by the fourth weak root the product at the fifth contact
majorizes the square of a sum of square roots.
-/

noncomputable section
namespace SPR.N9.LowWindow

theorem pole {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (Real.sqrt a + Real.sqrt b)^2 ≤ (a+t) * (b+t) / t := by
  have hh : (Real.sqrt a * Real.sqrt b)^2 = a*b := by
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  rw [le_div_iff₀ ht,add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith only [sq_nonneg (Real.sqrt a * Real.sqrt b - t),hh]

open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem lp : 0 < l M := (RiseData.zp M).trans (zl M)

theorem x_eq : (chart M).x = z M / l M := by
  change 1 / (l M / z M) = _
  rw [one_div,inv_div]

theorem y_eq : (chart M).y = (h M - l M) / l M := by
  change (h M / z M - l M / z M) / (l M / z M) = _
  rw [← sub_div,div_div_div_cancel_right₀ (RiseData.zp M).ne']

theorem n_eq : (chart M).n = (K M - l M) / l M := by
  change (K M / z M - l M / z M) / (l M / z M) = _
  rw [← sub_div,div_div_div_cancel_right₀ (RiseData.zp M).ne']

theorem d_eq : (chart M).d = (l M - e M) / l M := by
  rw [Chart.d,x_eq]
  change 1 - e M / z M * (z M / l M) = _
  have hl := lp M
  have hz := RiseData.zp M
  field_simp

theorem saved : (chart M).S = SecantCap.saving M := by
  have hz := RiseData.zp M
  rw [Chart.S,late]
  change max 0 (1 - _ / ((l M / z M - s M / z M) * (l M / z M - 1))) = _
  rw [← sub_div,div_sub_one hz.ne',div_mul_div_comm,← sq,
    div_div_div_cancel_right₀ (sq_pos_of_pos hz).ne']
  rfl

theorem penalize :
    max 0 (-slopeψ M) ≤ (chart M).S := by
  have hd := mul_pos (sub_pos.mpr ((vf M).trans (fl M))) (sub_pos.mpr (fl M))
  have hu := mul_le_mul (sub_le_sub_left (sv M).le (l M))
    (sub_le_sub_left ((ig M).trans (gf M)).le (l M)) (sub_pos.mpr (fl M)).le
    (SecantCap.distance M).le
  rw [saved,SecantCap.saving,ResiduePair.saving,slopeψ,neg_sub]
  exact max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_left (high_pos M).le hd hu) _)

theorem pair_lower : (chart M).pair * l M ≤ ψ M (f M) := by
  have hl := lp M
  have hf := sub_pos.mpr (fl M)
  rw [← le_div_iff₀ hl,Chart.pair,y_eq,n_eq]
  apply le_trans (pole (div_pos (sub_pos.mpr (lh M)) hl).le
    (div_pos (sub_pos.mpr (lk M)) hl).le (div_pos hf hl))
  rw [← add_div,← add_div,ψ]
  field_simp
  exact le_of_eq (by ring)

theorem payment :
    PeakArc.amount M ≤ (chart M).d * (chart M).S / (chart M).pair := by
  have hl := lp M
  have ht := mul_le_mul (sub_le_sub_right (fl M).le (e M)) (penalize M)
    (le_max_left _ _) (sub_pos.mpr (RootFee.le' M)).le
  have hs := mul_nonneg (sub_pos.mpr (RootFee.le' M)).le
    ((le_max_left _ _).trans (penalize M))
  rw [PeakArc.amount,d_eq,div_mul_eq_mul_div,div_div]
  rw [mul_comm (l M),mul_comm (max _ _)]
  exact (div_le_div_of_nonneg_right ht (ψ_pos M (fl M)).le).trans
    (div_le_div_of_nonneg_left hs (mul_pos (chart M).pairp hl) (pair_lower M))

end SPR.N9.LowWindow
end
