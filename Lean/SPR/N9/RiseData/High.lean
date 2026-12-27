import SPR.N9.RiseData.Joint

/-!
# Displaced high distances at one peak

The left factor uses the fourth-root cost. For the right factor
the only loss is the positive early shift.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem left_gt : 1 < PeakPrice.left M := (one_lt_div (zp M)).mpr (zl M)
theorem right_gt : 1 < PeakPrice.right M := (one_lt_div (zp M)).mpr (zI M)
theorem left_shift : shift M < PeakPrice.left M := (shift_lt M).trans (left_gt M)
theorem right_shift : shift M < PeakPrice.right M := (shift_lt M).trans (right_gt M)

theorem shift_base : shift M < P M / z M - delta M := by
  rw [shift,delta,← sub_div]
  apply div_lt_div_of_pos_right _ (zp M)
  linarith only [bR M,Rη M,eP M]

theorem left_eq : PeakPrice.fourth M * (PeakPrice.left M - shift M) = 1 - shift M := by
  have h₁ := sub_pos.mpr ((bz M).trans (zl M))
  have hz := zp M
  change (z M - b M) / (l M - b M) * (l M / z M - b M / z M) = 1 - b M / z M
  rw [← sub_div]
  field_simp

variable {M} (q : Secant.Peak M)

def highL := PeakPrice.fourth M * (1 - PeakPrice.left M * q.x)
def highR := (1 - shift M) * (1 - PeakPrice.right M * q.x) / (PeakPrice.right M - shift M)

theorem low_left : 0 < 1 - PeakPrice.left M * q.x := by
  have hh : PeakPrice.left M < PeakPrice.top M := div_lt_div_of_pos_right
    (M.wm 4 5 (by decide) (by decide) (by decide)) (zp M)
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right hh q.xp).trans (Secant.domain M _))

theorem low_right : 0 < 1 - PeakPrice.right M * q.x :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Secant.hw M) (zp M))
    q.xp).trans (Secant.domain M _))

theorem hlp : 0 < highL q :=
  mul_pos (div_pos (sub_pos.mpr (bz M)) (sub_pos.mpr ((bz M).trans (zl M)))) (low_left q)

theorem hrp : 0 < highR q :=
  div_pos (mul_pos (sub_pos.mpr (shift_lt M)) (low_right q)) (sub_pos.mpr (right_shift M))

theorem left_paid :
    highL q * (PeakPrice.left M - shift M) = (1 - shift M) * (1 - PeakPrice.left M * q.x) := by
  rw [highL,mul_right_comm,left_eq]

theorem right_paid :
    highR q * (PeakPrice.right M - shift M) = (1 - shift M) * (1 - PeakPrice.right M * q.x) :=
  div_mul_cancel₀ _ (sub_pos.mpr (right_shift M)).ne'

theorem right_bound : highR q ≤ z M / I M - q.x := by
  have hi : 0 < PeakPrice.right M := zero_lt_one.trans (right_gt M)
  have he : z M / I M = 1 / PeakPrice.right M := by
    change z M / I M = 1 / (I M / z M)
    rw [one_div,inv_div]
  rw [he,highR,div_le_iff₀ (sub_pos.mpr (right_shift M))]
  apply le_of_mul_le_mul_left _ hi
  rw [← mul_assoc (PeakPrice.right M) (1 / _ - q.x),
    mul_sub (PeakPrice.right M) (1 / _), mul_one_div_cancel hi.ne']
  linarith only [mul_pos (mul_pos (shift_pos M) (sub_pos.mpr (right_gt M))) (low_right q)]

theorem left_bound (ht : lifted M) :
    budget M * highL q ≤ budget M * (1 - q.x) -
      (1 - (P M / z M - delta M) * q.x) * ((1 - z M / I M) ^ 2 * (1 + P M / z M)) := by
  have he : 1 - q.x - highL q = (1 - PeakPrice.fourth M) * (1 - shift M * q.x) := by
    unfold highL
    linarith only [congrArg (fun a : ℝ => a * q.x) (left_eq M)]
  have hh := mul_lt_mul_of_pos_left (fourth_bill M ht) (sub_pos.mpr (shift_prod q))
  have hn := mul_nonneg (sq_nonneg (1 - z M / I M))
    (add_pos one_pos (div_pos (P_pos M) (zp M))).le
  linarith only [hh,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (shift_base M).le q.xp.le) hn,
    congrArg (fun a : ℝ => budget M * a) he]

end SPR.N9.RiseData
end
