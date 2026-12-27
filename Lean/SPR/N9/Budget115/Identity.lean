import SPR.N9.Budget115.Totals

/-!
# Retain the signed even correction at each of the two contacts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 Budget115
variable (D : Frame)

def correction (t : ℝ) := (D.g*D.high t-D.p*D.low t) / D.high t

theorem correction_pos (t : ℝ) (ht : D.weak t * D.high t > 0)
    (hh : 0 < D.high t) (hl : D.S t = 0) (hu : 0 < D.P t) (hv : D.Live) :
    0 < D.correction t := by
  have hm := pos_of_mul_pos_left ht hh.le
  apply div_pos _ hh
  apply pos_of_mul_pos_right _ hm.le
  rw [hv.upper] at hu
  unfold S at hl
  linarith only [mul_pos D.gp hu,congrArg (D.p * ·) hl]

namespace Live
variable {D} (h : D.Live)
include h

theorem value {t : ℝ} (hz : D.S t = 0) (hf : D.low t ≠ 0)
    (ha : t ≠ D.a) (hb : t ≠ D.b) (hm : t < D.m) (hh : D.high t ≠ 0) :
    D.L.val t = D.early t * D.normalized t * D.correction t := by
  have ht := sub_pos.mpr hm
  have hd : D.denom t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hf
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)).ne') (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hb)).ne') ht.ne'
  have h₁ := D.cancel hf ha hb hm
  have h₂ := D.balance hf ha hb hm
  rw [h.at_even (.inr hz)] at h₂
  rw [D.late_eq hm] at h₁
  rw [D.late_eq hm,Chord12.test] at h₂
  rw [correction,← mul_div_assoc,eq_div_iff hh]
  apply mul_left_cancel₀ hd
  apply mul_left_cancel₀ ht.ne'
  linear_combination D.high t * h₂ + D.p * D.low t * h₁

end Live

end
end SPR.N9.Twelve.Frame
