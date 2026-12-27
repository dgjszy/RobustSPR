import SPR.N9.Descent.Scale
import SPR.N9.Descent.Cut

/-!
# The early middle row takes less than its fraction of the total gap
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

namespace FrameBound

variable (F : Frame) {Q f : ℝ}

theorem bx : F.b < F.π := F.br.trans F.S.L.rs
theorem ps : F.π < F.s := F.pu.trans F.us
theorem bs : F.b < F.s := (bx F).trans (ps F)

theorem bcharge (h : F.Reads Q) (hq : 1 - F.α < Q) :
    F.b * (1 - F.b) ^ 3 * (F.c - F.b) <
      (F.b - F.r) * (F.s - F.b) * F.S.p * (F.π - F.b) * slack F.S.p F.b := by
  have hv := mul_lt_mul_of_pos_left (bx F) F.S.gain
  have hc := cut h.pos F.bp F.bi (sub_pos.mpr F.br) (sub_lt_sub_right F.re F.b)
    F.S.gain (sub_pos.mpr (bx F)) (sub_pos.mpr F.bc) (eps_pos F F.bp F.bi)
    (slack_pos F.good.p1 F.bp F.bi) (eps_cap F F.bp F.bi (hv.trans F.good.small).le) h.b
  have hh := mul_pos (mul_pos F.bp (pow_pos (sub_pos.mpr F.bi) 2)) (sub_pos.mpr F.bc)
  have hl : 1 - F.b < Q := (sub_lt_sub_left (F.aa.trans F.ab) _).trans hq
  linarith only [hc,mul_lt_mul_of_pos_right hl hh]

theorem early (h : F.Reads Q) (hq : 1 - F.α < Q)
    (he : (span F).N * (F.s - F.π) < (1 - F.π) * (R F - P F)) :
    (1 - P F) * (F.c - F.b) < (1 - R F) * (F.π - F.b) := by
  have hi : F.S.p * (1 - P F) * (F.s - F.b) * slack F.S.p F.b < (1 - F.b) ^ 3 :=
    (span F).early (broad F he) (ps F) F.bp (bx F)
  have h₁ := mul_lt_mul_of_pos_left (bcharge F h hq) (sub_pos.mpr F.good.small)
  have h₂ := mul_lt_mul_of_pos_left hi (mul_pos (sub_pos.mpr F.rb) (sub_pos.mpr (bx F)))
  apply lt_of_mul_lt_mul_right _ F.bp.le
  rw [mul_assoc (1 - R F),mul_comm (F.π - F.b),← mul_assoc (1 - R F),
    sub_mul 1 (R F),one_mul,r_eq]
  apply lt_of_mul_lt_mul_right _ (pow_pos (sub_pos.mpr F.bi) 3).le
  change (1 - P F)*_ * _ * _ < _
  change (1 - P F)*_ < _ at h₁
  linarith only [h₁,h₂]

end FrameBound
end
end SPR.N9.Descent

