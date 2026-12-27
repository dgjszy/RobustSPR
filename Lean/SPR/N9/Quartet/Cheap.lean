import SPR.N9.Quartet.Ratio

/-!
# A size-free lower bound for the gain
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Remainder

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} (K : Remainder P)


theorem cheap :
    I.defect * I.q < 2 * (1 + I.q) * K.gainRatio := by
  obtain ⟨R⟩ := P.roots
  have hp := L.pp
  have hm := L.mpos
  have hv := sub_pos.mpr L.vp
  have hq := I.qp
  have hj := I.jp
  have hh₀ : I.g₀ < R.loss := by
    linarith only [R.higher,one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pW))]
  have hh : L.p ^ 2 * I.defect * (L.p - L.v) <
      K.gainRatio * (L.m - L.v) * (1 + L.p * I.j) * I.total := by
    apply lt_of_mul_lt_mul_right _ I.gpos.le
    exact (mul_lt_mul_of_pos_left hh₀ (mul_pos
      (mul_pos (sq_pos_of_pos hp) I.defect_pos) hv)).trans (K.down_ratio R)
  have h₁ : 4 * (1 + L.p * I.j) < 4 + L.p := by
    have he : 4 * I.j < 1 := by
      linarith only [I.tiny,mul_lt_mul_of_pos_right (Plot.large_step L) hj]
    linarith only [mul_lt_mul_of_pos_left he hp]
  have h₂ : I.q * I.total < 4 * L.p * (1 + I.q) := by
    linarith only [I.sum_low,mul_lt_mul_of_pos_right L.vp hq,L.step,hm]
  have h₃ : (1 + L.p * I.j) * (I.q * I.total) < (4 + L.p) * L.p * (1 + I.q) := by
    linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hq I.total_pos),
      mul_lt_mul_of_pos_left h₂ (show 0 < 4 + L.p by positivity)]
  have h₄ : (L.m - L.v) * (4 + L.p) * L.p < 2 * L.p ^ 2 * (L.p - L.v) := by
    have hg : L.m * (4 + L.p) < 2 * L.p ^ 2 := by
      rw [show L.p = L.m + 1 from L.step]
      linarith only [sq_nonneg (L.m - 1 / 2)]
    linarith only [mul_lt_mul_of_pos_right (Plot.middle_step L) (show 0 < 4 + L.p by positivity),
      mul_lt_mul_of_pos_right hg hv]
  apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos hp) hv).le
  linarith only [mul_lt_mul_of_pos_right hh hq,
    mul_lt_mul_of_pos_left h₃ (mul_pos K.pos_ratio (sub_pos.mpr L.vm)),
    mul_lt_mul_of_pos_right h₄ (mul_pos K.pos_ratio (add_pos zero_lt_one hq))]

end Remainder

end
end SPR.N9.Quartet

