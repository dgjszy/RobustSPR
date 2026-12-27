import SPR.N9.Quartet.AllSizes

/-!
# The gain coefficient on the short interval
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem g₀_short (hm : L.m ≤ 2) : 4 * L.p * I.g₀ < 3 := by
  have h : I.load < I.q := by
    have ht := I.toll
    unfold loss at ht
    linarith only [ht,I.defect_pos,mul_pos I.jp
      (add_pos zero_lt_one (mul_pos (mul_pos zero_lt_two (sub_pos.mpr L.vp)) I.qp))]
  have hg := mul_pos (sub_pos.mpr L.vp) I.qp
  have hj := mul_pos (sub_pos.mpr L.vp) I.jp
  have hs : I.g₀ * (1 + (L.p - L.v) * I.q) ^ 2 < I.q := by
    apply lt_of_le_of_lt _ h
    unfold load
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right I.gpos.le (one_le_pow₀ (le_add_of_nonneg_right hj.le)))
      (sq_nonneg _)
  have he : 4 * (L.p - L.v) * I.g₀ < 1 := by
    apply lt_of_mul_lt_mul_right _ I.qp.le
    linarith only [hs,mul_nonneg I.gpos.le (sq_nonneg ((L.p - L.v) * I.q - 1))]
  have hd : L.p < 3 * (L.p - L.v) := by linarith only [hm,L.step,L.vm]
  linarith only [he,mul_lt_mul_of_pos_right hd I.gpos]

theorem ratio_short (hm : L.m ≤ 2) :
    16 * (L.m - L.v) * (L.p + L.v) ≤ 17 * L.m * (L.p - L.v) := by
  have hs : 16 * L.v * (L.m - L.v - 1) ≤ L.m * (L.p - L.v) := by
    rcases le_or_gt (L.m - L.v) 1 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (by norm_num) L.vpos).le (sub_nonpos.mpr h)).trans
          (mul_pos L.mpos (sub_pos.mpr L.vp)).le
    have hh : L.m ^ 2 ≤ L.m * (L.p - L.v) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith only [h,hm,L.step]) L.mpos.le
    linarith only [hh,sq_nonneg (L.v - (L.m - L.v - 1)),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3 * L.m - 2 by linarith only [h,L.vpos])]
  linarith only [hs,congrArg (fun z => L.v * z) L.step]

end Plot

end
end SPR.N9.Quartet

