import SPR.N9.SecantCap.Lengths

/-!
# The displacement and the price are charged at different poles

Keep the whole distance k − e in the odd inequality. Both replacements
of its denominator follow the root order, without assuming k close to K.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem far_compare :
    (e M - η M) / (k M - e M) < far M / (1 + far M) := by
  have hg := sub_pos.mpr (ηe M)
  have hv := sub_pos.mpr (ig M)
  have hi := sub_pos.mpr (H M).si
  have hx := sub_pos.mpr (odd_cap M)
  have hy := sub_pos.mpr ((zI M).trans (H M).ik)
  have he : (e M - η M) * (k M - z M + (I M - e M)) <
      (I M - z M) * (k M - z M) := by
    linarith only [RiseData.raw_odd M, mul_pos hv hx,mul_pos hv hy]
  have hp := add_pos hy (sub_pos.mpr ((RootFee.ze M).trans (zI M)))
  have hk := sub_pos.mpr ((RootFee.ze M).trans ((zI M).trans (H M).ik))
  have ho := sub_pos.mpr (zI M)
  have h₁ : (e M - η M) / (k M - e M) <
      (I M - z M) / (k M - e M + (I M - z M)) := by
    rw [div_lt_div_iff₀ hk (add_pos hk ho)]
    linarith only [he,mul_pos ho (sub_pos.mpr (RootFee.ze M))]
  have hf := sp M
  have hu : 0 < K M - z M := sub_pos.mpr (E M).ik
  have ht := add_pos hf hu
  apply lt_trans h₁
  rw [far,one_add_div hf.ne',div_div_div_cancel_right₀ hf.ne',
    div_lt_div_iff₀ (add_pos hk ho) ht]
  unfold span
  linarith only [mul_pos ho (sub_pos.mpr (ThirdFloor.before M)),
    mul_pos (sub_pos.mpr (RiseData.IK M)) hk]

theorem discount :
    (1 + far M) / (1 + 2 * far M) < (k M - e M) / (k M - η M) := by
  have hj := fp M
  have hv := sub_pos.mpr ((RootFee.ze M).trans ((zI M).trans (H M).ik))
  have hh := div_lt_div_iff₀ hv (add_pos one_pos hj) |>.mp (far_compare M)
  rw [div_lt_div_iff₀ (by positivity) (sub_pos.mpr
    ((ηe M).trans ((RootFee.ze M).trans ((zI M).trans (H M).ik))))]
  linarith only [hh]

theorem quota_discount :
    quota M * ((1 + far M) / (1 + 2 * far M)) < (k M - P M) / (k M - η M) := by
  have hp := sub_pos.mpr ((RootFee.ze M).trans ((zI M).trans (H M).ik))
  have he := sub_pos.mpr ((ηe M).trans ((RootFee.ze M).trans ((zI M).trans (H M).ik)))
  apply lt_trans (mul_lt_mul_of_pos_left (discount M) (qp M))
  rw [quota,div_mul_div_comm,div_lt_div_iff₀ (mul_pos (sub_pos.mpr (RootFee.ze M)) he) he]
  linarith only [mul_pos (mul_pos (sub_pos.mpr (eP M))
    (sub_pos.mpr ((zI M).trans (H M).ik))) he]

end SPR.N9.SecantCap
end
