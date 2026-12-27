import SPR.N8.Envelope.Large

/-!
# The upper half of the small even gap comparison
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

omit h in
private theorem cubic {c : ℝ} (hc : 4 / 9 ≤ c) :
    0 ≤ 108 * c * (c - 25 / 36) ^ 2 + 23 * c / 12 - 1 := by
  rcases le_total c (12 / 23) with he|he
  · have hp : (1 / 6:ℝ) ≤ 25 / 36 - c := by linarith only [he]
    have ht := pow_le_pow_left₀ (by norm_num) hp 2
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ c by linarith only [hc]), hc]
  · have hp : 0 ≤ c := by linarith only [hc]
    linarith only [he, mul_nonneg hp (sq_nonneg (c - 25 / 36))]

theorem extraHigh (hd : (S.n + 1) * S.D < 1) (hh : 8 / 9 ≤ S.z + 2 * S.D) :
    3 * (1 - M S) ≤ 4 * S.c ^ 2 := by
  have ht := sub_pos.mpr (h.ds hd)
  have ha : 4 / 9 ≤ S.c := by unfold c; linarith only [h.zp, hh]
  have hb : 8 / 9 - S.c ≤ S.D := by unfold c; linarith only [hh]
  have hg : 0 < 1 - (8 / 9 - S.c) := by linarith only [ha]
  have hm : (8 / 9 - S.c) + S.c * (8 / 9 - S.c) / (1 - (8 / 9 - S.c)) ≤ M S := by
    have hf : M S = S.D + S.c * S.D / (1 - S.D) := by
      rw [M]
      field_simp
      unfold c n
      ring
    rw [hf]
    apply add_le_add hb
    rw [div_le_div_iff₀ hg ht]
    linarith only [mul_le_mul_of_nonneg_left hb h.cp.le]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) (by norm_num : (0:ℝ) ≤ 3))
  set u := 8 / 9 - S.c with hu
  field_simp
  rw [hu]
  linarith only [cubic ha]

theorem squareM (hd : (S.n + 1) * S.D < 1) :
    -((1 - M S) ^ 2) ≤ 4 * (S.c ^ 2 - S.z * (1 + S.D * (S.z + M S))) := by
  have he := sq_nonneg (2 * (S.z * (S.z + M S) - 1) + (1 - M S) * (1 + S.z + M S))
  have hm := h.mp.trans (h.boundM hd)
  have hz := h.zp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 1 + S.z + M S by positivity))
  have hc : S.c * (1 + S.z + M S) = (1 + S.z) * (S.z + M S) := by
    have ha := h.sumM hd
    unfold n at ha
    unfold c
    linarith only [ha]
  have hb : S.D * (1 + S.z + M S) = M S := h.sumM hd
  linear_combination he - 4 * (S.c * (1 + S.z + M S) + (1 + S.z) * (S.z + M S)) * hc +
    4 * S.z * (S.z + M S) * (1 + S.z + M S) * hb

theorem highSecond (hd : (S.n + 1) * S.D < 1) (hh : 8 / 9 ≤ S.z + 2 * S.D) :
    3 * S.z * (1 + S.D * (S.z + M S)) ≤ (4 - M S) * S.c ^ 2 := by
  have he := mul_le_mul_of_nonneg_left (h.extraHigh hd hh) (sub_pos.mpr (h.mtM hd)).le
  linarith only [he, h.squareM hd]

theorem highFirst (hd : (S.n + 1) * S.D < 1) (hh : 8 / 9 ≤ S.z + 2 * S.D) :
    3 * S.z * (1 + S.D / S.n) ≤ (4 - M S) * S.c ^ 2 := by
  have hz := h.zp
  have hn := h.np
  rcases le_or_gt (1 / S.n) (S.z + M S) with he|he
  · refine le_trans ?_ (h.highSecond hd hh)
    have hp := h.dp
    rw [div_eq_mul_one_div S.D]
    gcongr
  have ht := sub_pos.mpr (h.ds hd)
  rw [h.ratioM hd, div_lt_div_iff₀ ht hn] at he
  unfold c n at he
  have hx : S.z < 1 / 4 := by
    by_contra! hq
    linarith only [he, hh, mul_le_mul_of_nonneg_left hh hz.le, hq,
      pow_le_pow_left₀ (by norm_num) hq 2]
  have hc : (8 / 9 + S.z) / 2 ≤ S.c := by unfold c; linarith only [hh]
  have ha : S.z * (1 + S.D / S.n) ≤ S.c ^ 2 := by
    rw [show 1 + S.D / S.n = (1 + S.c) / S.n by field_simp; unfold n c; ring]
    rw [← mul_div_assoc, div_le_iff₀ hn]
    have ha := mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ (S.c + (8 / 9 + S.z) / 2) * S.n - S.z by
        have hh' := h.cp
        unfold n
        linarith only [hh', mul_pos hh' hz, hx, sq_nonneg S.z])
    unfold n at ha ⊢
    linarith only [ha, sq_nonneg (S.z - 1 / 4), hx, pow_pos hz 3]
  linarith only [ha, mul_nonneg (sub_nonneg.mpr (h.mtM hd).le) (sq_nonneg S.c)]

end Scene.Valid

end
end SPR.N8.Envelope
