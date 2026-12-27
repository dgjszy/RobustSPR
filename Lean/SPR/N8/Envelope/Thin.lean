import SPR.N8.Envelope.Sign

/-!
# A stronger estimate for the very short interval
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

theorem tiny (hd : (S.n + 1) * S.D < 1) : S.D < 1 / 2 := by
  linarith only [hd, mul_pos (sub_pos.mpr h.no) h.dp]

theorem thinFloor (hz : S.z ≤ 1 / 3) (hd : S.D ≤ 2 / 7) : 53 / 100 ≤ S.H := by
  have hc : S.c ≤ 13 / 21 := by unfold c; linarith only [hz, hd]
  have hh := h.earlyFloor (by linarith only [hc])
  refine le_trans ?_ hh
  have hn := h.np
  have he := h.cp
  rw [H₀, le_div_iff₀ (by positivity)]
  unfold n
  linarith only [pow_le_pow_left₀ h.zp.le hz 2, pow_le_pow_left₀ he.le hc 2, hz, hc]

theorem firstThin (hz : S.z ≤ 1 / 3) (hd : S.D ≤ 2 / 7) :
    3 * S.m * (1 + S.D) ≤ 4 * S.D * (53 / 100) * (4 - 53 / 100) := by
  have hh := h.distance
  unfold n at hh
  have hm : 15 * S.m ≤ 28 * S.D := by
    linarith only [hh, mul_le_mul_of_nonneg_left hz h.dp.le, mul_le_mul_of_nonneg_right hd h.mp.le]
  linarith only [hm, mul_le_mul_of_nonneg_left hd h.mp.le, h.dp]

theorem secondThin (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) (ha : 2 / 7 ≤ S.D) :
    3 * (1 + S.D) ≤ 4 * S.D * (4 - M S) ∧
    3 * (1 + S.D * (S.z + M S)) ≤ 4 * S.D * (4 - M S) := by
  have hp := h.mp.trans (h.boundM hd)
  have hs := h.mtM hd
  have hn : S.n ≤ 4 / 3 := by unfold n; linarith only [hz]
  have hu := h.sumM hd
  have hl : 2 * S.n ≤ 5 * M S := by
    linarith only [hu, mul_le_mul_of_nonneg_right ha (add_pos h.np hp).le]
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hs).le
  have h₂ := mul_nonneg (sub_nonneg.mpr hn) hp.le
  have h₆ : 3 * (S.n + 2 * M S) ≤ 4 * M S * (4 - M S) := by
    linarith only [h₁, h₂, hl, hp]
  have h₇ : 3 * (S.n + M S + M S * (S.z + M S)) ≤ 4 * M S * (4 - M S) := by
    unfold n at h₁ h₂ hl ⊢
    linarith only [h₁, h₂, hl, hp]
  have hh := add_pos h.np hp
  constructor
  · apply le_of_mul_le_mul_right _ hh
    linarith only [h₆, hu, congrArg (fun a => a * M S) hu]
  · apply le_of_mul_le_mul_right _ hh
    linarith only [h₇, hu, congrArg (fun a => a * M S) hu, congrArg (fun a => a * S.z) hu]

theorem raiseH {t : ℝ} (ht : 0 < t) (hu : t ≤ S.H) (hd : S.D < 1)
    (ha : 3 * S.m * (1 + S.D) ≤ 4 * S.D * t * (4 - t))
    (hb : 3 * S.m * (1 + S.D * (S.z + t)) ≤ 4 * S.D * t * (4 - t)) :
    3 * S.m * (1 + S.D) ≤ 4 * S.D * S.H * (4 - S.H) ∧
      3 * S.m * (1 + S.D * (S.z + S.H)) ≤ 4 * S.D * S.H * (4 - S.H) := by
  have h₁ : 0 < 4 - S.H - t := by linarith only [h.ht, hu]
  have h₂ : S.D * S.H * t < 1 :=
    (mul_lt_of_lt_one_right (mul_pos h.dp h.hp) (hu.trans_lt h.ht)).trans
      ((mul_lt_of_lt_one_right h.dp h.ht).trans hd)
  have h₃ : 0 < (4 - S.H - t) * (1 + S.D * S.z) - S.D * S.H * t := by
    linarith only [h₂, h.ht, hu, mul_pos h₁ (mul_pos h.dp h.zp)]
  have h₄ := mul_nonneg (sub_nonneg.mpr hu) h.dp.le
  constructor
  · linarith only [ha, mul_nonneg h₄ h₁.le]
  · apply le_of_mul_le_mul_left _ (add_pos zero_lt_one (mul_pos h.dp (add_pos h.zp ht)))
    have hh := add_pos zero_lt_one (mul_pos h.dp (add_pos h.zp h.hp))
    linarith only [mul_le_mul_of_nonneg_right hb hh.le, mul_nonneg h₄ h₃.le]

end Scene.Valid

end
end SPR.N8.Envelope
