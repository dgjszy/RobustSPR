import SPR.N8.Envelope.Thin

/-!
# Control the common enlargement in the very short range
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

theorem thinPair (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) :
    3 * S.m * (1 + S.D) ≤ 4 * S.D * S.H * (4 - S.H) ∧
    3 * S.m * (1 + S.D * (S.z + S.H)) ≤ 4 * S.D * S.H * (4 - S.H) := by
  rcases le_total S.D (2 / 7) with ha|ha
  · have hf := h.firstThin hz ha
    apply h.raiseH (by norm_num) (h.thinFloor hz ha) (h.ds hd) hf
    refine le_trans ?_ hf
    have ht : S.D * (S.z + 53 / 100) ≤ S.D :=
      mul_le_of_le_one_right h.dp.le (by linarith only [hz])
    exact mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by have hm := h.mp; positivity)
  · obtain ⟨ha, hb⟩ := h.secondThin hz hd ha
    apply h.raiseH h.mp h.mh.le (h.ds hd)
    · have hp := sub_pos.mpr (h.boundM hd)
      linarith only [mul_le_mul_of_nonneg_left ha h.mp.le, mul_pos (mul_pos h.dp h.mp) hp]
    · have hp := sub_pos.mpr (h.boundM hd)
      linarith only [mul_le_mul_of_nonneg_left hb h.mp.le, mul_pos (mul_pos h.dp h.mp) hp,
        mul_pos (mul_pos h.dp (sq_pos_of_pos h.mp)) hp]

theorem thinGain (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) :
    ∃ b : ℝ, 0 < b ∧ S.δ * b ≤ S.n * S.bx ∧ 3 * S.m ≤ 4 * S.D * S.H * (4 - S.H) * b := by
  have hp := h.dp
  have hn := h.np
  have hh := h.hp
  have ht := h.zp
  obtain ⟨h₁, h₂⟩ := h.thinPair hz hd
  rcases h.ratioCases with he | he
  · refine ⟨1 / (1 + S.D), by positivity, le_trans ?_ he.le, ?_⟩
    · rw [mul_one_div, div_le_iff₀ (by positivity), δ]
      linarith only [mul_pos hp (sub_pos.mpr h.no)]
    · rw [mul_one_div, le_div_iff₀ (by positivity)]
      assumption
  · refine ⟨1 / (1 + S.D * (S.z + S.H)), by positivity, ?_, ?_⟩
    · rw [mul_one_div]
      exact he.le
    · rw [mul_one_div, le_div_iff₀ (by positivity)]
      assumption

theorem compensation (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) :
    (4 - S.H) * (S.z - S.D) ^ 2 ≤ 3 * (1 - S.c ^ 2) * S.δ * (S.c + S.m) := by
  have hp := h.tiny hd
  have hc : S.c ≤ 5 / 6 := by unfold c; linarith only [hz, hp]
  have he : (S.z - S.D) ^ 2 ≤ 1 / 4 := by
    have ht : 0 ≤ 1 / 2 - (S.z - S.D) := by linarith only [hz, h.dp]
    have hu : 0 ≤ 1 / 2 + (S.z - S.D) := by linarith only [hp, h.zp]
    linarith only [mul_nonneg ht hu]
  have ha : (S.z - S.D) ^ 2 ≤ S.c ^ 2 := by
    unfold c
    linarith only [mul_pos h.zp h.dp]
  have h₁ := pow_le_pow_left₀ h.cp.le hc 2
  have h₂ : 0 < 1 - S.c ^ 2 := by linarith only [h₁]
  have h₃ := mul_pos (mul_pos h₂ h.δp) h.mp
  have h₄ := mul_nonneg h.hp.le (sq_nonneg (S.z - S.D))
  suffices hv : 4 * (S.z - S.D) ^ 2 ≤ 3 * (1 - S.c ^ 2) * S.δ * S.c by linarith only [h₃, h₄, hv]
  rw [dc S]
  have hc' := h.cp
  rcases le_total S.c (1 / 2) with ht|ht
  · have hu : 4 * S.c ≤ 3 * (1 - S.c ^ 2) := by
      linarith only [ht, pow_le_pow_left₀ hc'.le ht 2]
    linarith only [ha, mul_le_mul_of_nonneg_right hu hc'.le, mul_pos h₂ (sq_pos_of_pos hc')]
  rcases le_total S.c (7 / 10) with hu|hu
  · have hv : (3:ℝ) / 4 ≤ (1 + S.c) * S.c := by
      linarith only [ht, pow_le_pow_left₀ (by norm_num) ht 2]
    have hw : (1:ℝ) / 2 ≤ 1 - S.c ^ 2 := by linarith only [pow_le_pow_left₀ hc'.le hu 2]
    linarith only [he, mul_le_mul hw hv (by norm_num) h₂.le]
  · have hv : (119:ℝ) / 100 ≤ (1 + S.c) * S.c := by
      linarith only [hu, pow_le_pow_left₀ (by norm_num) hu 2]
    have hw : (11:ℝ) / 36 ≤ 1 - S.c ^ 2 := by linarith only [h₁]
    linarith only [he, mul_le_mul hw hv (by norm_num) h₂.le]

end Scene.Valid

end
end SPR.N8.Envelope
