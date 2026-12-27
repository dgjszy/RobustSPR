import SPR.N8.Cap445.SmallProduct

/-!
# Shifting the pole when the symmetric product exceeds one
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {z s t l : ℝ} {a c e : ℕ}

theorem middle_rep (hs : 0 ≤ s) (ht : 1 < t) (hn : t < 9) (hb : t ≤ s ^ 2)
    (ha : 0 < (a : ℝ)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      Represents (middle.data (a : ℝ) u v) s t 0 (a / (a + (t - 1))) := by
  let y := Real.sqrt t
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have he : y ^ 2 = t := Real.sq_sqrt (by linarith)
  have h₁ : 1 < y := by nlinarith only [he, ht, hy]
  have h₂ : y < 3 := by nlinarith only [he, hn]
  have h₃ : y ≤ s := by nlinarith only [he, hb, hs]
  let v := (y - 1) / (3 - y)
  have hv : 0 < v := div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  have hv' : y * (1 + v) = 1 + 3 * v := by
    linarith only [show v * (3 - y) = y - 1 from div_mul_cancel₀ _ (sub_ne_zero.mpr h₂.ne')]
  have ht' : (1 + 3 * v) ^ 2 = t * (1 + v) ^ 2 := by rw [← hv', mul_pow, he]
  have hp := sub_pos.mpr ht
  refine ⟨s - y, v, sub_nonneg.mpr h₃, hv.le, ?_⟩
  simp only [data]
  refine ⟨by positivity, ?_, ?_, ht', by ring, ?_⟩
  · rw [ht', show a * (1 + v) ^ 2 + (t * (1 + v) ^ 2 - (1 + v) ^ 2) =
      ((a : ℝ) + (t - 1)) * (1 + v) ^ 2 by ring]
    positivity
  · rw [← hv']
    ring
  · rw [ht', show a * (1 + v) ^ 2 + (t * (1 + v) ^ 2 - (1 + v) ^ 2) =
      ((a : ℝ) + (t - 1)) * (1 + v) ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem high_rep (ht : 9 ≤ t) (hb : t ≤ 7 + 2 * s / 3)
    (ha : 0 < (a : ℝ)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      Represents (high.data (a : ℝ) u v) s t 0 (a / (a + (t - 1))) := by
  have hp : 0 < (a : ℝ) + (t - 1) := add_pos ha (by linarith only [ht])
  refine ⟨s - 3 - 3 * (t - 9) / 2, t - 9, by linarith only [hb], sub_nonneg.mpr ht, ?_⟩
  simp only [data, add_sub_cancel]
  refine ⟨by norm_num, ?_, by ring, by ring, by ring, ?_⟩
  · linarith only [hp]
  · exact (div_mul_cancel₀ _ hp.ne').symm

theorem main_shift (h : Box z s t 0 l) (ha : (a, c, e) ∈ simple)
    (hp : 0 < (a : ℝ)) (he : 0 < (e : ℝ))
    (hb : t ≤ 7 + 2 * s / 3) (hl : 1 < t → l ≤ a / (a + (t - 1))) :
    shifted z s t l ≤ (c : ℝ) / e := by
  rcases lt_or_ge s 1 with hs | hs
  · exact near_bound h ha he hs
  rcases le_or_gt t 1 with ht | ht
  · exact long_bound h ha he hs ht
  have hd := add_pos hp (sub_pos.mpr ht)
  have hm := div_pos hp hd
  have hq : a / ((a : ℝ) + (t - 1)) ≤ 1 := (div_le_one hd).mpr (by linarith only [ht])
  apply le_trans (h.simple_mono rfl le_rfl (hl ht) hq)
  apply shifted_le _ he h.zp h.z1 h.sp h.tp hm.le hq
  rcases lt_or_ge t 9 with hn | hn
  · obtain ⟨u, v, hu, hv, hd'⟩ := middle_rep h.sp ht hn h.ts hp
    exact use_chart (basic ha (by decide : middle ∈ shiftedRows)) hu hv h.zp h.z1 hd'
  · obtain ⟨u, v, hu, hv, hd'⟩ := high_rep hn hb hp
    exact use_chart (basic ha (by decide : high ∈ shiftedRows)) hu hv h.zp h.z1 hd'

end
end SPR.N8.Cap445
