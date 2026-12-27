import SPR.N8.Vertical.Right

/-!
# The optimized reading after retaining τ
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

namespace Full

variable (F : Full)

theorem move {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    (1 - μ) * (1 - F.f) * F.minimum μ < (1 - F.f * μ) ^ 2 * (1 - F.w * μ) ^ 2 * F.rebate₀ μ := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr F.rt.le)
  have hb := mul_lt_mul_of_pos_left (F.lower hm ht) (sub_pos.mpr F.ft)
  linarith only [hb,mul_le_mul_of_nonneg_left (F.bend hm ht)
    (mul_nonneg (sq_nonneg (1-F.f*μ)) (F.cash hm ht.le).le)]

theorem moving : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ 1 / (2 - F.w) ≤ μ ∧
    F.minimum μ < 4 * μ * (1 - F.w * μ) ^ 2 * F.rebate₀ μ := by
  have hf : 1 < 2-F.f := by linarith only [F.ft]
  have hp := zero_lt_one.trans hf
  have ht := (div_lt_one hp).mpr hf
  have hm := one_div_pos.mpr hp
  refine ⟨_,hm,ht,one_div_le_one_div_of_le hp (sub_le_sub_left F.wf.le _),?_⟩
  have h := F.move hm.le ht
  have he : 1-1/(2-F.f) = (1-F.f)/(2-F.f) := by field_simp; ring
  have hh : 1-F.f*(1/(2-F.f)) = 2*((1-F.f)/(2-F.f)) := by field_simp; ring
  rw [he,hh] at h
  have := sub_pos.mpr F.ft
  field_simp at h ⊢
  linarith only [h]

end Full

end
end SPR.N8.Vertical

