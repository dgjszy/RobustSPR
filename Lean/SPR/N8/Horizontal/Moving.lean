import SPR.N8.Horizontal.Right
import SPR.N8.Horizontal.Bend

/-!
# The optimized reading and the strict bound k < 3
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem move {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    (1 - μ) * (1 - F.f) * F.minimum μ < (1 - F.f * μ) ^ 2 * (1 - F.w * μ) ^ 2 := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr F.rt.le)
  have hb := mul_lt_mul_of_pos_left (F.lower hm ht) (sub_pos.mpr F.ft)
  linarith only [hb,mul_le_mul_of_nonneg_left (F.bend hm ht) (sq_nonneg (1-F.f*μ))]

theorem moving : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ 1 / (2 - F.w) ≤ μ ∧
    F.minimum μ < 4 * μ * (1 - F.w * μ) ^ 2 := by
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

theorem kt : F.k < 3 := by
  obtain ⟨μ,hm,ht,hl,h⟩ := F.moving
  have hw : 0 < 2-F.w := by linarith only [F.wt]
  have hw' : F.w ≤ μ :=
    ((le_div_iff₀ hw).mpr (by linarith only [sq_nonneg (1-F.w)])).trans hl
  have hb : F.J ≤ F.w*μ := (mul_le_of_le_one_left (sq_nonneg _) F.et.le).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hw' F.wp.le)
  have he := cut_pos F.wp F.wt ht.le
  have hi : (1-F.w*μ)^2 ≤ (1-F.J)*(1-F.J*μ) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left hb _) (sub_le_sub_left
      ((mul_le_of_le_one_right F.jp.le ht.le).trans hb) _) he.le (sub_nonneg.mpr F.jt.le)
  have hk := F.kp
  have hg := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1+F.k*μ by positivity)
  have hh := le_mul_of_one_le_right (lt_of_lt_of_le
    (mul_pos (sq_pos_of_pos he) (by positivity)) hg).le
    (show 1 ≤ 1+F.a*F.k from le_add_of_nonneg_right (mul_pos F.ap F.kp).le)
  have hu := lt_of_mul_lt_mul_left ((hg.trans hh).trans_lt
    (h.trans_eq (mul_comm _ _))) (sq_nonneg _)
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [hu,ht]

end Scale

end
end SPR.N8.Horizontal
