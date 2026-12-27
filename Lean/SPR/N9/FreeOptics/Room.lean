import SPR.N9.FreeOptics.Even

/-!
# The upper gap at n follows by a strict secant with slope less than one
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeOptics

theorem gap_kq : C.evenGap < C.q - C.k := by
  have h := C.evenRoom_pos
  unfold evenRoom at h
  linarith only [h,C.kY,C.γn,C.nq]

theorem gap_n :
    C.evenGap * rate C.z C.i C.q C.n < (C.n - C.k - C.evenGap) * (C.q - C.k) := by
  refine room_move C.zi C.iγ C.γn C.nq C.evenGap_pos C.gap_kq ?_
  have ht := sub_pos.mpr C.iγ
  have hz := sub_pos.mpr (C.zv.trans C.vγ)
  have hα := sub_pos.mpr (C.αz.trans (C.zv.trans C.vγ))
  have hδ := sub_pos.mpr C.iδ
  have hq := sub_pos.mpr C.iq
  have h₁ : C.evenGap * ((C.γ - C.α) * (C.γ - C.i) / (C.γ - C.α + (C.δ - C.i))) ≤
      C.evenRoom * (C.δ - C.Y) := by
    rw [← mul_div_assoc,div_le_iff₀ (add_pos hα hδ)]
    exact C.room_prefix
  have h₂ : rate C.z C.i C.q C.γ <
      (C.γ - C.α) * (C.γ - C.i) / (C.γ - C.α + (C.δ - C.i)) := by
    have he := div_lt_div_of_pos_left (mul_pos hz ht) (add_pos hz hδ)
      (add_lt_add_right (sub_lt_sub_right C.δq C.i) (C.γ - C.z))
    refine he.trans ?_
    rw [div_lt_div_iff₀ (add_pos hz hδ) (add_pos hα hδ)]
    linarith only [mul_pos (mul_pos ht hδ) (sub_pos.mpr C.αz)]
  have h₃ := mul_lt_mul_of_pos_left h₂ C.evenGap_pos
  refine (h₃.trans_le h₁).le.trans ?_
  have hy := C.Yγ.trans (C.γn.trans (C.nN.trans C.Nδ))
  have h₄ : C.evenRoom < C.γ - C.k - C.evenGap := sub_lt_sub_right (sub_lt_sub_left C.kY _) _
  exact mul_le_mul h₄.le (sub_le_sub C.δq.le C.kY.le) (sub_pos.mpr hy).le
    (C.evenRoom_pos.trans h₄).le

theorem gap_bound :
    C.evenGap * ((C.n - C.i) * (C.n - C.z)) <
    (C.n - C.k - C.evenGap) * (C.q - C.k) * (C.q - C.z + (C.n - C.i)) := by
  have h := C.gap_n
  have hh := add_pos (sub_pos.mpr (C.zv.trans C.vn)) (sub_pos.mpr C.iq)
  rw [rate,← mul_div_assoc,div_lt_iff₀ hh] at h
  linarith only [h]


end SPR.N9.FreePin.Layout
end
