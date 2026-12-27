import SPR.N9.TwelveSingle.Limit

/-!
# The unrelaxed price with the two late factors
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

variable {hs : C.row = 6} {L : Twin.Pair}

/-- Bounds the radius in the original scale, without normalizing w−τ to one. -/
theorem sharp (hu : C.Upper hs L) :
    C.earlyRatio*(C.s-C.τ)*(C.h-C.τ)*(C.l-C.τ)*(C.w-C.τ) <
      L.val C.τ*(C.b-C.τ)^2 := by
  have he := C.radius_gt hu
  have ha := sub_pos.mpr C.τa
  have hm := sub_pos.mpr C.τm'
  have hw := sub_pos.mpr C.τw
  have hπ := C.wξ.trans C.ξπ
  have h₂ := mul_le_mul (sub_le_sub_right C.aρ.le C.τ)
    (sub_le_sub_right hπ.le C.τ) hw.le (ha.trans_le (sub_le_sub_right C.aρ.le _)).le
  have h₃ := mul_le_mul h₂ (sub_le_sub_right (C.mγ hs).le C.τ)
    hm.le ((mul_pos ha hw).le.trans h₂)
  have h₄ := mul_le_mul h₃ (sub_le_sub_right ((C.mγ hs).trans C.γδ).le C.τ)
    hm.le ((mul_pos (mul_pos ha hw) hm).le.trans h₃)
  replace he := (mul_le_mul_of_nonneg_left h₄ C.light.le).trans_lt he
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hm).le
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos ha).le
  change (C.r-C.τ)*(C.s-C.τ)*(C.h-C.τ)*(C.l-C.τ)*_ < _ at he
  unfold earlyRatio
  convert he using 1 <;> field_simp

end
end SPR.N9.Pole44.Chart
