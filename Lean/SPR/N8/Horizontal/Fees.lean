import SPR.N8.Horizontal.Projection
import SPR.N8.Horizontal.Gain
import SPR.N8.Horizontal.Readings

/-!
# Keeping the fourth even root in a second price inequality
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Projection

variable {A : Layout} {F : Frame} (p : Projection A F)

include p

theorem fraction : F.s / F.f = (A.w - A.d) / (A.w - A.c) := by
  have h₁ := F.sp
  have h₂ := sub_pos.mpr A.dw
  have h₃ := sub_pos.mpr A.cw
  rw [← p.w,chi]
  field_simp

theorem first_fee :
    (1 - F.A) * (1 - F.B) * A.first < F.price * (A.w - A.c) := by
  have hu : F.u*F.k/F.s = mid A.c A.d A.u := by
    rw [div_eq_iff F.sp.ne',mid]; linarith only [p.u]
  have hv : F.v*F.k/F.s = mid A.c A.d A.v := by
    rw [div_eq_iff F.sp.ne',mid]; linarith only [p.v]
  have hc : 0 < (1-F.A)*(1-F.B) :=
    mul_pos (sub_pos.mpr F.At) (sub_pos.mpr F.Bt)
  have ha := sub_pos.mpr A.ac
  have hb := sub_pos.mpr A.bc
  have hw := sub_pos.mpr A.cw
  have hm := sub_pos.mpr A.cu
  have hn := sub_pos.mpr A.cv
  have hd := sub_pos.mpr A.ud
  have he := sub_pos.mpr A.vd
  calc
    _ < (1-F.A)*(1-F.B)*((A.c-A.a)*(A.c-A.b)*(A.w-A.c)/((A.u-A.c)*(A.v-A.c))) := by
      apply mul_lt_mul_of_pos_left _ hc
      have := sub_pos.mpr A.αc
      unfold Layout.first
      field_simp
      linarith only [A.αb]
    _ = _ := by
      rw [Frame.price,hu,hv,← p.a,← p.b,chi_first A.ac A.cd,
        chi_first A.bc A.cd,mid_eq,mid_eq]
      have := sub_pos.mpr (A.ac.trans A.cd)
      have := sub_pos.mpr (A.bc.trans A.cd)
      field_simp
      ring

theorem fee (h : (Real.sqrt (A.y - A.c) + Real.sqrt (A.y - A.d)) ^ 2 < A.first) :
    (1 - F.A) * (1 - F.B) * (1 + 3 * (F.s / F.f)) < F.price := by
  have hc := sub_pos.mpr A.cw
  have hu := sub_pos.mpr A.cy
  have hv := sub_pos.mpr A.dy
  have ht := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (sub_le_sub_left A.cd.le A.y))
    (Real.sqrt_nonneg (A.y-A.d))
  rw [← pow_two,Real.sq_sqrt hv.le] at ht
  have he : (1+3*(F.s/F.f))*(A.w-A.c) < A.first := by
    rw [p.fraction]
    rw [add_sq,Real.sq_sqrt hu.le,Real.sq_sqrt hv.le] at h
    field_simp
    linarith only [h,ht,A.wy]
  apply lt_of_mul_lt_mul_right _ hc.le
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left he
    (mul_pos (sub_pos.mpr F.At) (sub_pos.mpr F.Bt))).trans p.first_fee

theorem fee' (h : A.δ - A.c < A.first) :
    (1 - F.A) * (1 - F.B) * (1 - F.s / F.f) < F.price * (1 - 1 / F.R) := by
  have hd := sub_pos.mpr (A.dw.trans A.wδ)
  have hc := sub_pos.mpr A.cw
  have he : (1-F.s/F.f)*(A.w-A.c) = (A.δ-A.c)*(1-1/F.R) := by
    have := sub_pos.mpr (A.cw.trans A.wδ)
    rw [p.fraction,← p.δ,chi]
    field_simp
    ring
  have hp := mul_pos (sub_pos.mpr F.At) (sub_pos.mpr F.Bt)
  have ht := (mul_lt_mul_of_pos_left h hp).trans p.first_fee
  have hb := sub_pos.mpr ((div_lt_one F.RP).mpr F.ltR)
  apply lt_of_mul_lt_mul_right _ hc.le
  rw [mul_assoc _ (1-_/_),he]
  linarith only [mul_lt_mul_of_pos_right ht hb]

end Projection

end
end SPR.N8.Horizontal
