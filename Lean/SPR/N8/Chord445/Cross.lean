import SPR.N8.Chord445.Gap

/-!
# Eliminate the intermediate late pole without estimating its position
-/

namespace SPR.N8.Chord445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (L : End B)

theorem crossing (C : Reading) :
    (C.P.l-C.P.r)*(C.P.z-C.P.a) ≤ (C.P.l-C.P.a)*(C.P.z-C.P.τ) := by
  have h₁ := C.zy.trans (C.P.hj.trans C.P.jl)
  have h₂ := C.P.aw.trans C.P.wl
  linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr C.P.ra),
    mul_pos (sub_pos.mpr h₂) (sub_pos.mpr C.P.head)]

theorem value (C : Reading) :
    (C.P.a-C.P.r)*(C.P.s-C.P.a)*(C.P.h-C.P.a)*(C.P.l-C.P.a)*C.data.E C.P.a =
      (C.P.x-C.P.a)^2*(C.P.z-C.P.a)^2*(C.P.a-C.P.τ)^2*C.L.val C.P.a := by
  have he := C.data.eq C.P.a
  rw [C.P.firstEq,sub_self] at he
  unfold Basis.S Basis.X at he
  linear_combination -he

include H L

theorem transfer :
    (B.P.a-B.P.r)*(B.P.s-B.P.a)*(B.P.w-B.P.τ)*(B.P.l-B.P.r)*(B.P.j-B.P.r) ≤
      (B.P.x-B.P.a)^2*(B.P.a-B.P.τ)*B.L.val B.P.a := by
  have hr := sub_pos.mpr B.P.ra
  have hs := sub_pos.mpr (B.P.ab.trans B.P.bs)
  have ht := sub_pos.mpr (B.P.head.trans B.P.ra)
  have hw := sub_pos.mpr (B.P.head.trans (B.P.ra.trans B.P.aw))
  have hy := sub_pos.mpr (B.P.ab.trans (B.P.bs.trans B.sy))
  have hl := sub_pos.mpr (B.P.aw.trans B.P.wl)
  have hj := sub_pos.mpr (B.P.ra.trans (B.P.aw.trans B.P.wj))
  have hh := sub_pos.mpr (B.P.aw.trans B.P.wh)
  have hz := sub_pos.mpr (B.P.head.trans (B.P.ra.trans (B.P.ab.trans (B.P.bs.trans B.sy))))
  have h₁ := mul_le_mul (sub_le_sub_right B.zy.le B.P.a) (crossing B)
    (mul_pos (sub_pos.mpr (B.P.ra.trans (B.P.aw.trans B.P.wl))) hy).le hh.le
  have h₂ := mul_le_mul h₁ (sub_le_sub_left B.P.head.le B.P.j) hj.le
    (mul_pos hh (mul_pos hl hz)).le
  have h₃ := mul_le_mul_of_nonneg_left (gap H L) (mul_pos (mul_pos (mul_pos hr hs) hh) hl).le
  rw [value] at h₃
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hy) ht)
  linear_combination h₃ + (B.P.a-B.P.r)*(B.P.s-B.P.a)*(B.P.a-B.P.τ)*(B.P.w-B.P.τ)*h₂

end
end SPR.N8.Chord445
