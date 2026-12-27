import SPR.N8.Vertical.Full

/-!
# Cancellation in the exact mass identities
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

theorem np : 0 < F.C.N := mul_pos F.sp F.C.gp

theorem U_pos : 0 < F.U := div_pos (mul_pos F.toFrame.up F.kp) F.sp

theorem ao : F.A < F.O := F.ai.trans F.io
theorem bo : F.B < F.O := F.ba.trans F.ao

theorem limit : F.τ * F.Λ < 1 := by
  apply lt_of_mul_lt_mul_right _ (mul_pos F.OP F.hp).le
  rw [one_mul,show F.τ*F.Λ*(F.O*F.h) = F.τ*(F.Λ*F.O)*F.h by ring,F.tight]
  exact mul_lt_mul F.hard F.nh.le F.np F.OP.le

theorem tt : F.τ < 1 := (lt_mul_of_one_lt_right F.tp F.rich).trans F.limit

theorem sj : F.s < F.J := F.level.trans_lt (mul_lt_of_lt_one_right F.jp F.tt)

theorem low : F.O * F.m < F.A * F.B * F.f := by
  rw [F.ratio]
  exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left F.OP F.rich) F.mp

theorem mid : F.O * F.m < F.A * F.B :=
  F.low.trans (mul_lt_of_lt_one_right (mul_pos F.AP F.bp) F.ft)

theorem mb : F.m < F.B :=
  lt_of_mul_lt_mul_left (F.mid.trans (mul_lt_mul_of_pos_right F.ao F.bp)) F.OP.le

theorem mt : F.m < 1 := F.mb.trans F.Bt

theorem mi : F.m < F.I := F.mb.trans (F.ba.trans F.ai)

theorem ti : F.τ * F.I < F.A := by
  have hp := one_lt_div F.bp |>.mpr F.bp'
  have he := (lt_mul_of_one_lt_right (mul_pos F.tp (div_pos F.IP F.AP)) hp).trans
    ((mul_assoc _ _ _).trans_lt F.limit)
  rwa [← mul_div_assoc,div_lt_one F.AP] at he

def bound := 2+2*F.w^2+F.k*(1+F.a*F.η)

theorem bound_pos : 0 < F.bound := by
  have := F.kp
  have := F.ap
  have := F.ep
  unfold bound
  positivity

end Full

end
end SPR.N8.Vertical
