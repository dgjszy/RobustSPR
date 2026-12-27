import SPR.N9.Fifth115.Late

/-!
# Uniform two-term lower bound free of the weak root and the sixth position
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Fifth115
variable {D : Frame} (F : D.Fifth)

def erased := (F.v-D.τ)*(F.base*(D.h-D.β)*F.strip*F.point)

theorem erase_cost :
    (D.x-F.v)*F.erased < (F.v-D.τ)*
      (D.orderCost D.x*(D.x-D.i)*((D.h-D.x)*D.bundle D.x)) := by
  have hh := mul_lt_mul F.base_lt (sub_le_sub_left D.xβ.le D.h)
    (sub_pos.mpr D.βh) D.x_cost.le
  have hn := mul_pos F.base_pos (sub_pos.mpr D.βh)
  have hk := mul_lt_mul hh F.strip_lt.le F.strip_pos (hn.trans hh).le
  have hr := mul_lt_mul hk F.optimum_bound (mul_pos (sub_pos.mpr F.vx) F.point_pos)
    ((mul_pos hn F.strip_pos).trans hk).le
  unfold erased bundle
  convert mul_lt_mul_of_pos_left hr (sub_pos.mpr F.tv) using 1 <;> ring

theorem needed (h : D.Live) :
    F.fifth + F.erased < D.initial*(D.h-D.τ)*D.bundle D.τ := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr F.vx).le
  rw [F.interpolate h,mul_add]
  exact add_lt_add F.quote_first F.erase_cost

end
end SPR.N9.Twelve.Frame.Fifth
