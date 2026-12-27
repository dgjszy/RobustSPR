import SPR.N9.Fifth115.Price

/-!
# Same two payments on the right of every one-ended chart
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

theorem x_bundle : 0 < D.bundle D.x :=
  mul_pos (mul_pos
    (div_pos (sub_pos.mpr (D.xj'.trans (D.jδ.trans D.δl))) (sub_pos.mpr D.xj'))
    (div_pos (sub_pos.mpr (D.xν'.trans (D.νδ.trans D.δn))) (sub_pos.mpr D.xν')))
    (div_pos (sub_pos.mpr (D.xβ.trans D.βk)) (sub_pos.mpr D.xβ))

namespace Fifth
variable {D} (F : D.Fifth)

theorem quote_last :
    (D.x-F.v)*F.sixth D.x < (F.v-D.τ)*
      (D.orderCost D.x*(D.x-D.i)*((D.h-D.x)*D.bundle D.x)) := by
  have hc := mul_pos (mul_pos (sub_pos.mpr F.tv) D.x_cost) D.x_bundle
  have hv := mul_lt_mul F.high_ratio (sub_le_sub_left D.xβ.le D.h) (sub_pos.mpr D.βh)
    (sub_pos.mpr ((F.iu.trans F.uv).trans F.vx)).le
  unfold sixth
  convert mul_lt_mul_of_pos_left hv hc using 1 <;> ring

theorem both (h : D.Live) :
    F.fifth + F.sixth D.x < D.initial*(D.h-D.τ)*D.bundle D.τ := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr F.vx).le
  rw [F.interpolate h,mul_add]
  exact add_lt_add F.quote_first F.quote_last
end Fifth

end
end SPR.N9.Twelve.Frame
