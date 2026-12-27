import SPR.N9.Room115.Cancel

/-!
# Remove the leading price, last roots and two premium ratios together
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Width115
variable {D : Frame} (F : D.Fifth)

def plain := F.head*((F.v-D.i)/(F.v-F.u))*(D.h-F.v)*(F.u+F.lost-D.τ)

def reduced :=
  (F.v-D.τ)*(F.base*(D.h-D.β)*F.point)*((D.β-D.τ)/(D.k-D.τ))

theorem strip_step : D.premium D.τ*D.back D.τ < F.strip := by
  have hu : D.back D.τ < D.back F.v := by
    rw [back,back,div_lt_div_iff₀ (sub_pos.mpr D.τν) (sub_pos.mpr (F.vx.trans D.xν'))]
    linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr (D.νδ.trans D.δn))]
  exact mul_lt_mul F.prem_step hu.le
    (div_pos (sub_pos.mpr D.τn) (sub_pos.mpr D.τν))
    (div_pos (sub_pos.mpr (F.vj.trans (D.jδ.trans D.δl))) (sub_pos.mpr F.vj)).le

theorem strip_plain : F.reduced*D.bundle D.τ < F.erased := by
  have hp := mul_pos (sub_pos.mpr F.tv)
    (mul_pos (mul_pos F.base_pos (sub_pos.mpr D.βh)) F.point_pos)
  have he := mul_lt_mul_of_pos_left F.strip_step hp
  have hk := sub_pos.mpr D.τk
  have hb := sub_pos.mpr D.τβ
  unfold reduced bundle risk erased
  convert he using 1 <;> field_simp

theorem plain_price (b : F.Budget) : F.plain*D.bundle D.τ < F.fifth := by
  have he : F.plain = F.frontScale*(D.h-F.v)*(F.θ*(F.u+F.lost-D.τ)) := by
    have h := F.θp
    have hh := sub_pos.mpr F.uv
    unfold plain frontScale
    field_simp
  rw [he,mul_assoc]
  exact (mul_lt_mul_of_pos_left (F.bundle_bound b)
    (mul_pos F.front_pos (sub_pos.mpr F.vh))).trans_eq (by unfold fifth; ring)

/-- Neither d,x nor θ,N,n,l,j occur in the bound. -/
theorem main (h : D.Live) (b : F.Budget) :
    F.plain + F.reduced < D.initial*(D.h-D.τ) := by
  apply (mul_lt_mul_iff_left₀ D.bundle_pos).mp
  rw [add_mul]
  exact (add_lt_add (F.plain_price b) F.strip_plain).trans (F.needed h)

end
end SPR.N9.Twelve.Frame.Fifth
