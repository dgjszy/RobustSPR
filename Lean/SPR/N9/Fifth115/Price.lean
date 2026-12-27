import SPR.N9.Fifth115.Interpolation

/-!
# Separate two positive contributions without dropping the root displacement
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

namespace Fifth
variable {D} (F : D.Fifth)

theorem front_pos : 0 < F.frontScale :=
  mul_pos (div_pos (mul_pos (mul_pos (sub_pos.mpr (D.rs'.trans F.sv))
    (sub_pos.mpr F.sv)) (sub_pos.mpr (D.ατ.trans F.tv)))
    (mul_pos (mul_pos (sub_pos.mpr F.cv) (sub_pos.mpr (F.e0.trans F.vp)))
      (sub_pos.mpr F.ξv)))
    (div_pos (sub_pos.mpr (F.iu.trans F.uv)) (mul_pos F.θp (sub_pos.mpr F.uv)))

theorem tail_pos : 0 < F.frontTail F.v := mul_pos
  (div_pos (sub_pos.mpr (F.vj.trans (D.jδ.trans D.δl))) (sub_pos.mpr F.vj))
  (div_pos (sub_pos.mpr (F.vN.trans F.nN)) (sub_pos.mpr F.vN))

theorem vh : F.v < D.h := F.vx.trans (D.xβ.trans D.βh)
theorem vb : F.v < D.β := F.vx.trans D.xβ

def fifth := F.frontScale*(D.h-F.v)*(D.k-D.τ)*F.frontTail F.v
def sixth (t : ℝ) :=
  (F.v-D.τ)*(D.orderCost t*((D.β-D.i)/(D.β-F.v))*((D.h-D.β)*D.bundle t))

theorem quote_first :
    (D.x-F.v)*F.fifth <
      (D.x-D.τ)*(F.frontScale*(D.h-F.v)*(D.k-F.v)*F.frontTail F.v) := by
  have he : (D.x-F.v)*(D.k-D.τ) < (D.x-D.τ)*(D.k-F.v) := by
    linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr (D.xβ.trans D.βk))]
  have hp := mul_pos (mul_pos F.front_pos (sub_pos.mpr F.vh)) F.tail_pos
  unfold fifth
  convert mul_lt_mul_of_pos_left he hp using 1 <;> ring

theorem high_ratio :
    (D.x-F.v)*((D.β-D.i)/(D.β-F.v)) < D.x-D.i := by
  rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr F.vb)]
  linarith only [mul_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr D.xβ)]

end Fifth

end
end SPR.N9.Twelve.Frame
