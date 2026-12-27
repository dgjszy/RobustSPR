import SPR.N9.Span45.Lower

/-!
# Two substitutions in the inverse-distance coordinate
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Probe
variable {L} {t : ℝ} (I : L.Probe t)
include I

theorem qp : 0 < L.right t := L.rplus I.vt

theorem move_left {z : ℝ} (hz : z < L.v) :
    (t-z)*L.right t = (L.v-z)*(L.right t + L.left z) := by
  have h₁ := mul_div_cancel₀ L.len (sub_ne_zero.mpr hz.ne')
  have h₂ := L.rfac I.vt
  unfold left
  unfold right at *
  linarith only [h₁,h₂]

theorem move_right {z : ℝ} (hz : L.v < z) :
    (z-t)*L.right t = (z-L.v)*(L.right t - L.right z) := by
  linarith only [L.rfac hz,L.rfac I.vt]

theorem price :
    (L.right t+L.left L.b)*(L.right t-L.right L.m)*(L.right t-L.right L.p) <
      L.top*(L.right t+L.left L.β)*(L.right L.d-L.right t)*L.right t := by
  have hh := mul_lt_mul_of_pos_right I.read (pow_pos I.qp 3)
  have he : (t-L.d)*L.right t = (L.d-L.v)*(L.right L.d-L.right t) := by
    linarith only [I.move_right L.vd]
  rw [show (t-L.b)*(L.m-t)*(L.p-t)*(L.v-L.β)*(L.d-L.v)*L.right t^3 =
      (t-L.b)*L.right t*((L.m-t)*L.right t)*((L.p-t)*L.right t)*(L.v-L.β)*(L.d-L.v)
        by ring,
    show L.top*(t-L.β)*(t-L.d)*(L.v-L.b)*(L.m-L.v)*(L.p-L.v)*L.right t^3 =
      L.top*((t-L.β)*L.right t)*((t-L.d)*L.right t)*(L.v-L.b)*(L.m-L.v)*
      (L.p-L.v)*L.right t by ring,
    I.move_left (L.bu.trans L.uv),I.move_right L.vm,I.move_right L.vp,I.move_left L.βv,he] at hh
  have hp := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (L.bu.trans L.uv))
    (sub_pos.mpr L.vm)) (sub_pos.mpr L.vp)) (sub_pos.mpr L.βv)) (sub_pos.mpr L.vd)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh]
end Probe

end
end SPR.N9.Across45.Layout
