import SPR.N9.Pair115.Radial

/-!
# At both weak roots the same true odd product remains
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def firstPart (t : ℝ) := t*(t-D.c)*(t-D.η)/((t-D.a)^2*(t-D.b)^2)
def lastPart (t : ℝ) :=
  (D.d-t)/(D.m-t) * ((D.β-t)/(D.m-t)) * (D.ν-t) * (D.j-t)

theorem rs' : D.r < D.s := D.ra.trans (D.ab'.trans (D.bc.trans D.cs))
theorem as' : D.a < D.s := D.ab'.trans (D.bc.trans D.cs)
theorem sβ' : D.s < D.β := D.sd.trans (D.dx.trans D.xβ)
theorem sm' : D.s < D.m := D.sβ'.trans (D.βh.trans D.hm)

theorem r_positive : 0 < D.firstPart D.r :=
  div_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (D.αp.trans (D.ατ.trans D.τr))
      (sub_neg.mpr (D.ra.trans (D.ab'.trans D.bc))))
    (sub_neg.mpr (D.ra.trans (D.aρ.trans D.ρη))))
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr D.ra.ne))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (D.ra.trans D.ab').ne)))

theorem s_positive : 0 < D.firstPart D.s :=
  div_pos (mul_pos (mul_pos (D.athe.trans D.as') (sub_pos.mpr D.cs))
    (sub_pos.mpr (D.ηb.trans (D.bc.trans D.cs)))) (mul_pos (sq_pos_of_pos (sub_pos.mpr D.as'))
      (sq_pos_of_pos (sub_pos.mpr (D.bc.trans D.cs))))

namespace Live
variable {D} (h : D.Live)
include h

theorem reduce_odd {t : ℝ} (hw : D.weak t = 0) (ha : t ≠ D.a) (hb : t ≠ D.b)
    (hm : t < D.m) :
    D.L.val t = D.p * D.firstPart t * D.lastPart t := by
  have he := h.upper t
  rw [hw,zero_mul,zero_add] at he
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  have h₃ := sub_pos.mpr hm
  unfold firstPart lastPart
  unfold P odd at he
  field_simp
  linear_combination he

theorem read_r : D.L.val D.r = D.p * D.firstPart D.r * D.lastPart D.r :=
  h.reduce_odd (by simp [weak]) D.ra.ne (D.ra.trans D.ab').ne (D.rs'.trans D.sm')

theorem read_s : D.L.val D.s = D.p * D.firstPart D.s * D.lastPart D.s :=
  h.reduce_odd (by simp [weak]) D.as'.ne' (D.bc.trans D.cs).ne' D.sm'

end Live

end
end SPR.N9.Twelve.Frame
