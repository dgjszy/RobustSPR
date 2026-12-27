import SPR.N9.Angle115.Early

/-!
# Compressing the actual six charges without a slope estimate
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

theorem debit_pos {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    0 < D.debit o := by
  have ha := D.ab'.trans D.bc
  have hc := ho.trans (D.ra.trans ha)
  exact mul_pos (mul_pos (sub_pos.mpr hc) (D.quote_pos hp ho))
    (div_pos (sub_pos.mpr (ha.trans D.cs)) (sub_pos.mpr (hc.trans D.cs)))

namespace Live
variable {D} (h : D.Live)
include h

theorem spend {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.debit o*((D.s-D.b)*(D.π-D.b)/(D.c-D.b)) <
      (D.c-o)*(D.charge o * D.shortFrom o D.b) := by
  have hb := ho.trans (D.ra.trans D.ab')
  have hc := hb.trans D.bc
  have hh : (D.s-D.a)/(D.s-o) < (D.b-D.r)/(D.b-o) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hc.trans D.cs)) (sub_pos.mpr hb)]
    linarith only [h.pair_low hp ho]
  unfold debit shortFrom
  rw [mul_assoc (D.c-o), mul_assoc (D.c-o), mul_assoc (D.charge o)]
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hc)
  apply mul_lt_mul_of_pos_left _ (D.quote_pos hp ho)
  have hl := mul_lt_mul_of_pos_right hh (div_pos (mul_pos
    (sub_pos.mpr (D.bc.trans D.cs)) (sub_pos.mpr (D.bc.trans D.cπ))) (sub_pos.mpr D.bc))
  simp only [div_mul_div_comm] at hl
  simpa only [div_mul_div_comm,mul_assoc] using hl

theorem grouped {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.base o/(D.b-o) + D.slack/(D.c-D.b) +
      D.debit o*((D.s-D.b)*(D.π-D.b)/(D.c-D.b)) < D.c-o := by
  have hm := sub_pos.mpr (ho.trans (D.ra.trans (D.ab'.trans D.bc)))
  rw [D.base_eq _ ho]
  linarith only [D.pole_le ho,h.spend hp ho,mul_le_mul_of_nonneg_left (h.sixth hp ho) hm.le]

end Live

end
end SPR.N9.Twelve.Frame
