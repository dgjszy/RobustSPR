import SPR.N8.Projection566.Chord
import SPR.N8.Corridor566.Upper

/-!
# The toll on the first upper odd root bounds the next one
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem oddLinear :
    P.src.B * (P.src.G/(P.src.g*P.src.k*P.src.n)) <
      (1+P.e*(P.κ+P.N))/(P.src.A+1) := by
  let D := P.src
  have h := P.valid.oddCoefficients.2
  have hg := D.gp
  have hk := D.kp
  have hn := D.np
  have ht := D.Gp
  have hb := D.xp.trans D.xB
  change D.B*(D.G/(D.g*D.k*D.n)) < (1+D.η*(1/D.k+1/D.n))/(D.A+1)
  have ha := zero_lt_one.trans D.wA
  change D.G*(D.ξ*D.A+D.B*(D.ξ+D.A)) ≤ D.g*(D.k*D.n+D.η*(D.k+D.n)) at h
  field_simp
  linarith only [h, mul_pos ht (mul_pos (zero_lt_one.trans D.wξ) ha),
    mul_pos (mul_pos ht hb) (sub_pos.mpr D.wξ)]

theorem switch_factor :
    (P.src.ξ-1)*(1/(P.src.π-1)+1/(1-P.a)) < 1+P.u := by
  have hξ := P.src.ξπ
  have ha := sub_pos.mpr P.a1
  have he : P.src.ξ ≤ P.g := P.src.ξs
  rw [mul_add, mul_one_div, mul_one_div, u, o]
  exact add_lt_add_of_lt_of_le ((div_lt_one (sub_pos.mpr P.src.wπ')).mpr
    (sub_lt_sub_right hξ _)) (div_le_div_of_nonneg_right (sub_le_sub_right he _) ha.le)

theorem cost_eq :
    P.src.upperCost*((1-P.κ)*(1-P.N)) =
      (P.src.B-1)*(P.src.G/(P.src.g*P.src.k*P.src.n)) * (P.src.A-1) *
        ((P.src.ξ-1)*(1/(P.src.π-1)+1/(1-P.a))) := by
  have hk := P.src.kp
  have hn := P.src.np
  have hw := sub_pos.mpr P.src.wk
  have hv := sub_pos.mpr P.src.wn
  rw [κ, N, show 1-1/P.src.k = (P.src.k-1)/P.src.k by field_simp,
    show 1-1/P.src.n = (P.src.n-1)/P.src.n by field_simp]
  unfold Scene.upperCost Scene.H a
  field_simp

theorem paid :
    P.L*((1-P.κ)*(1-P.N)) <
      (1+P.e*(P.κ+P.N))/(P.src.A+1) * (P.src.A-1) * (1+P.u) := by
  have ht := P.head.cost
  rw [← P.toll_eq] at ht
  have hh := mul_lt_mul_of_pos_right ht
    (mul_pos (sub_pos.mpr P.κ1) (sub_pos.mpr P.N1))
  rw [P.cost_eq] at hh
  have hp := div_pos P.src.Gp (mul_pos (mul_pos P.src.gp P.src.kp) P.src.np)
  have hb := P.src.wx.trans P.src.xB
  have ha := sub_pos.mpr P.src.wA
  have h₁ := (mul_lt_mul_of_pos_right (sub_lt_self P.src.B zero_lt_one) hp).trans P.oddLinear
  have h₂ := P.switch_factor
  have h₃ := P.up
  have hw := mul_pos (mul_pos (sub_pos.mpr hb) hp) ha
  exact hh.trans ((mul_lt_mul_of_pos_left h₂ hw).trans
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₁ ha) (by positivity)))

end Profile

end
end SPR.N8.Projection566
