import SPR.N8.Projection566.Both
import SPR.N8.Corridor566.Last

/-!
# Coupling the price and the available motion of the third-cell contact
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def room := (1-P.H)*(1-P.K)

theorem room_pos : 0 < P.room :=
  mul_pos (sub_pos.mpr (P.HM.trans P.M1)) (sub_pos.mpr (P.KH.trans (P.HM.trans P.M1)))

theorem room_one : P.room < 1 :=
  (mul_lt_of_lt_one_right (sub_pos.mpr (P.HM.trans P.M1))
    (sub_lt_self _ P.Kp)).trans (sub_lt_self _ P.Hp)

theorem otherCharge : P.vPrice * (1-P.room+P.room*P.t) < P.second := by
  unfold second
  apply mul_lt_mul_of_pos_left _ P.vPrice_pos
  rw [costAt, lt_div_iff₀ P.tp, room]
  linarith only [mul_pos (mul_pos P.Hp P.Kp) (sub_pos.mpr P.t1)]

theorem real_price :
    P.first * ((P.I-P.X)/(P.V-P.X)) + P.vPrice * (1-P.room+P.room*P.t) < P.μ :=
  (add_lt_add_right P.otherCharge _).trans P.combined

theorem first_only :
    P.first * ((P.I-P.X)/(P.V-P.X)) < P.μ := by
  have he := mul_pos P.vPrice_pos (add_pos (sub_pos.mpr P.room_one) (mul_pos P.room_pos P.tp))
  exact (lt_add_of_pos_right _ he).trans P.real_price

theorem lastWidth : (1-P.Z)*P.t < 3*P.Z := by
  have hh := P.valid.delta
  have hx := P.src.xp
  have hd := P.src.xp.trans P.src.xδ
  rw [P.t_eq, Z, z, z, show 1-(P.src.δ-P.src.x)/P.src.δ = P.src.x/P.src.δ by
    field_simp; ring]
  field_simp
  exact hh

end Profile

end
end SPR.N8.Projection566
