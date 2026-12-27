import SPR.N8.Projection566.Narrow

/-!
# The cancellation bound in separated coordinates
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def front := P.e*P.c*P.X^2/(P.g*(1-P.e*P.X))

theorem positive : 0 < P.front :=
  div_pos (mul_pos (mul_pos P.ep P.cp) (sq_pos_of_pos P.Xp)) (mul_pos P.gp P.eX)

theorem upper_pos : 0 < P.upper := (mul_pos (div_pos P.Mp P.Hp) P.cX).trans P.upper_bound

theorem share :
    1/P.upper < (P.H/P.M)/(1-P.c*P.X) := by
  have hu := P.upper_pos
  have hc := P.cX
  have hm := P.Mp
  have hh := P.Hp
  have h := P.upper_bound
  field_simp at h ⊢
  exact h

theorem direct :
    P.front * (P.X/(P.distance*(1-P.X))) * ((P.H/P.M)/(1-P.c*P.X)) < P.q := by
  have h₁ := sub_pos.mpr P.XD
  have h₂ := P.DV.trans P.VI
  have h₃ : 1 < (P.I-P.X)/(P.D-P.X) :=
    (one_lt_div h₁).mpr (sub_lt_sub_right h₂ _)
  have h₄ := mul_pos (mul_pos P.main_pos (div_pos P.Hp P.Mp))
    (div_pos (sub_pos.mpr P.gX) (mul_pos P.Mp (sub_pos.mpr P.X1)))
  apply lt_of_eq_of_lt _ ((lt_mul_of_one_lt_right h₄ h₃).trans P.cancel)
  have he := sub_pos.mpr P.gX
  have hx := P.Xp
  unfold front distance main
  field_simp

theorem edge_div : P.X/(1-P.X+2*P.M*P.X) < P.X/(P.distance*(1-P.X)) := by
  apply div_lt_div_of_pos_left P.Xp (mul_pos P.dp (sub_pos.mpr P.X1))
  have h := P.distance_bound₂
  have hh := mul_lt_mul_of_pos_right h (sub_pos.mpr P.X1)
  rwa [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr P.X1).ne'] at hh

theorem cap_div : P.X/(P.Θ*(1-P.X)) < P.X/(P.distance*(1-P.X)) :=
  div_lt_div_of_pos_left P.Xp (mul_pos P.dp (sub_pos.mpr P.X1))
    (mul_lt_mul_of_pos_right P.distance_cap (sub_pos.mpr P.X1))

end Profile

end
end SPR.N8.Projection566
