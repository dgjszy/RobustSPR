import SPR.N9.Quartet.Outgoing
import SPR.N9.Quartet.Carry

/-!
# One strict bound for the value, before truncating either slope
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open Plot

include F in
theorem value_input : L.m / L.p * L.f L.p ≤
    L.gain * L.f L.m * (1 + I.input - 1 / L.m) := by
  have ht := (mul_pos (div_pos L.mpos L.pp) (L.f_pos (L.hm.trans L.mp))).le
  have he (x : ℝ) : 1 + x - 1 / L.m = 1 * x - (1 / L.m - 1) := by ring
  have hv := F.values_bound
  rw [he] at hv ⊢
  apply I.transfer ht hv
  intro hj
  have hb := L.boost_low hj
  have hm := L.mpos
  have hp : 5 / L.m < L.height L.m := by
    rw [div_lt_iff₀ hm,mul_comm]
    exact F.floor_height
  linarith only [hb,hp,div_le_div_of_nonneg_right L.balance.2 hm.le,
    one_div_pos.mpr hm,show 5 / L.m = 2 / L.m + 3 * (1 / L.m) by ring]

include F in
theorem raw :
    L.m / L.p * (1 + I.cost) * (1 + K.amount) <
      I.r ^ 2 * (1 - 1 / L.m + I.cost / (1 + I.cost)) + 2 * I.r * I.price := by
  obtain ⟨hf,_,a,b,ha,hb,ha₀,hd,_⟩ := I.front_move
  obtain ⟨hm,hg⟩ := I.in_contact ha
  obtain ⟨hp,_⟩ := F.out_contact hb
  have he := F.value_input
  rw [hm,hp] at he
  have hr := mul_lt_mul_of_pos_right I.relative I.rp
  have ht := mul_lt_mul_of_pos_left I.payoff (div_pos L.mpos L.pp)
  have hr' : I.r ^ 2 < L.m / L.p * chi L := by linarith only [hr,ht]
  rw [←I.recover]
  exact carry_value (div_pos L.mpos L.pp) (chip L) I.cost_pos K.amount_pos I.pot_m
    hf ha₀ hd hr' I.movement he hg

end Shape

end
end SPR.N9.Quartet
