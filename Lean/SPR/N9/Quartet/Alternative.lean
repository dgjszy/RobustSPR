import SPR.N9.Quartet.InitialRate
import SPR.N9.Quartet.RawValue

/-!
# A second value comparison without the uncontrolled factor two
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

open Plot

include F in
theorem alternative :
    L.m / L.p * (1 + I.cost) * (1 + K.amount) <
      I.r ^ 2 * (1 - 1 / L.m + I.cost / (1 + I.cost)) + 2 * I.r * I.adjusted := by
  obtain ⟨hf,_,a,b,ha,hb,ha₀,hd,_⟩ := I.front_move
  obtain ⟨hm,hg⟩ := I.contact_bound I.z_adjusted ha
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
