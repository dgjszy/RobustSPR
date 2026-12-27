import SPR.N9.Quartet.LogRates

/-!
# A strengthened main rate removes the two distant contributions
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)


theorem clear_pair : 2 / (I.W - L.m) < I.slope L.m := by
  have h₀ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.vp.trans I.pZ))
    (sub_lt_sub_right I.ZW L.v)
  have h₁ : 2 / (I.W - L.v) < I.slope L.v := by
    linarith only [I.entry,I.gpos,h₀,show 2 / (I.W - L.v) = 2 * (1 / (I.W - L.v)) by ring]
  have he : (L.l - L.m) * (2 / (I.W - L.m)) < (L.l - L.v) * (2 / (I.W - L.v)) := by
    have hm := sub_pos.mpr I.mW
    have hv := sub_pos.mpr (L.vm.trans I.mW)
    field_simp
    linarith only [mul_pos (sub_pos.mpr L.vm) (sub_pos.mpr (L.lw.trans I.wW))]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (L.mp.trans L.pl)).le
  exact he.trans ((mul_lt_mul_of_pos_left h₁ (sub_pos.mpr L.vl)).trans
    (I.increase le_rfl L.vm (L.mp.trans L.pl)))

theorem bare_rate :
    1 / L.m + 2 * (1 / (L.w - L.m)) < 1 / (L.m + I.g) + 1 / (L.l - L.m) := by
  have h := I.clear_pair
  unfold slope debt at h
  have hm := L.mpos
  have hg := I.gp
  have he : I.g / (L.m * (L.m + I.g)) = 1 / L.m - 1 / (L.m + I.g) := by field_simp; ring
  linarith only [h,he,show 2 / (I.W - L.m) = 2 * (1 / (I.W - L.m)) by ring]

end Plot

end
end SPR.N9.Quartet

