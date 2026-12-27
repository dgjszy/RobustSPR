import SPR.N9.Quartet.Half
import SPR.N9.Quartet.PoleStep

/-!
# Compare actual values of the main factor at the two contacts
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem rate_start : 1 / (I.W - L.m) < I.slope L.m := by
  have h := I.jq.trans I.pair.main
  rw [I.recover,div_lt_div_iff₀ (sub_pos.mpr I.mW) (add_pos zero_lt_one I.cost_pos)]
  rw [j,div_lt_iff₀ (sub_pos.mpr I.pW)] at h
  linarith only [h,congrArg (fun t : ℝ => I.cost * t) L.step]

theorem unit_ratio {a : ℝ} (ha : L.m < a) :
    1 - 1 / (a - L.m) = (a - L.p) / (a - L.m) := by
  have ht := sub_pos.mpr ha
  field_simp
  linarith only [L.step]

theorem factor_ratio : (1 + I.cost) * I.factor L.m < I.factor L.p := by
  have hm := L.mpos
  have hp := L.pp
  have hg := I.gp
  have hc : I.g / (L.p * (L.m + I.g)) < 1 := by
    rw [div_lt_one (by positivity)]
    rw [show L.p = L.m + 1 from L.step]
    nlinarith
  have h := pole_step (one_div_pos.mpr (sub_pos.mpr I.mW))
    (one_div_lt_one_div_of_lt (sub_pos.mpr L.mw) (sub_lt_sub_right I.wW L.m))
    (show 0 < I.g / (L.p * (L.m + I.g)) by positivity)
    (div_lt_div_of_pos_left hg (mul_pos hm (add_pos hm hg))
      (mul_lt_mul_of_pos_right L.mp (add_pos hm hg))) I.rate_start I.less
    (show 1 / (L.l - L.m) = _ by unfold slope debt; ring)
    ((one_div_lt_one_div_of_lt zero_lt_one
      (show 1 < L.w - L.m by linarith only [L.pw,L.step])).trans_eq (div_one _)) hc
  have hl := L.mp.trans L.pl
  have hc₁ : 1 - I.g / (L.p * (L.m + I.g)) = L.m * (L.p + I.g) / (L.p * (L.m + I.g)) := by
    field_simp
    rw [show L.p = L.m + 1 from L.step]
    ring
  rw [unit_ratio hl,unit_ratio L.mw,unit_ratio I.mW,hc₁] at h
  have ha := sub_pos.mpr I.pW
  have hb := sub_pos.mpr I.mW
  have hd := sub_pos.mpr L.mw
  have he := sub_pos.mpr hl
  have hf := sub_pos.mpr L.pl
  have hi := sub_pos.mpr I.less
  rw [I.one_le]
  unfold factor
  field_simp at h ⊢
  linarith only [h]

end Plot

end
end SPR.N9.Quartet

