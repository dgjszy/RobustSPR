import SPR.N9.Quartet.Propagation

/-!
# A strict two-sided propagated slope at unit spacing
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)

theorem sm : 0 < I.slope L.m :=
  pos_of_mul_pos_right ((mul_pos (sub_pos.mpr L.vl) I.low).trans
    (I.increase le_rfl L.vm (L.mp.trans L.pl))) (sub_pos.mpr (L.mp.trans L.pl)).le

theorem less : I.slope L.m < 1 := by
  have hh : 1 < L.l - L.m := by linarith only [L.step,L.pl]
  have ht := (one_div_lt_one_div_of_lt zero_lt_one hh).trans_eq (div_one (1:ℝ))
  exact (sub_lt_self _ (I.debt_pos L.mpos L.mw)).trans ht

theorem cost_pos : 0 < I.cost := div_pos I.sm (sub_pos.mpr I.less)

theorem recover : I.slope L.m = I.cost / (1 + I.cost) := by
  rw [eq_div_iff (add_pos zero_lt_one I.cost_pos).ne',cost]
  have ht := sub_pos.mpr I.less
  field_simp
  ring

theorem tail : I.cost < I.slope L.p := by
  have hh := I.step L.vm.le L.mp L.pl I.sm
  rw [show L.p - L.m = 1 by linarith only [L.step],one_mul] at hh
  rw [cost,div_lt_iff₀ (sub_pos.mpr I.less)]
  linarith only [hh]

theorem front : I.slope L.v * (1 + (L.p - L.v) * I.cost) < I.cost := by
  have hh := I.step le_rfl L.vm (L.mp.trans L.pl) I.low
  rw [I.recover] at hh
  have hh' := add_pos zero_lt_one I.cost_pos
  have he : L.p - L.v = L.m - L.v + 1 := by linarith only [L.step]
  rw [he]
  field_simp at hh
  linarith only [hh]

theorem increase_ratio : 0 < 1 + (L.p - L.v) * I.cost :=
  add_pos zero_lt_one (mul_pos (sub_pos.mpr L.vp) I.cost_pos)

theorem one_le : 1 + I.cost = 1 / (1 - I.slope L.m) := by
  have hp := sub_pos.mpr I.less
  unfold cost
  field_simp
  ring
end Plot

end
end SPR.N9.Quartet

