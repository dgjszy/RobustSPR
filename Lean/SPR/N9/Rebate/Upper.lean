import SPR.N9.Rebate.Reflect
import SPR.N9.Rebate.Shift

/-!
# An upper bound for the amplitude at any admissible cost
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open Rebate

theorem xη1 : L.x L.η < 1 := L.xηb.trans L.xb1

theorem charge_floor :
    1 / (1 - L.x L.η) + (1 / L.x L.d + 1 / L.x L.B) ≤ 1 / L.Z := by
  have h := one_div_lt_one_div_of_lt (sub_pos.mpr L.xb1) (sub_lt_sub_left L.xηb 1)
  have hd := one_div_lt_one_div_of_lt (sub_pos.mpr (L.xb1.trans L.x1d))
    (sub_lt_self (L.x L.d) L.xbp)
  have hb := one_div_lt_one_div_of_lt (sub_pos.mpr (L.xb1.trans L.x1B))
    (sub_lt_self (L.x L.B) L.xbp)
  have hc := mul_lt_mul_of_pos_right L.weight_one
    (one_div_pos.mpr (sub_pos.mpr (L.xb1.trans L.x1B)))
  rw [Z,one_div_one_div,cost]
  unfold rate
  linarith only [h,hd,hb,hc]

theorem amp_cap {M t : ℝ} (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hm' : M ≤ 1 / L.x L.d + 1 / L.x L.B) (ht' : L.x L.ρ ≤ 1 - t) :
    L.amp < cap M t :=
  (allowance hm L.xρp L.xρη (L.xηb.trans L.xbξ) L.xξ1 L.Z_pos
    ((add_le_add_right hm' _).trans L.charge_floor) L.amp_limit).trans_le
      (insured hm L.xρp L.xρη L.xη1 ht ht')

end
end SPR.N9.Residues.Row
