import SPR.N9.ThirdCost.Divided

/-!
# Four ordered points and the two discounts on the left
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem shorter {a b c : ℝ} (h : a < b) (k : b < c) : gap b c < gap a c :=
  Real.log_lt_log (sub_pos.mpr k) (sub_lt_sub_left h _)

theorem later {a b c : ℝ} (h : a < b) (k : b < c) : gap a b < gap a c :=
  Real.log_lt_log (sub_pos.mpr h) (sub_lt_sub_right k _)

theorem cross {a b c d : ℝ} (h : a < b) (i : b < c) (j : c < d) :
    gap b c + gap a d < gap a c + gap b d := by
  apply Tag.compare ((Tag.up i).mul (Tag.up ((h.trans i).trans j)))
    ((Tag.up (h.trans i)).mul (Tag.up (i.trans j)))
    (mul_pos (sub_pos.mpr i) (sub_pos.mpr ((h.trans i).trans j)))
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr j)]

theorem early_pairs :
    2*gap M.v M.d + gap M.r M.g + gap M.s M.g + gap M.c M.p + gap M.ξ M.p <
    2*gap M.v M.p + gap M.r M.d + gap M.s M.d + gap M.c M.g + gap M.η M.g := by
  have hr := cross (M.rs.trans M.sv) M.vd M.dg
  have hs := cross M.sv M.vd M.dg
  have hc := cross (M.cs.trans M.sv) M.vg M.gp'
  have hx := cross (M.ξs.trans M.sv) M.vg M.gp'
  linarith only [hr,hs,hc,hx,shorter M.ηξ (M.ξs.trans M.sg)]

theorem middle_pair : gap M.f M.d + gap M.A M.p < gap M.i M.d + gap M.f M.p := by
  linarith only [cross M.Af M.fd M.dp,shorter M.iA (M.Af.trans M.fd)]

theorem sorted_pair :
    gap M.d M.p + gap M.a M.k ≤ gap M.a M.p + gap M.d M.k := by
  rcases le_or_gt M.k M.h with h|h
  · rw [p,min_eq_right h,add_comm]
  apply (cross M.ad M.dp _).le
  rw [p,min_eq_left h.le]
  exact h

end
end SPR.N9.LastSeven.Face
