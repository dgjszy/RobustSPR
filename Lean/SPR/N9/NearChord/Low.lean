import SPR.N9.NearChord.Compare

/-!
# A direct two-point inequality for the projective gain
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Bow

theorem low_left :
    (M.g-M.d)*(M.h-M.i)*(M.l-M.h)*(M.j-M.g) <
    (M.h-M.d)*(M.g-M.i)*(M.l-M.g)*(M.j-M.h) := by
  have hi := M.ig.trans M.gh
  have hl := (((Tag.up M.dg).mul (Tag.up hi)).mul (Tag.up M.hl)).mul (Tag.up M.gj)
  have hr := (((Tag.up (M.dg.trans M.gh)).mul (Tag.up M.ig)).mul (Tag.up M.gl)).mul
    (Tag.up M.hj)
  have he := cross (M.iA.trans M.Af) M.fg M.gh
  have hx : gap M.d M.g + gap M.i M.h + gap M.h M.l + gap M.g M.j <
      gap M.d M.h + gap M.i M.g + gap M.g M.l + gap M.h M.j := by
    linarith only [M.near_log,he]
  rw [← hl.value,← hr.value] at hx
  exact lt_of_not_ge fun h ↦ hx.not_ge (Real.log_le_log (mul_pos (mul_pos
    (mul_pos (sub_pos.mpr (M.dg.trans M.gh)) (sub_pos.mpr M.ig)) (sub_pos.mpr M.gl))
    (sub_pos.mpr M.hj)) h)

theorem low_gain :
    (M.g-M.d)*(M.h-M.i)*(M.l-M.j) < (M.d-M.i)*(M.l-M.g)*(M.j-M.h) := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr M.gh).le
  linarith only [M.low_left]

end
end SPR.N9.LastSeven.Face
