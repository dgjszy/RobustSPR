import SPR.N9.Project667.Map

/-!
# Distance transport and exact scaling of the paired logs
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem log_gap {x y : ℝ} (hx : M.a < x) (hy : M.a < y) (he : x ≠ y) :
    gap x y = gap (M.pr x) (M.pr y) + gap M.a x + gap M.a y - Real.log M.beam := by
  have hk := (sub_pos.mpr hx).ne'
  have hl := (sub_pos.mpr hy).ne'
  have ht := M.beam_pos.ne'
  have h := sub_ne_zero.mpr he.symm
  unfold gap
  rw [M.pr_gap hx hy,Real.log_div (mul_ne_zero h ht) (mul_ne_zero hk hl),
    Real.log_mul h ht,Real.log_mul hk hl]
  ring

theorem log_top {x : ℝ} (hx : M.a < x) :
    gap M.a x = Real.log M.beam - gap (M.pr x) M.horizon := by
  unfold gap
  rw [M.pr_top hx,Real.log_div M.beam_pos.ne' (sub_pos.mpr hx).ne']
  ring

theorem log_pr {x : ℝ} (hx : M.g < x) :
    M.fee x = Real.log (M.pr x) - Real.log M.horizon := by
  rw [M.charge,pr,Real.log_div (mul_pos M.hor (sub_pos.mpr hx)).ne'
    (sub_pos.mpr (M.ag.trans hx)).ne',Real.log_mul M.hor.ne' (sub_pos.mpr hx).ne']
  unfold gap
  ring

theorem log_neg_pr {x : ℝ} (ha : M.a < x) (hx : x < M.g) :
    M.fee x = Real.log (-M.pr x) - Real.log M.horizon := by
  rw [M.charge,Real.log_neg_eq_log,pr,Real.log_div
    (mul_ne_zero M.hor.ne' (sub_neg.mpr hx).ne) (sub_pos.mpr ha).ne',
    Real.log_mul M.hor.ne' (sub_neg.mpr hx).ne]
  unfold gap
  ring

theorem pr_neg {x : ℝ} (ha : M.a < x) (hx : x < M.g) : M.pr x < 0 := by
  rw [← M.pr_g]
  exact M.rising ha hx

end
end SPR.N9.LastSeven.Face
