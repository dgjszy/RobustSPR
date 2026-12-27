import SPR.N9.UpperRows.Monotone

/-!
# A single map sending a to infinity, g to zero and j to one
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

def horizon := (M.j-M.a)/(M.j-M.g)
def beam := M.horizon*(M.g-M.a)
def pr (x : ℝ) := M.horizon*(x-M.g)/(x-M.a)

theorem horizon_gt : 1 < M.horizon := by
  rw [horizon,lt_div_iff₀ (sub_pos.mpr M.gj),one_mul]
  exact sub_lt_sub_left M.ag _

theorem hor : 0 < M.horizon := zero_lt_one.trans M.horizon_gt
theorem beam_pos : 0 < M.beam := mul_pos M.hor (sub_pos.mpr M.ag)
theorem aj : M.a < M.j := M.ag.trans M.gj

theorem pr_g : M.pr M.g = 0 := by simp [pr]
theorem pr_j : M.pr M.j = 1 := by
  have ha := sub_pos.mpr M.aj
  have ht := sub_pos.mpr M.gj
  unfold pr horizon
  field_simp

theorem pr_gap {x y : ℝ} (hx : M.a < x) (hy : M.a < y) :
    M.pr y - M.pr x = (y-x)*M.beam/((x-M.a)*(y-M.a)) := by
  have ht := sub_pos.mpr hx
  have hu := sub_pos.mpr hy
  unfold pr beam
  field_simp
  ring

theorem pr_top {x : ℝ} (hx : M.a < x) :
    M.horizon-M.pr x = M.beam/(x-M.a) := by
  have ht := sub_pos.mpr hx
  unfold pr beam
  field_simp
  ring

theorem rising {x y : ℝ} (hx : M.a < x) (hy : x < y) : M.pr x < M.pr y := by
  rw [← sub_pos,M.pr_gap hx (hx.trans hy)]
  exact div_pos (mul_pos (sub_pos.mpr hy) M.beam_pos)
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hy)))

theorem under {x : ℝ} (hx : M.a < x) : M.pr x < M.horizon := by
  rw [← sub_pos,M.pr_top hx]
  exact div_pos M.beam_pos (sub_pos.mpr hx)

theorem above {x : ℝ} (hx : M.g < x) : 0 < M.pr x := by
  rw [← M.pr_g]
  exact M.rising M.ag hx

theorem past {x : ℝ} (hx : M.j < x) : 1 < M.pr x := by
  rw [← M.pr_j]
  exact M.rising M.aj hx

theorem before_one {x : ℝ} (hx : M.g < x) (ht : x < M.j) : M.pr x < 1 := by
  rw [← M.pr_j]
  exact M.rising (M.ag.trans hx) ht

end
end SPR.N9.LastSeven.Face
