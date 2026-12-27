import SPR.N9.LastCost.Source

/-!
# Signs and nonvanishing at the two late rows
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem jz : M.j < M.z := M.wm 6 8 (by decide) (by decide) (by decide)
theorem cd : M.c < M.d := M.wm 2 4 (by decide) (by decide) (by decide)
theorem dj : M.d < M.j := M.wm 4 6 (by decide) (by decide) (by decide)
theorem sh : M.s < M.h := M.wm 3 5 (by decide) (by decide) (by decide)
theorem hl : M.h < M.l := M.wm 5 7 (by decide) (by decide) (by decide)
theorem hj : M.h < M.j := M.hL.trans (M.Lw.trans M.wj)
theorem lz : M.l < M.z := M.wm 7 8 (by decide) (by decide) (by decide)
theorem yl : M.y < M.l := M.ym.trans M.ml
theorem jm : M.j < M.m := M.jy.trans M.ym

theorem cneg {t : ℝ} (hj : M.j < t) (hl : t < M.l) :
    M.Cw.eval t < 0 := by
  have hd := M.dj.trans hj
  rw [M.weakC]
  exact mul_neg_of_pos_of_neg M.sp (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr (M.cd.trans hd)) (sub_pos.mpr hd)) (sub_pos.mpr hj))
    (sub_neg.mpr (hl.trans M.lz)))

theorem xneg {t : ℝ} (hj : M.j < t) (hl : t < M.l) :
    M.Xw.eval t < 0 := by
  have hh := M.hj.trans hj
  have hs := M.sh.trans hh
  rw [M.weakX]
  exact mul_neg_of_pos_of_neg (M.lead false) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr (M.rs.trans hs)) (sub_pos.mpr hs)) (sub_pos.mpr hh))
    (sub_neg.mpr hl))

theorem odd_degree : M.Dₒ.natDegree ≤ 3 := by
  have hd : M.Dₒ.natDegree ≤ 4 := natDegree_sub_le_of_le (M.edge true true) (M.edge true false)
  by_contra hn
  have he : M.Dₒ.natDegree = 4 := by omega
  have hz : M.Dₒ.leadingCoeff = 0 := by
    rw [leadingCoeff,he,Dₒ,Data.W,coeff_sub,M.monic,M.monic,sub_self]
  simp [leadingCoeff_eq_zero.mp hz] at he

end
end SPR.N9.LastSeven.Face
