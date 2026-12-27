import SPR.N9.LastCost.Last

/-!
# Both width and weak-root costs, before discarding any differences
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem γy : M.γ < M.y := (M.γL.trans (M.Lw.trans M.wy))
theorem Ay : M.A < M.y := (M.Af.trans M.fy)
theorem mW : M.m < M.W := (M.mq.trans (M.qn.trans M.nW))

theorem upper_nonzero_y : (M.H true).eval M.y ≠ 0 := by
  rw [M.H_high]
  have hs := M.ξπ.trans (M.πi.trans M.iA)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hs.trans M.Ay).ne')
    (sub_ne_zero.mpr M.Ay.ne')) (sub_ne_zero.mpr M.yN.ne))
      (sub_ne_zero.mpr (M.ym.trans M.mW).ne)

theorem upper_nonzero_m : (M.H true).eval M.m ≠ 0 := by
  rw [M.H_high]
  have hs := M.ξπ.trans (M.πi.trans M.iA)
  have ha := M.Ay.trans M.ym
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hs.trans ha).ne')
    (sub_ne_zero.mpr ha.ne')) (sub_ne_zero.mpr (M.Nδ.trans M.δm).ne'))
      (sub_ne_zero.mpr M.mW.ne)

theorem spent :
    M.priceOf 0 + growth M.y M.m M.Cw +
      (M.priceOf M.ξ + M.priceOf M.A + M.priceOf M.N + M.priceOf M.W) =
      M.priceOf M.r + M.priceOf M.s + M.priceOf M.h + M.priceOf M.l +
      (M.priceOf M.ρ + M.priceOf M.π + M.priceOf M.γ + M.priceOf M.δ) := by
  have hc := M.cneg M.jy M.yl
  have hd := M.cneg M.jm M.ml
  have hz := mul_ne_zero M.yp.ne' hc.ne
  have hm := mul_ne_zero M.mp'.ne' hd.ne
  have hx := congrArg₂ changeLog (M.at_high_eq M.at_y) (M.at_high_eq M.at_m)
  have hy := (M.at_high_eq M.at_y).trans_ne (neg_ne_zero.mpr (mul_ne_zero hz M.upper_nonzero_y))
  have hk := (M.at_high_eq M.at_m).trans_ne (neg_ne_zero.mpr (mul_ne_zero hm M.upper_nonzero_m))
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hy
  obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp hk
  rw [change_mul h₀ h₂ h₁ h₃,change_neg,change_mul hz hm M.upper_nonzero_y M.upper_nonzero_m,
    change_mul M.yp.ne' M.mp'.ne' hc.ne hd.ne] at hx
  have he : growth M.y M.m M.Xw + growth M.y M.m (M.F true) =
      changeLog M.y M.m + growth M.y M.m M.Cw + growth M.y M.m (M.H true) := hx
  rw [factor_growth (M.roots false).injective (M.deg false) (M.weak false) h₀ h₂,
    factor_growth (M.axis false true).injective (M.edge false true) (M.root false true) h₁ h₃,
    factor_growth (M.axis true true).injective (M.edge true true) (M.root true true)
      M.upper_nonzero_y M.upper_nonzero_m,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four] at he
  have hh : M.priceOf 0 = changeLog M.y M.m := by simp [priceOf,step]
  rw [hh]
  exact he.symm

end
end SPR.N9.LastSeven.Face
