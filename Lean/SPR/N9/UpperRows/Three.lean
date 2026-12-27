import SPR.N9.UpperRows.Prices

/-!
# Retaining all upper readings at w, y and m
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem wm : M.w < M.m := M.wy.trans M.ym
theorem ηw : M.η < M.w := M.ηu.trans M.uw
theorem rw₁ :
    Real.log M.μ - Real.log M.σ = M.front M.w M.η M.B + M.rear M.w M.L M.o :=
  M.amplitude false le_rfl (M.wm.trans M.ml) M.wj.ne (M.wy.trans
    (M.yN.trans M.Nδ)).ne M.ηw (M.BL.trans M.Lw) M.Lw.ne'
    (M.wq.trans (M.qn.trans (M.nW.trans M.Wo))) (M.H_low _) (M.contact 6)

theorem rw₂ :
    Real.log M.μ - Real.log M.σ = M.front M.y M.ξ M.A + M.rear M.y M.N M.W :=
  M.amplitude true M.wy.le (M.ym.trans M.ml) M.jy.ne' (M.yN.trans M.Nδ).ne
    (M.ξs.trans (M.sv.trans M.vy)) (M.Af.trans M.fy) M.yN.ne
    (M.yN.trans M.NW) (M.H_high _) (M.contact 7)

theorem rw₃ :
    Real.log M.μ - Real.log M.σ = M.front M.m M.ξ M.A + M.rear M.m M.N M.W :=
  M.amplitude true M.wm.le M.ml M.jm.ne' M.δm.ne' (M.ξs.trans (M.sv.trans M.vm))
    (M.Af.trans M.fm) (M.Nδ.trans M.δm).ne' (M.mq.trans (M.qn.trans M.nW))
    (M.H_high _) (M.contact 8)

theorem first_two : M.ξ + M.A < M.η + M.B := by
  have h₀ := M.mono_width true (M.init.trans M.aη.le) M.ηB.le
  have h : M.shift.eval (M.η-M.a) ≤ M.shift.eval (M.B-M.a) := by
    simp only [shift,taylor_eval,sub_add_cancel]
    exact h₀
  rw [M.shift_eta,M.shift_B] at h
  simp only [← neg_sub M.ξ M.η,← neg_sub M.A M.η,← neg_sub M.N M.η,← neg_sub M.W M.η,
    ← neg_sub M.N M.B,← neg_sub M.W M.B,neg_mul,mul_neg,neg_neg] at h
  have hs := mul_lt_mul_of_pos_left
    (mul_lt_mul (sub_lt_sub_left M.ηB M.N) (sub_lt_sub_left M.ηB M.W).le
      (sub_pos.mpr (M.BN.trans M.NW)) (sub_pos.mpr (M.ηB.trans M.BN)).le)
    (mul_pos (sub_pos.mpr M.ηξ) (sub_pos.mpr (M.ηξ.trans M.ξA)))
  rw [← mul_assoc,← mul_assoc] at hs
  have ht := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (hs.trans_le h)
    (sub_pos.mpr (M.BN.trans M.NW)).le) (sub_pos.mpr M.BN).le
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr M.ηB).le
  linarith only [ht]

end
end SPR.N9.LastSeven.Face
