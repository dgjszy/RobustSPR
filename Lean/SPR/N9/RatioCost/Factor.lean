import SPR.N9.RatioCost.Actual
import SPR.N9.RatioCost.K

/-!
# Direct fourth-position bound without the rational two-pole majorant
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem sA : L.s < L.A :=
  L.ok.before true true 1 3 (by decide) (by decide) (by decide) (by decide)
theorem double_rate : L.rate L.d < 2 * L.rate L.A := by
  have h := L.A₁p
  have hA := L.Ad.trans L.df
  unfold A₁ at h
  linarith only [h,step_pos L.fg L.fp,step_left L.fg L.ra L.af,
    step_left L.fg L.ac L.cf,step_left L.fg L.sA hA,step_left L.fg L.iA hA]

theorem anchor : L.rate L.a = Real.log L.cut.F - Real.log L.cut.G := by
  have hf := sub_pos.mpr L.af
  have hg := sub_pos.mpr L.ag
  have ha := sub_pos.mpr L.aA
  change L.rate L.a = Real.log (L.Y L.f) - Real.log (L.Y L.g)
  rw [rate,step,changeLog,Y,Y,Real.log_div ha.ne' hf.ne',Real.log_div ha.ne' hg.ne']
  ring

theorem simple_K :
    L.cut.atRoot L.cut.D < 2 * L.cut.atRoot 1 + Real.log L.cut.F - Real.log L.cut.G := by
  have hd := L.project (L.aA.trans L.Ad) L.df.ne' (L.df.trans L.fg).ne'
  have ha := L.project L.aA (L.Ad.trans L.df).ne' (L.Ad.trans (L.df.trans L.fg)).ne'
  rw [L.unit] at ha
  change L.cut.atRoot (L.Y L.d) < _
  linarith only [L.anchor,ha,hd,L.double_rate]

theorem test_FG : 0 < RatioCost.test L.cut.D L.cut.F L.cut.G := by
  have h := L.simple_K
  have u := L.cut.GF
  have f := L.cut.FD
  have w := L.cut.F1
  have hf : 0 < L.cut.F := L.rising_Y L.af
  have hg : 0 < L.cut.G := L.rising_Y L.ag
  rw [L.cut.above f,L.cut.above w] at h
  apply test_of_ratio u
  have hd := sub_pos.mpr f
  have he := sub_pos.mpr (u.trans f)
  have hp := sub_pos.mpr w
  have hq := sub_pos.mpr (u.trans w)
  rw [← Real.log_lt_log_iff (mul_pos (mul_pos he (pow_pos hp 2)) hg)
    (mul_pos (mul_pos hd (pow_pos hq 2)) hf),
    Real.log_mul (mul_pos he (pow_pos hp 2)).ne' hg.ne',
    Real.log_mul (mul_pos hd (pow_pos hq 2)).ne' hf.ne',
    Real.log_mul he.ne' (pow_pos hp 2).ne',Real.log_mul hd.ne' (pow_pos hq 2).ne',
    Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [h]

theorem actual_factor :
    (1 - L.H₀) * (1 - L.B₀) * L.V * (L.V - L.D₀) <
      (L.V - L.H₀) * (L.V - L.B₀) * (1 - L.D₀) := by
  have h := test_lower L.test_FG (L.rising_Y L.ag) (L.cut.GF.trans L.cut.FD)
    (L.rising_Y L.aB) (L.cut.BF.trans L.cut.FD) L.cut.BF L.cut.HG
  exact factor_gt h (L.rising_Y L.aB) (L.rising_Y L.aH) L.cut.D1 L.yv L.V1

end
end SPR.N9.Bend.Fan
