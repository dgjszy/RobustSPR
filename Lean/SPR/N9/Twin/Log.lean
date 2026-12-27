import SPR.N9.Twin.Charge

/-!
# Price the two separate contributions in the second logarithmic comparison
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost
namespace PanelPrice
variable (P : Panel)

theorem below (x : ℝ) :
    line P x = Real.log (x - P.G) - Real.log (x - P.F) := by
  rw [line,chord,← neg_sub x P.G,← neg_sub x P.F,Real.log_neg_eq_log,Real.log_neg_eq_log]

theorem A_pos : 0 < A P := div_pos (sub_pos.mpr ((gf P).trans (ef P))) (sub_pos.mpr (ef P))
theorem W_pos : 0 < W P :=
  div_pos (mul_pos (sub_pos.mpr ((gf P).trans (fx P))) (sub_pos.mpr ((fx P).trans (Xb P))))
    (mul_pos (sub_pos.mpr (fx P)) (sub_pos.mpr (Gb P)))
theorem A_eq : Real.log (A P) = line P P.E := by
  rw [below,A,Real.log_div (sub_pos.mpr ((gf P).trans (ef P))).ne' (sub_pos.mpr (ef P)).ne']
theorem W_eq : Real.log (W P) = line P P.X - line P P.b := by
  have hx := sub_pos.mpr ((gf P).trans (fx P))
  have hb := sub_pos.mpr ((fx P).trans (Xb P))
  have hu := sub_pos.mpr (fx P)
  have hv := sub_pos.mpr (Gb P)
  rw [below,below P P.b,W,Real.log_div (mul_pos hx hb).ne' (mul_pos hu hv).ne',
    Real.log_mul hx.ne' hb.ne',Real.log_mul hu.ne' hv.ne']
  ring

theorem raw (h : 0 < low P) :
    P.G * (P.D - P.G) * (1 - P.F) * (A P * W P) < P.F * (P.D - P.F) * (1 - P.G) := by
  have ht := Ratio.step_right (gf P) (P.f1.trans P.c1) P.cb
  have hc : line P P.b < line P P.C := by
    unfold line chord
    unfold Ratio.step Ratio.changeLog at ht
    linarith only [ht]
  have hd := sub_pos.mpr ((gf P).trans P.fd)
  have he := sub_pos.mpr P.fd
  have hf := sub_pos.mpr P.f1
  have hg := sub_pos.mpr P.g1
  have hm := mul_pos (mul_pos P.gp hd) hf
  have hn := mul_pos (mul_pos P.fp he) hg
  rw [← Real.log_lt_log_iff (mul_pos hm (mul_pos (A_pos P) (W_pos P))) hn,
    Real.log_mul hm.ne' (mul_pos (A_pos P) (W_pos P)).ne',
    Real.log_mul (A_pos P).ne' (W_pos P).ne',A_eq,W_eq,
    Real.log_mul (mul_pos P.gp hd).ne' hf.ne',Real.log_mul (mul_pos P.fp he).ne' hg.ne',
    Real.log_mul P.gp.ne' hd.ne',Real.log_mul P.fp.ne' he.ne']
  have hz : line P 0 = Real.log P.G - Real.log P.F := by simp [line,chord]
  rw [low,below P 1,below P P.D,hz] at h
  linarith only [h,hc]

end PanelPrice

end
end SPR.N9.Twin
