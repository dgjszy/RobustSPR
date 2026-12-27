import SPR.N9.Ratio.Log

/-!
# Two short inequalities from the same increase without changing the endpoints
-/

namespace SPR.N9.Bend

noncomputable section


open Ratio

/-- Descending coordinates. Only actual points and roots occur. -/
structure Cut where
  Z : ℝ
  H : ℝ
  G : ℝ
  B : ℝ
  F : ℝ
  D : ℝ
  X : ℝ
  C : ℝ
  E : ℝ
  ZH : Z < H
  HG : H < G
  GB : G < B
  BF : B < F
  FD : F < D
  D1 : D < 1
  X1 : 1 < X
  XC : X < C
  CE : C < E

namespace Cut
variable (U : Cut)

abbrev atRoot (z : ℝ) := step U.F U.G z

theorem ZG : U.Z < U.G := U.ZH.trans U.HG
theorem GF : U.G < U.F := U.GB.trans U.BF
theorem F1 : U.F < 1 := U.FD.trans U.D1
theorem FX : U.F < U.X := U.F1.trans U.X1
theorem FC : U.F < U.C := U.FX.trans U.XC
theorem FE : U.F < U.E := U.FC.trans U.CE

theorem above {x : ℝ} (_h : U.F < x) :
    U.atRoot x = Real.log (x - U.G) - Real.log (x - U.F) := by
  rw [atRoot,step,← neg_sub x,← neg_sub x,change_neg,changeLog]

theorem below :
    U.atRoot U.Z = Real.log (U.G - U.Z) - Real.log (U.F - U.Z) := rfl

theorem first (h : U.atRoot U.D - U.atRoot 1 < -U.atRoot U.Z) :
    (1 - U.D) * (1 - U.Z) < (1 - U.B) * (1 - U.H) := by
  rw [U.above U.FD,U.above U.F1,U.below] at h
  have hd := sub_pos.mpr U.FD
  have hg := sub_pos.mpr (U.GF.trans U.FD)
  have hf := sub_pos.mpr (U.ZG.trans U.GF)
  have hz := sub_pos.mpr U.ZG
  have hx := sub_pos.mpr U.F1
  have hy := sub_pos.mpr (U.GF.trans U.F1)
  have he :
      (U.G - U.Z) * (U.D - U.G) * (1 - U.F) < (U.F - U.Z) * (U.D - U.F) * (1 - U.G) := by
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos hz hg) hx) (mul_pos (mul_pos hf hd) hy),
      Real.log_mul (mul_pos hz hg).ne' hx.ne',Real.log_mul (mul_pos hf hd).ne' hy.ne',
      Real.log_mul hz.ne' hg.ne',Real.log_mul hf.ne' hd.ne']
    linarith only [h]
  have hu : (1 - U.D) * (1 - U.Z) < (1 - U.F) * (1 - U.G) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr U.GF).le
    linarith only [he]
  exact hu.trans (mul_lt_mul (sub_lt_sub_left U.BF 1) (sub_lt_sub_left U.HG 1).le
    hy (sub_pos.mpr (U.BF.trans U.F1)).le)

theorem expand (h : U.atRoot U.E + U.atRoot U.X - U.atRoot U.C < -U.atRoot U.Z) :
    (U.G - U.Z) * ((U.X - U.F) * (U.C - U.G) + (U.E - U.F) * (U.C - U.X)) <
      (U.E - U.F) * (U.X - U.F) * (U.C - U.G) := by
  rw [U.above U.FE,U.above U.FX,U.above U.FC,U.below] at h
  have he := sub_pos.mpr U.FE
  have he' := sub_pos.mpr (U.GF.trans U.FE)
  have hx := sub_pos.mpr U.FX
  have hx' := sub_pos.mpr (U.GF.trans U.FX)
  have hc := sub_pos.mpr U.FC
  have hc' := sub_pos.mpr (U.GF.trans U.FC)
  have hf := sub_pos.mpr (U.ZG.trans U.GF)
  have hz := sub_pos.mpr U.ZG
  have ht :
      (U.G - U.Z) * (U.E - U.G) * (U.X - U.G) * (U.C - U.F) <
      (U.F - U.Z) * (U.E - U.F) * (U.X - U.F) * (U.C - U.G) := by
    rw [← Real.log_lt_log_iff (mul_pos (mul_pos (mul_pos hz he') hx') hc)
        (mul_pos (mul_pos (mul_pos hf he) hx) hc'),
      Real.log_mul (mul_pos (mul_pos hz he') hx').ne' hc.ne',
      Real.log_mul (mul_pos (mul_pos hf he) hx).ne' hc'.ne',
      Real.log_mul (mul_pos hz he').ne' hx'.ne',Real.log_mul (mul_pos hf he).ne' hx.ne',
      Real.log_mul hz.ne' he'.ne',Real.log_mul hf.ne' he.ne']
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr U.GF).le
  linarith only [ht,mul_pos hz (mul_pos (sq_pos_of_pos (sub_pos.mpr U.GF)) (sub_pos.mpr U.XC))]

end Cut

end
end SPR.N9.Bend

