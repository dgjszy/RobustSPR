import SPR.N9.SplitGain.Threshold
import SPR.N9.SplitGain.Mass

/-!
# One resolution and the actual second mark on the positive-gain side
-/

namespace SPR.N9.Billing

noncomputable section


open Polynomial Normal SplitGain PolePair

structure Site where
  L : Frame
  R : L.Resolution
  mark : Pin L.D 2 true

namespace Site

variable (S : Site)

abbrev a := S.L.a
abbrev b := S.mark.t
abbrev B := S.b - S.a
abbrev t := S.L.s - S.a
abbrev C := S.L.c - S.a
abbrev δ := 1 - S.B
abbrev V := 1 / (S.L.v - S.a)
abbrev D := 1 / (S.L.d - S.a)
abbrev K := 1 / (S.L.k - S.a)
abbrev H := 1 / (S.L.h - S.a)
abbrev J := 1 / (S.L.j - S.a)
abbrev L₁ := 1 / (S.L.l - S.a)
abbrev N := 1 / (S.L.N - S.a)
abbrev R₁ := 1 / (S.L.W₄ - S.a)
abbrev Z := 1 / (S.L.z - S.a)
abbrev p := 1 / (S.a - S.L.r)
abbrev n := 1 / S.a

abbrev E := S.L.E
abbrev O := S.L.W
abbrev G := S.R.G
abbrev g₀ := S.G S.a

theorem Cp : 0 < S.C := sub_pos.mpr S.L.ac
theorem CB : S.C < S.B := sub_lt_sub_right (S.L.cb S.mark) _
theorem Bt : S.B < S.t := sub_lt_sub_right (S.L.bs S.mark) _
theorem t1 : S.t < 1 := S.L.x1
theorem Bp : 0 < S.B := sub_pos.mpr (S.L.ab S.mark)
theorem tp : 0 < S.t := S.L.xp
theorem B1 : S.B < 1 := S.Bt.trans S.t1
theorem δp : 0 < S.δ := sub_pos.mpr S.B1
theorem pp : 0 < S.p := one_div_pos.mpr S.L.mp
theorem np : 0 < S.n := one_div_pos.mpr S.L.ap
theorem n2 : S.n < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (S.L.threshold S.mark)
theorem n_p : S.n < S.p :=
  one_div_lt_one_div_of_lt S.L.mp (sub_lt_self _ S.L.rp)

theorem Vp : 0 < S.V := one_div_pos.mpr S.L.va
theorem V1 : S.V < 1 := (div_lt_one S.L.va).mpr S.L.va_one
theorem Dp : 0 < S.D := one_div_pos.mpr (sub_pos.mpr S.L.ad)
theorem DV : S.D < S.V := one_div_lt_one_div_of_lt S.L.va (sub_lt_sub_right S.L.vd _)
theorem Kp : 0 < S.K := one_div_pos.mpr (sub_pos.mpr S.L.ak)
theorem KD : S.K < S.D := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.ad)
  (sub_lt_sub_right S.L.dk _)
theorem Hp : 0 < S.H := one_div_pos.mpr (sub_pos.mpr S.L.ah)
theorem HK : S.H < S.K := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.ak)
  (sub_lt_sub_right S.L.kh _)
theorem Jp : 0 < S.J := one_div_pos.mpr (sub_pos.mpr S.L.aj)
theorem JH : S.J < S.H := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.ah)
  (sub_lt_sub_right S.L.hj _)
theorem Lp : 0 < S.L₁ := one_div_pos.mpr (sub_pos.mpr S.L.al)
theorem LJ : S.L₁ < S.J := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.aj)
  (sub_lt_sub_right S.L.jl _)
theorem Zp : 0 < S.Z := one_div_pos.mpr (sub_pos.mpr S.L.az)
theorem ZL : S.Z < S.L₁ := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.al)
  (sub_lt_sub_right S.L.lz _)
theorem Np : 0 < S.N := one_div_pos.mpr (sub_pos.mpr S.L.aN)
theorem NH : S.N < S.H := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.ah)
  (sub_lt_sub_right S.L.hN _)
theorem Rp : 0 < S.R₁ := one_div_pos.mpr (sub_pos.mpr S.L.aW₄)
theorem RN : S.R₁ < S.N := one_div_lt_one_div_of_lt (sub_pos.mpr S.L.aN)
  (sub_lt_sub_right (S.L.Nn.trans S.L.nW₄) _)

theorem KV : S.K < S.V := S.KD.trans S.DV
theorem HV : S.H < S.V := S.HK.trans S.KV
theorem JV : S.J < S.V := S.JH.trans S.HV
theorem LV : S.L₁ < S.V := S.LJ.trans S.JV
theorem NV : S.N < S.V := S.NH.trans S.HV
theorem RV : S.R₁ < S.V := S.RN.trans S.NV
theorem ZV : S.Z < S.V := S.ZL.trans S.LV
theorem gp : 0 < S.g₀ := S.R.G_pos S.L.ra S.L.ak
theorem bpos : 0 < S.b := S.mark.pos
theorem bp : S.a < S.b := S.L.ab S.mark
theorem ueq : S.L.u - S.a = 1 := by
  rw [show S.L.u = S.a + 1 from S.L.stepEq]
  ring
theorem ubs : S.L.u - S.b = S.δ := by rw [δ,B,← S.ueq]; ring
theorem sb : S.L.s - S.b = S.t - S.B := by rw [t,B]; ring
theorem us : S.L.u - S.L.s = 1 - S.t := by rw [t,← S.ueq]; ring

end Site
end
end SPR.N9.Billing

