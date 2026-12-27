import SPR.N8.Five.Interp
import SPR.N8.Five.Fraction

/-!
# The two simple terminal readings and the scale χ
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

def χ (B : Data) := (B.m-B.x)/(B.p-B.x)

def Aend (t : ℝ) := I.ζ*(t-I.Ω)

def Zend (t : ℝ) := (t-I.β)*B.V t/B.U t

theorem xp : B.x < B.p := B.xm.trans B.mp
theorem kp : 0 < B.p - I.Ω := sub_pos.mpr I.op
theorem kl : B.p - I.Ω ≤ B.p := sub_le_self _ I.po.le
theorem χp (B : Data) : 0 < χ B := div_pos (sub_pos.mpr B.xm) (sub_pos.mpr (xp (B := B)))
theorem χz (B : Data) : χ B < B.m / B.p := by
  simpa only [sub_zero] using! fracFront B.mp B.xpos B.xm
theorem χ1 (B : Data) : χ B < 1 :=
  (χz B).trans ((div_lt_one B.ppos).mpr B.mp)

theorem vp : B.v < B.p := B.vm.trans B.mp
theorem bm : I.β < B.m := I.bv.trans B.vm
theorem um : B.u < B.m := B.uv.trans B.vm
theorem sm : B.s < B.m := B.sv.trans B.vm
theorem rm : B.r < B.m := B.ra.trans (B.ax.trans B.xm)

theorem Za : 0 < I.Zend B.m := div_pos
  (mul_pos (sub_pos.mpr I.bm) (B.Vlate B.ym)) (B.Ulate B.vm)

theorem Aa : 0 < I.Aend B.p := mul_pos I.zp I.kp

theorem delta {t : ℝ} (ht : B.v < t) :
    I.Zend t = I.Aend t + B.D.eval t / (I.ω * B.U t) := by
  have hw := I.wp
  have hu := B.Ulate ht
  rw [Zend,Aend,I.gap]
  field_simp
  ring

end Interp

end
end SPR.N8.Five
