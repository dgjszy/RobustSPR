import SPR.N9.Quartet.Shape
import SPR.N8.Five.RootRatio

/-!
# Two different bounds for the same rising cubic
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

def Zed (t : ℝ) := I.A t / L.U t
def chi (L : Frame) := (L.m - L.x) / (L.p - L.x)
def r := I.Zed L.m / I.b L.p

theorem chip (L : Frame) : 0 < chi L := div_pos
  (sub_pos.mpr (L.xy.trans L.ym)) (sub_pos.mpr (L.xy.trans L.yp))

theorem cash {t : ℝ} (h : L.m < t) : I.Zed L.m <
    (L.m - L.x) / (t - L.x) * (I.err t / L.U t) := by
  have hg : I.err L.m / L.U L.m < (L.m - L.x) / (t - L.x) * (I.err t / L.U t) :=
    SPR.N8.Five.growth I.R L.ym h
  refine lt_of_le_of_lt ?_ hg
  rw [Zed,err]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left L.at_m) (L.late L.vm).le

theorem base : 0 < I.Zed L.m := div_pos (mul_pos I.am (L.rightV L.ym)) (L.late L.vm)

theorem rp : 0 < I.r := div_pos I.base I.bp

theorem payoff : I.r < chi L := by
  have h := L.hp
  rw [I.err_eq] at h
  rw [r,div_lt_iff₀ I.bp]
  exact (I.cash L.mp).trans (mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (L.late L.vp)).mpr (sub_neg.mp h)) (chip L))

theorem zlim (L : Frame) : chi L < L.m / L.p := by
  rw [chi,div_lt_div_iff₀ (sub_pos.mpr (L.xy.trans L.yp)) L.pp]
  linarith only [mul_pos L.xp (sub_pos.mpr L.mp)]

theorem relative : I.r < L.m / L.p := I.payoff.trans (zlim L)
end Plot

end
end SPR.N9.Quartet
