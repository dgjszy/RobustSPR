import SPR.N9.Trident.Value

/-!
# Removing the positive divisor at the interpolated root
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem costO (A : Upper B) (h : 2 * (B.j - B.v) ≤ I.Ω - B.v) :
    e B * (B.l - I.Ω) * I.Ω ^ 2 ≤ 2 * ((R.k - I.Ω) * (R.n - I.Ω)) * (I.Ω - B.v) := by
  have hh : B.h < I.Ω := by linarith only [h,B.hj,B.vj]
  have hg := sub_pos.mpr I.vo
  have hn := mul_nonneg (sub_nonneg.mpr R.ok) (sub_nonneg.mpr (R.ok.trans R.kn.le))
  have hi := cost A hh (I.op.trans B.pl)
  rw [value R] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_right (compareO R) hn)
  have hr := B.ra.trans (B.ax.trans (B.xy.trans I.yo))
  have hp := mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (B.sv.trans I.vo)))
    (sq_pos_of_pos I.po)
  have hm : (I.Ω - B.h) * (e B * (B.l - I.Ω) * I.Ω ^ 2) ≤
      (I.Ω - B.v) ^ 2 * ((R.k - I.Ω) * (R.n - I.Ω)) := by
    apply le_of_mul_le_mul_left _ hp
    unfold divisor at he
    linarith only [he]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  linarith only [hm,mul_nonneg (mul_nonneg hg.le hn)
    (show 0 ≤ 2 * (I.Ω - B.h) - (I.Ω - B.v) by linarith only [h,B.hj])]

end
end SPR.N9.Trident

