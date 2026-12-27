import SPR.N8.Lower44.Roots
import SPR.N8.Radius.Small

/-!
# An upper bound on the constant term via the seventh coefficient
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open TailPeak Five Radius

namespace Roots

variable {F : Frame} (R : Roots F)

theorem last (h : Small F) : R.O < R.g + 3 * F.y := by
  have hm : 0 < F.L.m := by
    unfold Radius.Small at h
    by_contra! hn
    exact (mul_pos F.L.pp (add_pos F.hpos F.pj)).not_ge (h.trans
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hn]) F.hpos.le) F.pj.le))
  have hs := F.L.nn hm.le
  unfold Twin.Pair.val Twin.quad at hs
  have ht : 2*F.L.m ≤ F.h+F.j := by
    apply le_of_mul_le_mul_left _ (mul_pos hm (add_pos F.hpos F.pj))
    unfold Radius.Small at h
    linarith only [mul_nonneg (sq_nonneg (F.h-F.j)) hm.le,
      mul_le_mul_of_nonneg_right (show F.L.m^2 ≤ F.L.p by linarith only [hs])
        (add_pos F.hpos F.pj).le,h]
  linarith only [R.seventh,ht,F.τr,F.τc,F.cs,F.jl,R.ap,R.ei,R.ep,R.xk,R.ky,F.xy]

theorem constant (h : Small F) :
    27 * F.δ * F.E.coeff 0 ≤ 4 * F.y ^ 3 * (R.g + 3 * F.y) := by
  have hu := F.ew.mono le_rfl R.ep.le
  rw [← coeff_zero_eq_eval_zero] at hu
  have hh : F.δ*F.E.coeff 0 ≤ (R.η-R.α)*(R.i-R.η)*(R.Y-R.η)*(R.O-R.η) := by
    have he := R.width
    unfold quartic at he
    linarith only [he,mul_le_mul_of_nonneg_left hu F.dp.le]
  have he : (R.η-R.α)*(R.i-R.η)*(R.Y-R.η)*(R.O-R.η) ≤
      R.η*(F.y-R.η)*(F.y-R.η)*(R.g+3*F.y) := by
    have := sub_pos.mpr R.ae
    have := sub_pos.mpr R.ei
    have := sub_pos.mpr R.ey'
    have := sub_pos.mpr (R.ey'.trans R.yo)
    have := R.ep
    have := sub_pos.mpr R.ey
    have := R.gp
    have := F.ypos
    gcongr <;> linarith only [R.ap,R.iv,F.vy,R.yY,R.last h,R.ep]
  have ht := mul_nonneg (sq_nonneg (F.y-3*R.η))
    (show 0 ≤ 4*F.y-3*R.η by linarith only [R.ey,R.ep])
  linarith only [hh,he,mul_nonneg ht (show 0 ≤ R.g+3*F.y by linarith only [R.gp,F.ypos])]

end Roots

end
end SPR.N8.Lower44
