import SPR.N8.Lower44.Roots
import SPR.N8.Radius.Small

/-!
# Reading the same amplitude at both late weak even roots
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open TailPeak Five Radius

namespace Roots

variable {F : Frame} (R : Roots F)

theorem estimate (h : Small F) {z : ℝ} (hz : F.h ≤ z) (hx : F.X z = 0) :
    R.g * (F.j - z) * (R.n - z) ≤ z ^ 3 := by
  have hm : 0 < F.L.m := by
    unfold Radius.Small at h
    by_contra! hn
    exact (mul_pos F.L.pp (add_pos F.hpos F.pj)).not_ge (h.trans
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hn]) F.hpos.le) F.pj.le))
  have hl : F.L.val z ≤ z^2 := by
    unfold Twin.Pair.val Twin.quad
    have hh : F.L.p ≤ 2*F.L.m*F.h := by
      apply le_of_mul_le_mul_right _ (add_pos F.hpos F.pj)
      unfold Radius.Small at h
      linarith only [h,mul_pos hm (sq_pos_of_pos F.hpos)]
    linarith only [hh,mul_nonneg hm.le (sub_nonneg.mpr hz)]
  have zp := F.hpos.trans_le hz
  have yz := F.yh.trans_le hz
  have xz := F.xy.trans yz
  have cz := F.cx.trans xz
  have dz := F.dx.trans xz
  have ez := R.ey.trans yz
  have kz := R.kY.trans yz
  have tz := F.τx.trans xz
  have h₁ : (z-F.x)^2 ≤ (z-F.c)*(z-F.d) := by
    rw [sq]
    have := sub_pos.mpr xz
    have := sub_pos.mpr cz
    gcongr
    · exact F.cx.le
    · exact F.dx.le
  have h₂ : (z-F.y)^2 ≤ (z-R.η)*(z-R.k) := by
    rw [sq]
    have := sub_pos.mpr yz
    have := sub_pos.mpr ez
    gcongr
    · exact R.ey.le
    · exact R.kY.le
  have h₃ : (z-F.τ)^2 ≤ z^2 := by
    have := sub_pos.mpr tz
    gcongr; exact sub_le_self _ F.τp.le
  have hi := mul_le_mul (mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁))
    (mul_le_mul h₃ hl (F.L.nn zp.le) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (F.L.nn zp.le))
    (mul_nonneg ((sq_nonneg _).trans h₁) ((sq_nonneg _).trans h₂))
  have he := R.eval z
  rw [hx,zero_mul,zero_add] at he
  unfold Layout.S Layout.V Layout.R Layout.T cubic at he
  apply le_of_mul_le_mul_left _
    (mul_pos zp (mul_pos (mul_pos (sub_pos.mpr cz) (sub_pos.mpr dz))
      (mul_pos (sub_pos.mpr ez) (sub_pos.mpr kz))))
  linarith only [he,hi]

end Roots

end
end SPR.N8.Lower44
