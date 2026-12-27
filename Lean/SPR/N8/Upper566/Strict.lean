import SPR.N8.Upper566.EndRadius
import SPR.N8.Late566.Before

/-!
# Strict order at the second and third weak even roots
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem third : R.β < R.h ∧ R.h < R.N := by
  have hh := R.bx.trans R.xh
  have hc := R.cs.trans (R.sd.trans (R.dx.trans R.xh))
  have hd := R.dx.trans R.xh
  have hp := R.bp.trans hh
  have hL := Late566.PairPrice.positive V.radius hp (R.hj.trans R.jp)
  have h₁ : 0 < R.P R.L R.h := mul_pos (sq_pos_of_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_pos.mpr (R.ab.trans hh)).ne' (sub_pos.mpr hh).ne')
      (sub_neg.mpr R.hz).ne)) hL
  have h₂ : 0 < R.T R.h := mul_pos hp (mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr hc) (sub_neg.mpr hd)) (sub_pos.mpr R.hj))
  rw [V.upper, show R.X R.h = 0 by simp [Frame.X, Lower44.quartic], zero_mul, zero_add] at h₁
  have h₃ := pos_of_mul_pos_right (pos_of_mul_pos_right h₁ h₂.le) R.gp.le
  have he := sub_neg.mpr (R.eb.trans hh)
  unfold Frame.lowerOdd Lower44.cubic at h₃
  have hn : R.h < R.N := by
    by_contra! h
    exact h₃.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos he.le (sub_nonpos.mpr R.bh)) (sub_nonpos.mpr h))
  exact ⟨R.bh.lt_of_ne (by intro e; rw [e, sub_self, mul_zero, zero_mul] at h₃; exact h₃.false),
    hn⟩

theorem second : R.s ≤ R.A := by
  by_contra! h
  have hi := R.ifr.trans (R.fi.trans R.iA)
  have hb := R.sv.trans (R.vd.trans (R.dx.trans (R.xz.trans (R.zj.trans (R.jp.trans R.pB)))))
  have hp := R.bp.trans R.bs
  have hn : R.T R.s < 0 := mul_neg_of_pos_of_neg hp
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr R.cs) (sub_pos.mpr R.sd))
      (sub_pos.mpr (R.sd.trans (R.dx.trans (R.xh.trans R.hj)))))
  have hu : 0 < R.upperOdd R.s :=
    mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (hi.trans h)) (sub_neg.mpr h)) (sub_pos.mpr hb)
  have ht := V.top _ hp
  rw [Reading.K, V.upper, show R.X R.s = 0 by simp [Frame.X, Lower44.quartic],
    zero_mul, zero_add, ← V.odd] at ht
  linarith only [ht, mul_neg_of_neg_of_pos hn (mul_pos R.Gp hu)]

end Reading.Valid

end
end SPR.N8.Upper566
