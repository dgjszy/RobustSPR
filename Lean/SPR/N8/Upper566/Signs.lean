import SPR.N8.Upper566.Spectra
import SPR.N8.Bridge115.Half

/-!
# Strict signs of the interpolated upper and lower spectra
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem below (t : ℝ) :
    R.S t = R.X t * R.lo t + R.T t * (R.g * R.lowerOdd t) := by
  rw [Reading.S, V.upper, ← V.even]
  ring

theorem startSign : R.hi R.τ ≤ R.width R.τ := by
  rw [← V.even]
  have ha := R.head.trans (R.ra.trans (R.ab.trans R.bi))
  have hn : R.lo R.τ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr R.first) (sub_pos.mpr ha)) (sub_pos.mpr (ha.trans (R.ix.trans R.xk))))
      (sub_pos.mpr (ha.trans (R.ix.trans R.xn)))
  linarith only [hn]

theorem fourthSign : R.width R.x < R.hi R.x := by
  rw [← V.even]
  have hp : 0 < R.lo R.x := mul_pos (mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr (R.first.trans (R.head.trans (R.ra.trans (R.ab.trans R.bx)))))
    (sub_neg.mpr R.ix)) (sub_pos.mpr R.xk)) (sub_pos.mpr R.xn)
  exact sub_lt_self _ hp

theorem late {t : ℝ} (ht : R.z < t) : 0 < R.S t := by
  have hp := R.zp.trans ht
  rcases lt_or_ge t R.l with hl | hl
  · have hs := R.sd.trans (R.dx.trans (R.xz.trans ht))
    have hx : R.X t < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.ra.trans (R.ab.trans (R.bs.trans hs)))) (sub_neg.mpr hs))
        (sub_neg.mpr (R.hz.trans ht))) (sub_pos.mpr hl)
    have hn : 0 ≤ R.P R.L t := mul_nonneg (sq_nonneg _) (R.L.nn hp.le)
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hx
      (mul_pos R.ep (R.ew.pos _ hp))).trans_le hn)
  · have hj := R.jl.trans_le hl
    have hd := R.dx.trans (R.xh.trans (R.hj.trans hj))
    have hn : R.T t < 0 := mul_neg_of_pos_of_neg hp
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.cs.trans (R.sd.trans hd))) (sub_neg.mpr hd)) (sub_neg.mpr hj))
    have hu := V.left _ hp
    rw [Reading.Q] at hu
    linarith only [hu, mul_neg_of_neg_of_pos hn
      (show 0 < R.gap t from mul_pos R.op (R.dw.pos _ hp))]

theorem initial : 0 < R.S 0 := by
  rw [V.below, show R.T 0 = 0 by simp [Frame.T], zero_mul, add_zero]
  have hi := R.bp.trans R.bi
  have hh := hi.trans (R.ix.trans R.xh)
  exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr R.rp) (sub_pos.mpr (R.bp.trans R.bs)))
    (sub_pos.mpr hh)) (sub_pos.mpr (hh.trans (R.hj.trans R.jl)))) (mul_pos
      (mul_pos (mul_pos (sub_pos.mpr R.pos) (sub_pos.mpr hi))
      (sub_pos.mpr (hi.trans (R.ix.trans R.xk)))) (sub_pos.mpr (hi.trans (R.ix.trans R.xn))))

end Reading.Valid

end
end SPR.N8.Upper566
