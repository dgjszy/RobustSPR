import SPR.N9.Fall.Order

/-!
# The same two zero readings in the physical reciprocal chart
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


theorem ratio_pos {x : ℝ} (hx : F.f ≤ x) : 0 < F.ratio x :=
  div_pos (mul_pos (mul_pos (mul_pos (F.lo.pos.trans_le hx)
    (sub_pos.mpr (F.cf.trans_le hx))) (sub_pos.mpr (F.df.trans_le hx)))
      (sub_pos.mpr (F.ηf.trans_le hx)))
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (F.rf.trans_le hx))
      (sub_pos.mpr (F.sf.trans_le hx))) (sub_pos.mpr (F.αf.trans_le hx)))
        (sub_pos.mpr (F.if₀.trans_le hx)))

def den (t : ℝ) := (t-F.r)*(t-F.s)*(t-F.α)*(t-F.i)
def num (t : ℝ) := t*(t-F.c)*(t-F.d)*(t-F.η)
def rising (t : ℝ) := (F.h-t)*(F.l-t)*(F.n-t)
def falling (t : ℝ) := (F.j-t)*(F.z-t)*(F.L-t)*(F.o-t)
def rate := (F.j*F.z*F.L*F.o)/(F.h*F.l*F.n)

theorem rate_pos : 0 < F.rate := by
  have hh := F.hi.pos.trans F.gh
  have hj := hh.trans F.hj
  exact div_pos (mul_pos (mul_pos (mul_pos hj (hj.trans (F.jl.trans F.lz)))
    (hh.trans F.hL)) ((hh.trans F.hn).trans (F.nW.trans F.Wo)))
    (mul_pos (mul_pos hh (hj.trans F.jl)) (hh.trans F.hn))

theorem den_pos {t : ℝ} (h : F.f ≤ t) : 0 < F.den t :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr (F.rf.trans_le h))
    (sub_pos.mpr (F.sf.trans_le h))) (sub_pos.mpr (F.αf.trans_le h)))
      (sub_pos.mpr (F.if₀.trans_le h))

theorem falling_pos {t : ℝ} (h : t ≤ F.g) : 0 < F.falling t := by
  have ht := h.trans_lt F.gh
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr (ht.trans F.hj))
    (sub_pos.mpr (ht.trans (F.hj.trans (F.jl.trans F.lz)))))
    (sub_pos.mpr (ht.trans F.hL))) (sub_pos.mpr (ht.trans (F.hn.trans (F.nW.trans F.Wo))))

theorem rising_pos {t : ℝ} (h : t ≤ F.g) : 0 < F.rising t := by
  have ht := h.trans_lt F.gh
  exact mul_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans (F.hj.trans F.jl))))
    (sub_pos.mpr (ht.trans F.hn))

private theorem recip {t y : ℝ} (h : 0 < t) (k : 0 < y) :
    t⁻¹ - y⁻¹ = (y-t)/(y*t) := by field_simp

theorem reflect {t : ℝ} (ht : 0 < t) (hg : t ≤ F.g) :
    F.rev.ratio t⁻¹ = F.rate * (F.rising t / F.falling t) := by
  change t⁻¹*(t⁻¹-F.l⁻¹)*(t⁻¹-F.h⁻¹)*(t⁻¹-F.n⁻¹) /
    ((t⁻¹-F.z⁻¹)*(t⁻¹-F.j⁻¹)*(t⁻¹-F.o⁻¹)*(t⁻¹-F.L⁻¹)) = _
  have hh := F.hi.pos.trans F.gh
  have hj := hh.trans F.hj
  have hl := hj.trans F.jl
  have hz := hl.trans F.lz
  have hL := hh.trans F.hL
  have hn := hh.trans F.hn
  have ho := hn.trans (F.nW.trans F.Wo)
  rw [recip ht hl,recip ht hh,recip ht hn,recip ht hz,recip ht hj,recip ht ho,recip ht hL]
  have hd := F.falling_pos hg
  unfold falling at hd
  have he := sub_pos.mpr (hg.trans_lt F.gh)
  have hz' := sub_pos.mpr ((hg.trans_lt F.gh).trans (F.hj.trans (F.jl.trans F.lz)))
  have hj' := sub_pos.mpr ((hg.trans_lt F.gh).trans F.hj)
  have ho' := sub_pos.mpr ((hg.trans_lt F.gh).trans (F.hn.trans (F.nW.trans F.Wo)))
  have hL' := sub_pos.mpr ((hg.trans_lt F.gh).trans F.hL)
  unfold rate rising falling
  field_simp

end Frame

end
end SPR.N9.Fall

