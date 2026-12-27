import SPR.N8.Estimate12.Basic

/-!
# The secant estimate at both late contacts
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Frame

variable (R : Frame)
def factor (t : ℝ) := R.j * (R.l - t) / (R.l * (R.j - t))
def cover := 1 - R.v * R.base.s * R.base.T
def segment (t : ℝ) := R.n * (R.h - t) / (R.n - t) * (1 - t * R.base.s)
def weight := R.v * (R.x - R.i) * (1 - R.ξ / R.x) / R.i

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem span_bound :
    R.j * (R.l - R.v) * (R.q - R.n) < R.δ * (R.l - R.j) * (R.q - R.v) := by
  have ha : (R.l - R.v) * (R.q - R.n) < (R.l - R.j) * (R.q - R.v) := by
    linarith only [H.span, mul_pos (sub_pos.mpr H.jp) (sub_pos.mpr H.vq)]
  rw [mul_assoc, mul_assoc R.δ]
  exact mul_lt_mul_of_pos (H.jp.trans H.pδ) ha H.jpos
    (mul_pos (sub_pos.mpr H.jl) (sub_pos.mpr H.vq))

theorem cover_v : 1 < R.factor R.v * R.cover := by
  have hj := sub_pos.mpr H.vj
  have hl := H.lp
  have hd := H.δp
  have hq := sub_pos.mpr H.vq
  change 1 < R.j * (R.l - R.v) / (R.l * (R.j - R.v))*
    (1 - R.v * (1 / R.δ) * ((R.q - R.n) / (R.q - R.v)))
  field_simp
  linarith only [mul_lt_mul_of_pos_right H.span_bound H.vp]

theorem cover_pos : 0 < R.cover :=
  pos_of_mul_pos_right (one_pos.trans H.cover_v)
    (div_pos (mul_pos H.jpos (sub_pos.mpr H.vl))
      (mul_pos H.lp (sub_pos.mpr H.vj))).le

theorem cover_x : 1 < R.factor R.x * R.cover := by
  refine H.cover_v.trans (mul_lt_mul_of_pos_right ?_ H.cover_pos)
  rw [Frame.factor, Frame.factor, div_lt_div_iff₀
    (mul_pos H.lp (sub_pos.mpr H.vj)) (mul_pos H.lp (sub_pos.mpr H.xj))]
  linarith only [mul_pos (mul_pos H.jpos H.lp) (mul_pos (sub_pos.mpr H.jl) (sub_pos.mpr H.vx))]

theorem sp : 0 < R.base.s := one_div_pos.mpr H.δp
theorem s1 : R.base.s < 1 := (div_lt_one H.δp).mpr (H.n1.trans H.nδ)
theorem xs : R.x * R.base.s < 1 := (mul_lt_of_lt_one_left H.sp H.x1).trans H.s1
theorem ep : 0 < R.base.e := div_pos H.ξp H.ip
theorem e1 : R.base.e < 1 := (div_lt_one H.ip).mpr H.ξi
theorem τ1 : 1 < R.τ := (lt_add_of_pos_right _ H.ep).trans H.first
theorem ξx : R.ξ < R.x := H.ξi.trans H.ix
theorem weight_pos : 0 < R.weight :=
  div_pos (mul_pos (mul_pos H.vp (sub_pos.mpr H.ix))
    (sub_pos.mpr ((div_lt_one H.xp).mpr H.ξx))) H.ip

end Valid

end
end SPR.N8.Estimate12
