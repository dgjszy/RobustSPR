import SPR.N9.SingleEnclosure.Domain

/-!
# Recover the root c without dividing by an interval endpoint

For L=1−c, x=1−a, h=1 + o and y=σ(1−η) we have L(xh + y)=xy.
We use this equality even if a lower bound on x or y is zero.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale
variable (t : Layout)

def span := t.σ * (1 - t.η)

theorem span_pos : 0 < span t := mul_pos t.sigp (sub_pos.mpr t.ew)
theorem span_le (h : Laws t) : span t ≤ 1 :=
  mul_le_one₀ h.σ1.le (sub_pos.mpr t.ew).le (sub_le_self _ t.ep.le)

theorem harmonic :
    (1 - t.c) * ((1 - t.a) * (1 + t.o) + span t) = (1 - t.a) * span t := by
  have hp := sub_pos.mpr (t.ab.trans t.bc)
  have he := sub_pos.mpr t.ew
  have hh : (1 - t.a) * (1 + t.o) = t.s - t.a := by linarith only [o_mul t]
  rw [hh,span,Layout.σ]
  field_simp
  ring

theorem cover : (1 - t.c) * (1 + t.o) ≤ span t := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr t.aw)).mp
  linarith only [harmonic t,mul_pos (sub_pos.mpr t.cw) (span_pos t)]

theorem half_c (h : Laws t) : 1 / 2 ≤ t.c := by
  have hp := mul_nonneg (sub_pos.mpr (t.ab.trans t.bc)).le
    (sub_nonneg.mpr (span_le t h))
  have he := mul_nonneg (mul_pos (sub_pos.mpr t.cw) (sub_pos.mpr t.aw)).le t.op.le
  have hm := mul_nonneg (sub_pos.mpr t.cw).le t.ap.le
  linarith only [harmonic t,hp,he,hm,mul_pos t.ap t.cp]

theorem larger {x y z : ℝ} (hx : 1 - t.a ≤ x) (hy : span t ≤ y) (hz : z ≤ 1 + t.o) :
    (1 - t.c) * (x * z + y) ≤ x * y := by
  have ha := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (cover t))
  have hb := mul_nonneg (sub_nonneg.mpr ((sub_le_sub_left (t.ab.trans t.bc).le 1).trans hx))
    (sub_nonneg.mpr hy)
  have hc := mul_nonneg (mul_pos (sub_pos.mpr t.cw)
    ((sub_pos.mpr t.aw).trans_le hx)).le (sub_nonneg.mpr hz)
  linarith only [harmonic t,ha,hb,hc]

theorem smaller {x y z : ℝ} (h₁ : 0 ≤ x) (h₂ : 0 ≤ y)
    (hx : x ≤ 1 - t.a) (hy : y ≤ span t) (hz : 1 + t.o ≤ z) :
    x * y ≤ (1 - t.c) * (x * z + y) := by
  have hc := mul_nonneg (mul_nonneg (sub_pos.mpr t.cw).le h₁) (sub_nonneg.mpr hz)
  rcases le_total x (1 - t.c) with h|h
  · linarith only [mul_le_mul_of_nonneg_right h h₂,
      mul_nonneg (mul_nonneg (sub_pos.mpr t.cw).le h₁) ((add_pos one_pos t.op).le.trans hz)]
  have ha := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (cover t))
  have hb := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
  linarith only [harmonic t,ha,hb,hc]

end SPR.N9.SingleEnclosure
end
