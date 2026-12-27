import SPR.N9.Relay.Shadow

/-!
# Two positive residues give a monotone transformed difference
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def price₁ := T.q*(T.d-T.v)*(T.z-T.v)/(T.d*T.z*(T.q-T.v))
def price₂ := T.v*(T.q-T.d)*(T.z-T.q)/(T.d*T.z*(T.q-T.v))

theorem dq : T.d < T.q :=
  T.F.dk.trans (T.F.kh.trans (T.F.hn.trans (T.F.nW.trans T.Wq)))

theorem vq : T.v < T.q := T.F.vd.trans T.dq

theorem pos₁ : 0 < T.price₁ :=
  div_pos (mul_pos (mul_pos T.qp (sub_pos.mpr T.F.vd))
    (sub_pos.mpr (T.vq.trans T.qz)))
    (mul_pos (mul_pos T.dp T.zp) (sub_pos.mpr T.vq))

theorem pos₂ : 0 < T.price₂ :=
  div_pos (mul_pos (mul_pos T.vp (sub_pos.mpr T.dq)) (sub_pos.mpr T.qz))
    (mul_pos (mul_pos T.dp T.zp) (sub_pos.mpr T.vq))

def parts (t : ℝ) := T.price₁*((T.c-t)/(T.v-t)) + T.price₂*((T.c-t)/(T.q-t))

theorem parts_lt {x y : ℝ} (h : x < y) (hy : y < T.c) : T.parts y < T.parts x := by
  have hs {a : ℝ} (ha : T.c < a) : (T.c-y)/(a-y) < (T.c-x)/(a-x) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hy.trans ha)) (sub_pos.mpr (h.trans (hy.trans ha)))]
    linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ha)]
  exact add_lt_add (mul_lt_mul_of_pos_left (hs T.F.cv) T.pos₁)
    (mul_lt_mul_of_pos_left (hs (T.F.cv.trans T.vq)) T.pos₂)

theorem partial_sum {t : ℝ} (h : t < T.c) :
    (1-t/T.d)*(1-t/T.z)/((1-t/T.v)*(1-t/T.q)) =
    1+t*(T.price₁/(T.v-t)+T.price₂/(T.q-t)) := by
  have hv := sub_pos.mpr (h.trans T.F.cv)
  have hq := sub_pos.mpr (h.trans (T.F.cv.trans T.vq))
  have hp := sub_pos.mpr T.vq
  have hz := T.zp
  have hd := T.dp
  have hv' := T.vp
  have hq' := T.qp
  rw [show 1-t/T.v = (T.v-t)/T.v by field_simp,
      show 1-t/T.q = (T.q-t)/T.q by field_simp]
  unfold price₁ price₂
  field_simp
  ring

end Rows

end
end SPR.N9.Relay

