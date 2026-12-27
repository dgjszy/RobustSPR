import SPR.N9.Span.Payment
import SPR.N9.Span.Seventh

/-!
# The early quadratic if the late centre were inside the forbidden circle
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


open SPR.N8.Twin Tilt

variable (S : Prism.Split p)

theorem mass :
    S.A.val L.c * S.B.val L.c * ((L.u-L.c)*(L.v-L.c))^2 =
      ((L.c-L.a)*(L.c-L.b)*(L.x-L.c)*(L.y-L.c))^2 := by
  have he : L.Q.eval L.c = L.R.eval L.c :=
    (L.cross false L.cc).trans (L.cross true L.cc).symm
  rw [h.fitted S,L.lower_eval,L.lead] at he
  apply (mul_left_cancel₀ L.intercept_pos.ne')
  linear_combination he

theorem first_factor (hf : phi S.B L.d L.b < 0) :
    S.A.val L.a < 2*(L.a-S.A.m)*(L.c-L.a) := by
  have ha := h.pos (L.two_pos L.low)
  have hm := (between L.high.pos L.bd hf).2
  have hb := (S.above L.low.pos ha).2
  have hc := pos_of_mul_pos_right
    (pos_of_mul_pos_left ((S.equation _).symm ▸ ha :
      0 < p.coeff 4*S.A.val L.a*S.B.val L.a) hb.le) S.qp.le
  have hd := sub_pos.mpr L.ad
  have he : 2*(L.a-S.B.m)/S.B.val L.a < -(2/(L.d-L.a)) := by
    rw [← neg_div,div_lt_div_iff₀ hb hd]
    unfold phi Pair.val quad at hf
    unfold Pair.val quad
    linarith only [hf,mul_pos (sub_pos.mpr L.ab) (sub_pos.mpr hm)]
  have hh := half (L := L)
  have hr := h.log_start
  rw [rate S L.low.pos ha] at hr
  have hj := one_div_lt_one_div_of_lt hd (sub_lt_sub_right (L.dy.trans L.yj) L.a)
  have ht : 1 / (L.c-L.a) < 2*(L.a-S.A.m)/S.A.val L.a := by
    simp only [div_eq_mul_inv] at hr he hh hj ⊢
    linarith only [hr,he,hh,hj]
  rw [div_lt_div_iff₀ (sub_pos.mpr L.ac) hc,one_mul] at ht
  exact ht

theorem limited (hf : phi S.B L.d L.b < 0) :
    S.A.val L.c < (L.c-L.a)^2+4*(L.c-L.a)*(L.c-L.b) := by
  have hm := (between L.high.pos L.bd hf).2
  have hs : L.a-S.A.m < L.c-L.b := by
    linarith only [h.ordered S,hm,L.shorter,L.dy]
  have ht := h.first_factor S hf
  unfold Pair.val quad at ht ⊢
  linarith only [ht,mul_lt_mul_of_pos_right hs (sub_pos.mpr L.ac)]

end Residual

end
end SPR.N9.Span.Layout

