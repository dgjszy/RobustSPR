import SPR.N9.Beam.Base

/-!
# Bringing the ratio at the second true odd root to the same scale
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def price (d t : ℝ) :=
  (P.L.a - P.L.r) / P.L.a * ((d - P.L.a) * (P.L.h - P.L.a) / (P.L.d - P.L.a)) *
    (fraction t P.L.c P.L.r P.L.s * ψ P.L.d d P.L.h t) * (t - P.L.ξ)

theorem old (t : ℝ) :
    P.price P.L.k t = (P.L.a - P.L.r) / P.L.a * P.L.J P.L.a * P.L.Z t * (t - P.L.ξ) := rfl

theorem raw_diff :
    (P.L.v - P.L.u) * ((P.L.c - P.L.a) / (P.L.s - P.L.a)) <
      P.price P.L.k P.L.v - P.price P.L.k P.L.u := by
  let R := P.L.Z P.L.v * (P.L.v - P.L.ξ) - P.L.Z P.L.u * (P.L.u - P.L.ξ)
  have hr : P.L.v - P.L.u < P.L.Y * R := by
    unfold R
    linarith only [P.L.above,P.L.below]
  have hp := pos_of_mul_pos_right ((sub_pos.mpr P.L.uv).trans hr) P.L.Y_pos.le
  have he := hr.trans (mul_lt_mul_of_pos_right P.L.ceiling hp)
  have hm := mul_lt_mul_of_pos_right he
    (div_pos (sub_pos.mpr P.L.ac) (sub_pos.mpr P.L.as))
  rw [P.old,P.old]
  refine hm.trans_eq ?_
  have hu := sub_pos.mpr P.L.as
  have hv := sub_pos.mpr P.L.ac
  unfold R
  field_simp

def relative (t : ℝ) := (P.L.B - P.L.a) / (P.L.k - P.L.a) * ((P.L.k - t) / (P.L.B - t))

set_option maxHeartbeats 550000 in
-- Collect all four denominator factors before cancelling the old pole.
theorem raise (t : ℝ) (ht : t < P.L.B) :
    P.price P.L.B t = P.relative t * P.price P.L.k t := by
  rw [price,price,ψ,ψ,relative]
  have ha := sub_pos.mpr P.L.ak
  have hk := sub_pos.mpr (ht.trans P.L.Bk)
  have hb := sub_pos.mpr ht
  have hh := sub_pos.mpr (ht.trans P.Bh)
  have hd := sub_pos.mpr P.L.ad
  have hp := P.L.ap
  field_simp

theorem rel_mono {x y : ℝ} (hx : x < y) (hy : y < P.L.B) :
    P.relative x < P.relative y := by
  apply mul_lt_mul_of_pos_left _ (div_pos (sub_pos.mpr (P.av.trans P.vB)) (sub_pos.mpr P.L.ak))
  rw [div_lt_div_iff₀ (sub_pos.mpr (hx.trans hy)) (sub_pos.mpr hy)]
  linarith only [mul_pos (sub_pos.mpr P.L.Bk) (sub_pos.mpr hx)]

theorem diff :
    (P.L.v - P.L.u) * ((P.L.c - P.L.a) / (P.L.s - P.L.a)) <
      P.price P.L.B P.L.v - P.price P.L.B P.L.u := by
  have hu := P.L.uv.trans P.vB
  have hm : 1 < P.relative P.L.u := by
    have hh := P.rel_mono P.L.au hu
    rwa [relative,div_mul_div_cancel₀ (sub_pos.mpr P.L.ak).ne',
      div_self (sub_pos.mpr (P.av.trans P.vB)).ne'] at hh
  have hp : 0 < P.price P.L.k P.L.v := by
    rw [P.old]
    exact mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr P.L.ra) P.L.ap)
      (P.L.J_pos P.L.ad)) (P.L.Z_pos P.L.sv P.L.vd)) (sub_pos.mpr P.L.ξv)
  have hq := mul_pos (sub_pos.mpr P.L.uv) (div_pos (sub_pos.mpr P.L.ac) (sub_pos.mpr P.L.as))
  rw [P.raise _ P.vB,P.raise _ hu]
  linarith only [P.raw_diff,mul_pos (sub_pos.mpr hm) (hq.trans P.raw_diff),
    mul_lt_mul_of_pos_right (P.rel_mono P.L.uv P.vB) hp]

end View

end
end SPR.N9.Beam

