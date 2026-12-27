import SPR.N8.Chord445.Attenuation

/-!
# The two late factors in the third-contact price
-/

namespace SPR.N8.Early445

noncomputable section

open Scale44 Shared44 Projection445 Chord445

variable {G : Geometry} (E : Early G)

def alpha (G : Geometry) :=
  1-(G.i-G.w)*(rate G.w G.y+rate G.w G.l)

theorem rate_mono {x y w : ℝ} (hw : 0 < w) (hx : 0 < x) (h : x ≤ y) :
    rate w x ≤ rate w y := by
  have hy := hx.trans_le h
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem alpha_one (G : Geometry) : alpha G < 1 :=
  sub_lt_self _ (mul_pos (sub_pos.mpr G.wi) (add_pos (rp G.wp G.yp) (rp G.wp G.lp)))

include E

theorem toll :
    (G.i-G.w)*(G.a-G.c)*(G.w/G.a*G.rate G.w) < (G.c-G.w)*(G.a-G.w)*alpha G := by
  have hh := (div_lt_iff₀ (mul_pos (sub_pos.mpr G.wc) (sub_pos.mpr G.wa))).mp E.toll
  rw [mul_comm (_ - (_ - _)*_) ] at hh
  refine hh.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (add_le_add (rate_mono G.wp G.yp G.yK.le)
      (rate_mono G.wp G.lp G.lN)) (sub_pos.mpr G.wi).le) _)
      (mul_pos (sub_pos.mpr G.wc) (sub_pos.mpr G.wa)).le)

theorem positive : 0 < alpha G := pos_of_mul_pos_right
  ((mul_pos (mul_pos (sub_pos.mpr G.wi) (sub_pos.mpr (G.cb.trans G.ba)))
    (mul_pos (div_pos G.wp G.ap) (zero_lt_one.trans_le
      (G.rate_gt.le.trans G.rate_mono)))).trans (toll E))
    (mul_pos (sub_pos.mpr G.wc) (sub_pos.mpr G.wa)).le

theorem main :
    G.w * G.rate G.w * (G.i-G.w) ≤ G.μ * alpha G * (G.a-G.w) * (G.b-G.w) := by
  have ha := G.ap
  have hh := toll E
  field_simp at hh
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (G.cb.trans G.ba))
  linarith only [hh,mul_lt_mul_of_pos_right E.chord_bound
    (mul_pos (positive E) (sub_pos.mpr G.wa))]

theorem linear :
    G.w * G.rate G.w * G.i ≤ G.μ * alpha G * (G.a-G.w) * G.b := by
  have he : G.i*(G.b-G.w) < (G.i-G.w)*G.b := by
    linarith only [mul_pos G.wp (sub_pos.mpr G.bi)]
  have hw := zero_lt_one.trans_le (G.rate_gt.le.trans G.rate_mono)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr G.wb)
  linarith only [mul_lt_mul_of_pos_left he (mul_pos G.wp hw),
    mul_le_mul_of_nonneg_right (main E) G.bp.le]

end
end SPR.N8.Early445
