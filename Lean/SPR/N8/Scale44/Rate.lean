import SPR.N8.Scale44.Room

/-!
# The common price of the third contact controls both remaining distances
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Early

variable {G : Geometry} (E : Early G)

include E

theorem linear :
    G.w * G.rate G.b * G.i < G.μ * G.alpha * (G.a - G.w) * G.b := by
  have hg := mul_pos G.wp (zero_lt_one.trans G.rate_gt)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr G.wb).le
  have he : G.i*(G.b-G.w) < (G.i-G.w)*G.b := by
    linarith only [mul_pos G.wp (sub_pos.mpr G.bi)]
  linarith only [mul_lt_mul_of_pos_left he hg,mul_lt_mul_of_pos_right E.main G.bp]

theorem rate :
    G.V ≤ G.alpha * G.μ / ((1 - G.μ) * (G.i / G.b) + G.i * G.μ) := by
  have hp := E.μp
  have hq := E.alpha_pos
  have hd := sub_pos.mpr G.mu1
  have ha := sub_pos.mpr G.a1
  have hw := sub_pos.mpr G.w1
  have hi := mul_lt_mul_of_pos_right E.linear G.bp
  have hl : G.w*(G.a*(1-G.μ)+G.b*G.μ)*G.i < G.μ*G.alpha*(G.a-G.w)*G.b^2 := by
    rw [← G.mu_eq]
    linarith only [hi]
  have hh := mul_pos (mul_pos (mul_pos G.wp G.bp) hp) G.ip
  have ht := mul_pos (mul_pos (mul_pos (mul_pos hp hq) G.wp) (sq_pos_of_pos G.bp)) ha
  unfold Geometry.V
  have hb := G.bp
  have h₁ := G.ip
  field_simp
  apply le_of_mul_le_mul_left _ G.ap
  linarith only [hl,mul_pos hh ha,ht]

theorem slope : G.F < G.μ * (1 + G.alpha / (G.i / G.b)) := by
  have hc := sub_pos.mpr (G.cb.trans G.ba)
  have hw := sub_pos.mpr G.wa
  have hb := G.bp
  have hi := G.ip
  have h₀ : G.U ≤ G.a*G.c/(G.a-G.c) := by
    rw [Geometry.U,div_le_div_iff₀ (sub_pos.mpr G.c1) hc]
    linarith only [mul_nonneg (sq_nonneg G.c) (sub_nonneg.mpr G.a1.le)]
  have h₁ : G.a*G.c/(G.a-G.c) < G.b*G.μ+G.b*G.rate G.b*(G.w/(G.a-G.w)) := by
    rw [G.mu_eq]
    field_simp
    linarith only [mul_lt_mul_of_pos_right E.chord_bound G.ap]
  have h₂ : G.rate G.b*(G.w/(G.a-G.w)) < G.μ*(G.alpha/(G.i/G.b)) := by
    field_simp
    linarith only [E.linear]
  rw [Geometry.F,div_lt_iff₀ hb]
  refine (h₀.trans_lt h₁).trans ?_
  linarith only [mul_lt_mul_of_pos_left h₂ hb]

theorem V₂ : G.V ≤ 2 := by
  have hw : G.w < G.a-G.w := by
    have he : G.μ*G.alpha < 1 :=
      (mul_lt_of_lt_one_right E.μp G.alpha1).trans G.mu1
    have hh := lt_mul_of_one_lt_right G.wp G.rate_gt
    apply lt_of_mul_lt_mul_right _ G.ip.le
    exact (mul_lt_mul_of_pos_right hh G.ip).trans (E.linear.trans
      ((mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left (sub_pos.mpr G.wa) he) G.bp).trans
        (mul_lt_mul_of_pos_left G.bi (sub_pos.mpr G.wa))))
  have ht : 1 < 2*(1-G.w) := by linarith only [hw,G.a1]
  rw [Geometry.V,div_le_iff₀ (mul_pos G.bp (sub_pos.mpr G.w1))]
  linarith only [G.wb,mul_lt_mul_of_pos_left ht G.bp]

end Early

end
end SPR.N8.Scale44
