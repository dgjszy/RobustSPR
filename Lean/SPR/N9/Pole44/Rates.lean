import SPR.N9.Pole44.Coord

/-!
# Early room and rates including the Laurent allowance
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 Polynomial

namespace Start

variable {G : Geometry} (E : Start G)

include E

theorem chord_bound : G.a * (G.c - G.w) < (G.b - G.w) * (G.a - G.c) * G.μ := by
  have ha := G.ap
  have hw := sub_pos.mpr G.wa
  have hc := sub_pos.mpr (G.cb.trans G.ba)
  have hb := sub_pos.mpr G.ba
  have hh := E.chord
  field_simp at hh
  unfold Geometry.μ
  field_simp
  linarith only [hh]

theorem μp : 0 < G.μ := pos_of_mul_pos_right
  ((mul_pos G.ap (sub_pos.mpr G.wc)).trans E.chord_bound)
  (mul_pos (sub_pos.mpr G.wb) (sub_pos.mpr (G.cb.trans G.ba))).le

theorem alpha_bound :
    (G.i - G.w) * (G.a - G.c) * (G.w / G.a * G.rate G.b) / ((G.c - G.w) * (G.a - G.w)) <
      allowance G := by
  have h₁ := sub_pos.mpr G.wi
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := sub_pos.mpr G.wa
  have u_0 := G.Kp
  have u_1 := G.Np
  have u_2 := G.yp
  have u_3 := G.wp
  have u_4 := G.ap
  refine lt_trans (lt_of_le_of_lt ?_ E.toll) ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left G.rate_mono (by positivity)) (by positivity)) (by positivity)
  unfold allowance Geometry.alpha
  apply add_lt_add_left
  rw [mul_div_assoc]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ h₁
  refine lt_trans ?_ (lt_add_of_pos_right _ (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [G.yK]

theorem alpha_pos : 0 <
      allowance G := by
  have h₁ := sub_pos.mpr G.wi
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := sub_pos.mpr G.wa
  have h₅ := zero_lt_one.trans G.rate_gt
  have u_0 := G.wp
  have u_1 := G.ap
  exact lt_trans (by positivity) E.alpha_bound

theorem main :
    G.w * G.rate G.b * (G.i - G.w) < G.μ * allowance G * (G.a - G.w) * (G.b - G.w) := by
  have h₁ := sub_pos.mpr G.wa
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := G.ap
  have hh := E.alpha_bound
  field_simp at hh
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [hh,mul_lt_mul_of_pos_right E.chord_bound (mul_pos E.alpha_pos h₁)]

theorem q1 : G.q < 1 := by
  have h₁ := E.μp
  have h₂ : G.rhead G.b < G.rate G.b := by
    rw [G.rate_eq]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans G.head_gt) (G.tail_gt.trans G.tail_compare)
  rw [G.head_eq] at h₂
  have h₃ := mul_lt_mul_of_pos_left h₂ G.bp
  rw [mul_add,mul_one,mul_div_cancel₀ _ G.bp.ne',G.mu_eq] at h₃
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr G.ba).le
  linarith only [h₃,mul_pos (sub_pos.mpr G.ba) h₁]

theorem offset : G.z * G.H < G.m := by
  have hl : G.l₀ < 1 := by
    unfold Geometry.l₀
    linarith only [mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr G.J1)]
  unfold Geometry.H Geometry.m
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right G.up]
  exact (mul_lt_of_lt_one_right G.zp
    ((mul_lt_of_lt_one_right G.qp hl).trans E.q1)).trans G.zb

theorem room : G.μ < 1 - G.H - (G.m - G.z * G.H) * (G.J - G.t) := by
  have h := mul_pos (sub_pos.mpr E.offset) (sub_pos.mpr G.tj)
  have ht := add_pos G.ap (mul_pos G.zp G.Jpos)
  have hl : G.a+G.z*G.J < 1 := by
    linarith only [G.az,mul_lt_of_lt_one_right G.zp G.J1]
  exact G.beta.trans (sub_lt_sub_left ((lt_div_iff₀ ht).mpr (mul_lt_of_lt_one_right h hl)) _)

theorem muH : G.μ + G.H < 1 := by
  linarith only [E.room,mul_pos (sub_pos.mpr E.offset) (sub_pos.mpr G.tj)]

theorem linear :
    G.w * G.rate G.b * G.i < G.μ * allowance G * (G.a - G.w) * G.b := by
  have hg := mul_pos G.wp (zero_lt_one.trans G.rate_gt)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr G.wb).le
  have he : G.i*(G.b-G.w) < (G.i-G.w)*G.b := by
    linarith only [mul_pos G.wp (sub_pos.mpr G.bi)]
  linarith only [mul_lt_mul_of_pos_left he hg,mul_lt_mul_of_pos_right E.main G.bp]

theorem rate :
    G.V ≤ allowance G * G.μ / ((1 - G.μ) * (G.i / G.b) + G.i * G.μ) := by
  have hp := E.μp
  have hq := E.alpha_pos
  have hd := sub_pos.mpr G.mu1
  have ha := sub_pos.mpr G.a1
  have hw := sub_pos.mpr G.w1
  have hi := mul_lt_mul_of_pos_right E.linear G.bp
  have hl : G.w*(G.a*(1-G.μ)+G.b*G.μ)*G.i < G.μ*allowance G*(G.a-G.w)*G.b^2 := by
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

theorem slope : G.F < G.μ * (1 + allowance G / (G.i / G.b)) := by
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
  have h₂ : G.rate G.b*(G.w/(G.a-G.w)) < G.μ*(allowance G/(G.i/G.b)) := by
    field_simp
    linarith only [E.linear]
  rw [Geometry.F,div_lt_iff₀ hb]
  refine (h₀.trans_lt h₁).trans ?_
  linarith only [mul_lt_mul_of_pos_left h₂ hb]

theorem near : G.z ≤ G.u * G.l₀ / (1 - G.t * G.J) := by
  rw [le_div_iff₀ G.lower_pos]
  have hh := mul_lt_mul_of_pos_left E.price G.zp
  have h := mul_lt_mul_of_pos_right (hh.trans G.m0z) (mul_pos G.up G.lp')
  rw [mul_assoc,G.L_eq,one_mul] at h
  exact (mul_le_mul_of_nonneg_left G.lower_ge G.zp.le).trans h.le

theorem cost : G.L + G.q / G.b * (1 + (G.a - G.b) * G.L) ≤ G.B ^ 2 / G.z := by
  have h : G.z*(G.m0+G.q/G.b*(1+(G.a-G.b)*G.m0)) < G.B :=
    sub_pos.mp (G.offset_identity.trans_gt
      (mul_pos (mul_pos G.zp G.m0p) (sub_pos.mpr G.B1)))
  rw [le_div_iff₀ G.zp,mul_comm _ G.z]
  have hs : G.B ≤ G.B^2 := by rw [pow_two]; exact le_mul_of_one_le_left G.Bp.le G.B1.le
  refine le_trans ?_ (h.le.trans hs)
  exact mul_le_mul_of_nonneg_left (add_le_add E.price.le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left E.price.le (sub_nonneg.mpr G.ba.le)) _)
    (div_pos G.qp G.bp).le)) G.zp.le

theorem g₃ : (1 - G.i) * (G.lower + G.H * G.top / G.b) ≤ G.g * G.i := by
  have h := mul_le_mul_of_nonneg_right E.cost (sq_nonneg G.l₀)
  rw [G.g_balance] at h
  have hh := le_mul_of_one_le_right (G.lower_pos.le.trans G.lower_ge)
    ((one_le_div G.up).mpr G.ul.le)
  refine (mul_le_mul_of_nonneg_left ((add_le_add_left hh _).trans h)
    (sub_nonneg.mpr G.i1.le)).trans_eq ?_
  have hi := G.ip
  unfold Geometry.g Geometry.amp
  field_simp

end Start
end
end SPR.N9.Pole44
