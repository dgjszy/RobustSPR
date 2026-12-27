import SPR.N9.Wide.Geometry

/-!
# The two monotone factors and positive initial allowance from Scale44
-/
namespace SPR.N9.Wide
noncomputable section

namespace Geometry

variable (G : Geometry)

def rhead (v : ℝ) := (1-v)/G.z*((G.s-G.a)/(G.s-v))
def rtail (v t : ℝ) := (1+v*t)/(1+G.a*t)*((1+G.a*G.d)/(1+v*G.d))

theorem rate_eq (v : ℝ) : G.rate v = G.rhead v * G.rtail v G.h := by
  unfold rate rhead rtail
  ring

theorem head_eq : G.rhead G.b = 1 + (G.a - G.b) * G.q / G.b := by
  have hz := G.zp
  have hb := G.bp
  have hs := sub_pos.mpr G.bs
  unfold rhead q
  field_simp
  unfold a
  ring

theorem head_gt : 1 < G.rhead G.b := by
  rw [G.head_eq]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr G.ba) G.qp) G.bp)

theorem tail_eq {t : ℝ} (ht : 0 < t) :
    G.rtail G.b t = 1 + (G.a - G.b) * (G.d - t) / ((1 + G.a * t) * (1 + G.b * G.d)) := by
  have u_0 := G.ap
  have u_1 := G.bp
  have u_2 := G.dp
  unfold rtail
  field_simp
  ring

theorem tail_gt : 1 < G.rtail G.b G.y := by
  rw [G.tail_eq G.yp]
  have u_0 := G.ap
  have u_1 := G.bp
  have u_2 := G.dp
  have u_3 := G.yp
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr G.ba) (sub_pos.mpr G.yd))
    (by positivity))

theorem tail_compare : G.rtail G.b G.y < G.rtail G.b G.h := by
  have u_0 := G.ap
  have u_1 := G.bp
  have u_2 := G.dp
  have u_3 := G.yp
  have u_4 := G.hp
  unfold rtail
  apply mul_lt_mul_of_pos_right _ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr G.ba) (sub_pos.mpr G.hy)]

theorem rate_gt : 1 < G.rate G.b := by
  rw [G.rate_eq]
  exact G.head_gt.trans (lt_mul_of_one_lt_right (zero_lt_one.trans G.head_gt)
    (G.tail_gt.trans G.tail_compare))

theorem rate_mono : G.rate G.b ≤ G.rate G.w := by
  have hs := sub_pos.mpr G.as'
  have ht := sub_pos.mpr G.bs
  have hu := sub_pos.mpr G.ws
  have hz := G.zp
  have he : G.rhead G.b ≤ G.rhead G.w := by
    unfold rhead
    rw [div_mul_div_comm,div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (mul_pos hs hz) (mul_pos (sub_pos.mpr G.wb) (sub_pos.mpr G.s1))]
  have hi : G.rtail G.b G.h ≤ G.rtail G.w G.h := by
    have u_0 := G.ap
    have u_1 := G.bp
    have u_2 := G.wp
    have u_3 := G.hp
    have u_4 := G.dp
    unfold rtail
    field_simp
    linarith only [mul_pos (sub_pos.mpr G.wb) (sub_pos.mpr (G.hy.trans G.yd))]
  rw [G.rate_eq,G.rate_eq]
  exact mul_le_mul he hi (zero_lt_one.trans (G.tail_gt.trans G.tail_compare)).le
    ((zero_lt_one.trans G.head_gt).le.trans he)

end Geometry

namespace Early

variable {G : Geometry} (E : Early G)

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
      G.alpha := by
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
  unfold Geometry.alpha
  rw [mul_div_assoc]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ h₁
  refine lt_trans ?_ (lt_add_of_pos_right _ (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [G.yK]

theorem alpha_pos : 0 <
      G.alpha := by
  have h₁ := sub_pos.mpr G.wi
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := sub_pos.mpr G.wa
  have h₅ := zero_lt_one.trans G.rate_gt
  have u_0 := G.wp
  have u_1 := G.ap
  exact lt_trans (by positivity) E.alpha_bound

theorem main :
    G.w * G.rate G.b * (G.i - G.w) < G.μ * G.alpha * (G.a - G.w) * (G.b - G.w) := by
  have h₁ := sub_pos.mpr G.wa
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := G.ap
  have hh := E.alpha_bound
  field_simp at hh
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [hh,mul_lt_mul_of_pos_right E.chord_bound (mul_pos E.alpha_pos h₁)]

end Early

end
end SPR.N9.Wide
