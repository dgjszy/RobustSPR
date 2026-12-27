import SPR.N8.Scale44.Geometry

/-!
# The two independent factors of the first-root margin
-/

namespace SPR.N8.Scale44

open Polynomial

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

end
end SPR.N8.Scale44
