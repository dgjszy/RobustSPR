import SPR.N8.Scale44.Initial

/-!
# An upper bound on the available odd margin
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Geometry

variable (G : Geometry)

theorem mu_eq : G.b * G.rate G.b = G.a * (1 - G.μ) + G.b * G.μ := by
  have h := sub_pos.mpr G.ba
  unfold μ
  field_simp
  ring

theorem mu1 : G.μ < 1 := by
  rw [μ,div_lt_one (sub_pos.mpr G.ba)]
  linarith only [mul_lt_mul_of_pos_left G.rate_gt G.bp]

theorem alpha1 : G.alpha < 1 := sub_lt_self _ (div_pos
  (mul_pos (sub_pos.mpr G.wi) G.yp) (add_pos zero_lt_one (mul_pos G.wp G.yp)))

theorem room₁ :
    G.μ < 1 - G.q - (G.b + (G.a - G.b) * G.q) * (G.d - G.y) /
      ((1 + G.a * G.y) * (1 + G.b * G.d)) := by
  have ha := sub_pos.mpr G.ba
  have hb := G.bp
  have he := G.mu_eq
  rw [G.rate_eq,← mul_assoc] at he
  have hh := mul_lt_mul_of_pos_left G.tail_compare (mul_pos hb (zero_lt_one.trans G.head_gt))
  rw [he,G.tail_eq G.yp,G.head_eq] at hh
  rw [mul_div_assoc]
  have he' : G.b*(1+(G.a-G.b)*G.q/G.b) = G.b+(G.a-G.b)*G.q := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hb.ne']
  rw [he'] at hh
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [mul_div_assoc] at hh
  linarith only [hh]

theorem room₂ :
    1 - G.q - (G.b + (G.a - G.b) * G.q) * (G.d - G.y) /
      ((1 + G.a * G.y) * (1 + G.b * G.d)) =
      1 - G.H - (G.m - G.z * G.H) * (G.J - G.t) / (G.a + G.z * G.J) := by
  have u_0 := G.ap
  have u_1 := G.bp
  have u_2 := G.dp
  have u_3 := G.yp
  have u_4 := G.up
  have u_5 := G.Jpos
  have u_6 := G.zp
  have ht : G.u = (1+G.b*G.d)/(1+G.d) := by
    unfold u t
    field_simp
    ring
  have hj : G.l₀ = (1+G.b*G.y)/(1+G.y) := by
    unfold l₀ J
    field_simp
    ring
  unfold H m
  rw [ht,hj]
  unfold J t
  field_simp
  unfold a
  ring

theorem beta : G.μ < 1 - G.H - (G.m - G.z * G.H) * (G.J - G.t) / (G.a + G.z * G.J) :=
  G.room₁.trans_eq G.room₂

end Geometry

namespace Early

variable {G : Geometry} (E : Early G)

include E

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

end Early

end
end SPR.N8.Scale44
