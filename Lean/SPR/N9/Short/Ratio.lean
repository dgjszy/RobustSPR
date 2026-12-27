import SPR.N9.Short.Anchors

/-!
# The early factors strictly decrease across the two weak roots
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Gain

noncomputable section

variable (L : Layout 5)


theorem anchor_c : 0 < L.anchor L.c := by
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr L.ac) (sub_pos.mpr L.bc)) (sub_pos.mpr L.cx₅))
    (mul_pos_of_neg_of_neg (sub_neg.mpr L.cu) (sub_neg.mpr L.cv))

theorem anchor_d : 0 < L.anchor L.d :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr L.ad) (sub_pos.mpr L.bd)) (sub_pos.mpr L.dx))
    (mul_pos (sub_pos.mpr L.ud) (sub_pos.mpr L.vd))

theorem cost_c : 0 < L.cost L.c :=
  mul_pos L.anchor_c (div_pos (sub_pos.mpr L.bc) (sub_pos.mpr L.αc))

theorem cost_d : 0 < L.cost L.d :=
  mul_pos L.anchor_d (div_pos (sub_pos.mpr L.bd) (sub_pos.mpr L.αd))

theorem anchor_lt : L.anchor L.c < L.anchor L.d := by
  obtain ⟨p,h⟩ := L.extract
  have hc : 0 < Pole.value p L.y L.c :=
    div_pos (h.pos (L.pos_c true)) (Pole.poles_pos L.cp L.cy₅)
  have he := (mul_lt_mul_of_pos_left L.cd hc).trans (mul_lt_mul_of_pos_right h.increase L.dp)
  rw [h.value_eq L.cc L.cp L.cu.ne L.cv.ne L.cx₅,h.value_eq L.dd L.dp L.ud.ne' L.vd.ne' L.dx,
    line,line] at he
  exact lt_of_pow_lt_pow_left₀ (n := 2) L.anchor_d.le
    ((mul_lt_mul_iff_right₀ L.intercept_pos).mp he)

theorem cost_lt : L.cost L.c < L.cost L.d := by
  have hh : (L.c-L.b)/(L.c-L.α) < (L.d-L.b)/(L.d-L.α) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr L.αc) (sub_pos.mpr L.αd)]
    linarith only [mul_pos (sub_pos.mpr L.cd) (sub_pos.mpr L.αb)]
  exact (mul_lt_mul_of_pos_left hh L.anchor_c).trans (mul_lt_mul_of_pos_right L.anchor_lt
    (div_pos (sub_pos.mpr L.bd) (sub_pos.mpr L.αd)))

theorem pay_c : 0 < L.pay L.c :=
  div_pos (mul_pos (pair_pos (L.cd.trans L.dh) L.hy L.yl)
    (pair_pos L.cγ L.γy L.yζ)) (sub_pos.mpr L.cx₅)

theorem pay_d : 0 < L.pay L.d :=
  div_pos (mul_pos (pair_pos L.dh L.hy L.yl)
    (pair_pos L.dγ L.γy L.yζ)) (sub_pos.mpr L.dx)

theorem ratio_c : (L.c - L.r) / (L.c - L.a) < L.earlyRatio L.c := by
  have h₁ : 1 < (L.c-L.s)/(L.c-L.v) := by
    rw [← neg_sub L.s L.c,← neg_sub L.v L.c,neg_div_neg_eq,one_lt_div (sub_pos.mpr L.cv)]
    exact sub_lt_sub_right L.vs _
  have h₂ : 1 < (L.c-L.β)/(L.c-L.u) := by
    rw [← neg_sub L.β L.c,← neg_sub L.u L.c,neg_div_neg_eq,one_lt_div (sub_pos.mpr L.cu)]
    exact sub_lt_sub_right (L.ui.trans L.iβ) _
  rw [earlyRatio,mul_assoc]
  exact lt_mul_of_one_lt_right (div_pos (sub_pos.mpr L.rc) (sub_pos.mpr L.ac))
    (one_lt_mul_of_lt_of_le h₁ h₂.le)

theorem ratio_d : 0 < L.earlyRatio L.d ∧ L.earlyRatio L.d < (L.c-L.r)/(L.c-L.a) := by
  have h₁ := div_pos (sub_pos.mpr (L.rc.trans L.cd)) (sub_pos.mpr L.ad)
  have h₂ := div_pos (sub_pos.mpr L.sd) (sub_pos.mpr L.vd)
  have h₃ := div_pos (sub_pos.mpr L.βd) (sub_pos.mpr L.ud)
  have h₄ : (L.d-L.s)/(L.d-L.v) < 1 :=
    (div_lt_one (sub_pos.mpr L.vd)).mpr (sub_lt_sub_left L.vs _)
  have h₅ : (L.d-L.β)/(L.d-L.u) < 1 :=
    (div_lt_one (sub_pos.mpr L.ud)).mpr (sub_lt_sub_left (L.ui.trans L.iβ) _)
  refine ⟨mul_pos (mul_pos h₁ h₂) h₃,?_⟩
  apply lt_trans (mul_lt_of_lt_one_right (mul_pos h₁ h₂) h₅)
  apply lt_trans (mul_lt_of_lt_one_right h₁ h₄)
  rw [div_lt_div_iff₀ (sub_pos.mpr L.ad) (sub_pos.mpr L.ac)]
  linarith only [mul_pos (sub_pos.mpr L.ra) (sub_pos.mpr L.cd)]


end
end SPR.N9.Short.Layout



