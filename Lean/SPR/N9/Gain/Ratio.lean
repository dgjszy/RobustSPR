import SPR.N9.Gain.Anchors
import SPR.N9.Horizontal.Pole

/-!
# The early factors strictly decrease across the two weak roots
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain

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

theorem lines : L.line L.c < L.line L.d :=
  add_lt_add_left (mul_lt_mul_of_pos_left L.cd L.lower_pos) _

theorem anchor_lt : L.anchor L.c < L.anchor L.d := by
  obtain ⟨p,h⟩ := L.extract
  have he : L.d * Tilt.N p L.y L.c < L.c * Tilt.N p L.y L.d := by
    have hv := h.pole_increase
    rw [Pole.value,Pole.value,Pole.eval_poles,Pole.eval_poles,
      div_lt_div_iff₀ (mul_pos L.cp (sq_pos_of_pos (sub_pos.mpr L.cy₅)))
        (mul_pos L.dp (sq_pos_of_pos (sub_pos.mpr L.dy₅)))] at hv
    rw [Tilt.N,Tilt.N,← mul_div_assoc,← mul_div_assoc,
      div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr L.cy₅)) (sq_pos_of_pos (sub_pos.mpr L.dy₅))]
    linarith only [hv]
  rw [h.value_eq L.cc L.cu.ne L.cv.ne L.cx₅,h.value_eq L.dd L.ud.ne' L.vd.ne' L.dx,
    ← mul_assoc,← mul_assoc] at he
  have hx : L.c * L.line L.d < L.d * L.line L.c := by
    unfold line
    linarith only [mul_pos L.intercept_pos (sub_pos.mpr L.cd)]
  by_contra! hh
  have ht := mul_le_mul hx.le (pow_le_pow_left₀ L.anchor_d.le hh 2)
    (sq_nonneg _) (mul_pos L.dp (L.line_pos L.cp)).le
  exact he.not_ge ht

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
end SPR.N9.Crown.Layout


