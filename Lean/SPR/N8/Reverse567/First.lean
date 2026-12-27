import SPR.N8.Reverse567.Rate

/-!
# The first two rows after cancelling the odd amplitudes
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

include H

set_option maxHeartbeats 600000 in
-- Cancel both true tails in the factorized z row.
/-- Restore z as a true positive contact, retaining both distances to η and c. -/
theorem Data.costZ :
    B.cost B.z < (B.r - B.z) * (B.s - B.z) * (1 - B.α / B.z) / ((B.c - B.z) * (B.η - B.z)) := by
  have dzc := sub_pos.mpr B.zc
  have dzη := sub_pos.mpr B.zη
  have dzA := sub_pos.mpr B.zA
  have dzh := sub_pos.mpr B.zh
  have dzl := sub_pos.mpr B.zl
  have dzY := sub_pos.mpr B.zY
  have dzO := sub_pos.mpr B.zO
  have dzr := sub_pos.mpr B.zr
  have dzs := sub_pos.mpr B.zs
  have dαz := sub_pos.mpr B.αz
  have ht := B.zp
  have hr := H.rowZ
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.lowE,Layout.lowH,
    Bool.false_eq_true,↓reduceIte] at hr
  have he : B.cost B.z = (B.r-B.z)*(B.s-B.z)*(1-B.α/B.z)/((B.c-B.z)*(B.η-B.z)) *
      ((B.i-B.z)/(B.A-B.z)) := by
    unfold cost
    field_simp
    linarith only [hr]
  rw [he]
  exact mul_lt_of_lt_one_right (by
    have hp := sub_pos.mpr ((div_lt_one B.zp).mpr B.αz)
    positivity) ((div_lt_one dzA).mpr (sub_lt_sub_right B.iA _))

set_option maxHeartbeats 800000 in
-- The a row carries all four even factors and the odd correction.
/-- Apply the shortfall before using the inequality between i and A. -/
theorem Data.costA :
    B.cost B.a <
      (B.a - B.r) * (B.s - B.a) * B.α * (B.ρ - B.a) / (B.a ^ 2 * (B.c - B.a) * (B.η - B.a)) := by
  have dac := sub_pos.mpr B.ac
  have daη := sub_pos.mpr B.aη
  have daA := sub_pos.mpr B.aA
  have dah := sub_pos.mpr B.ah
  have dal := sub_pos.mpr B.al
  have daY := sub_pos.mpr B.aY
  have daO := sub_pos.mpr B.aO
  have dra := sub_pos.mpr B.ra
  have das := sub_pos.mpr B.as
  have dαa := sub_pos.mpr B.αa
  have daρ := sub_pos.mpr B.aρ
  have dai := sub_pos.mpr B.ai
  have daπ := sub_pos.mpr B.aπ
  have daγ := sub_pos.mpr B.aγ
  have daδ := sub_pos.mpr (B.aγ.trans B.γδ)
  have ht := B.ap
  have hp := B.αp
  have hρ := B.ρp
  have hr := H.rowA
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.highE,Layout.lowH,
    Bool.false_eq_true,↓reduceIte] at hr
  have h₁ : B.cost B.a * (B.a*(B.c-B.a)*(B.η-B.a)*(B.A-B.a)*(B.Y-B.a)*(B.O-B.a)) =
      (B.a-B.r)*(B.s-B.a)*B.f*(B.ρ-B.a)*(B.π-B.a)*(B.γ-B.a)*(B.δ-B.a) := by
    apply mul_left_cancel₀ (mul_pos dah dal).ne'
    unfold cost
    field_simp
    linarith only [hr]
  have h₂ : B.f*(B.π-B.a)*(B.γ-B.a)*(B.δ-B.a)*B.a <
      B.α*(B.A-B.a)*(B.Y-B.a)*(B.O-B.a) := by
    have h₁' := mul_lt_mul_of_pos_left B.aρ (mul_pos (mul_pos (mul_pos B.fp daπ) daγ) daδ)
    have h₂' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (sub_lt_sub_right B.iA B.a) B.αp) daY) daO
    exact h₁'.trans (H.shortfall.trans h₂')
  apply lt_of_mul_lt_mul_right _ (show 0 < B.a*(B.c-B.a)*(B.η-B.a)*(B.A-B.a)*
    (B.Y-B.a)*(B.O-B.a) by positivity).le
  rw [h₁]
  field_simp
  linarith only [h₂]

end Frame

end
end SPR.N8.Reverse567
