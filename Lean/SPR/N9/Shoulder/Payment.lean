import SPR.N9.Shoulder.Basis

/-!
# Restoring the same early rate in the terminal mass inequality
-/

namespace SPR.N9.Shoulder

noncomputable section


open SPR.N8 SPR.N8.Stack
open ShortGap (rate allowance)

variable {A : Central.Data} (B : Model A) {l : ℝ}

theorem priced (hl : 0 ≤ l) (ha : l ≤ B.α) :
    B.χ' B.J * (1 + l / B.X * (B.Y - B.X)) < B.χ' B.U * B.χ' B.W := by
  have hx := B.Xp
  have he : l / B.X * (B.Y - B.X) = l * B.t := by
    have hr : B.Y - B.X = B.X * B.t := by rw [B.xt]; unfold Model.Y Model.X; ring
    rw [hr]
    field_simp
  have hc : B.cost = B.χ' B.U * B.χ' B.W := by
    unfold Model.cost Model.χ Model.χ' Model.U Model.W Model.X Model.Y
    ring_nf
  rw [← hc,← B.ex,he]
  have hp := B.ψpos A.xy (A.iv.trans A.vx)
  have hh := B.χpos A.xy A.yh
  have h₁ := mul_le_mul_of_nonneg_right ha B.tp.le
  have h₂ := B.ψle A.xy A.iv.le A.vx
  have h₃ := B.χle A.xy A.yh B.hG.le
  have ht : (1 + l * B.t) * B.base ≤ B.gross := by
    unfold Model.gross Model.base
    rw [← mul_assoc]
    have hh' := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hl B.tp.le)
    have hw := hp.trans_le h₂
    have hw' := add_pos one_pos (mul_pos B.αp B.tp)
    gcongr
  apply lt_of_mul_lt_mul_right _ B.bp'.le
  linarith only [B.middle,mul_le_mul_of_nonneg_left ht B.pp'.le]

theorem paid (hl : 0 ≤ l) (ha : l ≤ B.α) :
    B.k ^ 2 * B.W * (1 + l / B.X * (B.J - B.H) * ((B.J - B.X) / B.J)) <
      B.H + (B.J - B.H) * (1 - B.k ^ 2 / (1 - B.k ^ 2) * ((B.J - B.X) / B.J)) := by
  have hp := div_nonneg hl B.Xp.le
  have h₁ := product B.xy B.yh B.hj' B.upper B.lower hp (priced B hl ha)
  have h₂ := pow_lt_pow_left₀ B.paid' (mul_pos B.kp B.lap).le (by decide : 2 ≠ 0)
  rw [mul_pow,B.sqla] at h₂
  exact fund B.Xp B.xH B.hj' B.upper B.lower (sq_pos_of_pos B.kp)
    (pow_lt_one₀ B.kp.le B.kt (by decide)) hp B.length h₂ h₁

theorem partial_mass (hl : 0 ≤ l) (ha : l ≤ B.α) :
    B.frame.W * (1 + l / rate B.frame / (1 + B.frame.z)) ≤
      B.frame.V * (1 + B.frame.s / rate B.frame * ShortGap.rebate B.frame) := by
  have hp := B.Xp
  have hh := B.Hp
  have hv := B.vp
  have hf := B.fp
  have hj := sub_pos.mpr B.hj'
  have he : l / rate B.frame / (1 + B.frame.z) = l / B.X * (B.J - B.H) * ((B.J - B.X) / B.J) := by
    rw [← mul_one_div (l/_),ratio,actual_rate]
    field_simp
  have hs : B.frame.s / rate B.frame = (B.J - B.H) / B.H := by
    rw [actual_rate]
    change B.X / B.H / (B.X/_) = _
    field_simp
  let q := 1 - B.k ^ 2 / (1 - B.k ^ 2) * ((B.J - B.X) / B.J)
  have hr : q ≤ ShortGap.rebate B.frame := by
    rw [ShortGap.rebate,← mul_one_div (_/_) (1 + B.frame.z),ratio]
    exact le_max_right _ _
  rw [he,hs,B.fv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hr (div_pos hj hh).le) 1) (div_pos hv hp).le)
  have hb := paid B hl ha
  change _ < B.H + (B.J - B.H) * q at hb
  change B.W / B.F*_ ≤ _
  rw [B.ks] at hb
  field_simp at hb ⊢
  linarith only [hb]

theorem payment (hs : B.frame.m ≤ rate B.frame) (hl : 0 ≤ l) (ha : l ≤ B.frame.A) :
    B.frame.W ≤ allowance B.frame l := by
  have hp := div_nonneg (div_nonneg hl (ShortGap.positive B.frame).le)
    (add_pos one_pos B.frame.zp).le
  rw [allowance,le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hp)]
  have hu := div_le_div_of_nonneg_left B.frame.sp.le (ShortGap.mpos B.frame) hs
  exact (partial_mass B hl ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hu (le_max_left _ _)) 1) B.frame.vp.le)
end
end SPR.N9.Shoulder

