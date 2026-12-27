import SPR.N9.Floor.Squeeze

/-!
# Complete the normalized obstruction using the original chord
-/
namespace SPR.N9.Floor.Data
noncomputable section
variable (P : Data)

theorem chord : P.h / (P.E - P.h) + P.h / (P.U - P.h) -
    P.h / (P.U - P.h + P.d) < 1 := by
  have hU := sub_pos.mpr P.hu
  have hx := sub_pos.mpr P.hX
  have hd := P.dp
  have hC := sub_pos.mpr (P.hX.trans P.XC)
  have h : 1 / (P.U - P.h) - 1 / (P.U - P.h + P.d) <
      (P.C - P.X) / ((P.X - P.h) * (P.C - P.h)) := by
    have h₁ : P.d / ((P.U - P.h) * (P.U - P.h + P.d)) <
        (P.C - P.X) / ((P.U - P.h) * (P.U - P.h + (P.C - P.X))) := by
      have hp := add_pos hU (sub_pos.mpr P.XC)
      rw [div_lt_div_iff₀ (mul_pos hU (add_pos hU hd)) (mul_pos hU hp)]
      linarith only [mul_pos (sub_pos.mpr P.small_d) (pow_pos hU 2)]
    have h₂ := div_le_div_of_nonneg_left (sub_pos.mpr P.XC).le (mul_pos hx hC)
      (mul_le_mul (sub_le_sub_right P.XU.le P.h)
        (show P.C - P.h ≤ P.U - P.h + (P.C - P.X) by linarith only [P.XU]) hC.le hU.le)
    rw [show 1 / (P.U - P.h) - 1 / (P.U - P.h + P.d) =
        P.d / ((P.U - P.h) * (P.U - P.h + P.d)) by
      have hp := add_pos hU hd
      field_simp
      ring]
    exact h₁.trans_le h₂
  rw [div_eq_mul_one_div P.h,div_eq_mul_one_div P.h (P.U - P.h),
    div_eq_mul_one_div P.h (P.U - P.h + P.d)]
  linarith only [mul_lt_mul_of_pos_left h P.hp,P.price]

theorem limit : P.h * P.e < P.r * P.U := by
  have h := one_div_lt_one_div_of_lt P.Xp P.XU
  have hi : 1 / P.U - 1 / P.E < 1 / P.h - 1 := by linarith only [P.inv,h]
  have hu := P.Up
  have he := P.Ep
  have hh := P.hp
  unfold r e
  field_simp at hi ⊢
  linarith only [hi]

include P in
/-- No simultaneous solution of the normalized five comparisons. -/
theorem impossible : False := by
  apply Bend.Terminal.impossible
    ⟨P.h,P.q,P.U,P.E,P.e,P.K,P.d,P.hp,P.h1,div_pos (sub_pos.mpr P.hu) P.hp,
     P.U1,P.UE,P.ep,P.Kp,P.dp,?_,P.loss,P.rate,?_,P.priceK,P.chord,P.limit⟩
  · rw [q,mul_add,mul_one,mul_div_cancel₀ _ P.hp.ne']
    ring
  rw [d,div_mul_cancel₀ _ P.Kp.ne']

end
end SPR.N9.Floor.Data
