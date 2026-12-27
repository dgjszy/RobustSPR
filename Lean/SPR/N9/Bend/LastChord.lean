import SPR.N9.Bend.Terminal

/-!
# The chord pays for the missing interval to one
-/

namespace SPR.N9.Bend

noncomputable section


namespace Terminal

variable (P : Terminal)


theorem second_diff :
    P.e / (P.q + P.e) < P.h / (P.U - P.h) - P.h / (P.U - P.h + P.d) := by
  have hp := sub_pos.mpr P.hu
  have he := add_pos P.qp P.ep
  have hd := add_pos hp P.dp
  have h₁ := mul_lt_mul_of_pos_left P.hd (mul_pos P.hp P.qp)
  have h₂ := mul_pos (mul_pos (mul_pos P.hp P.dp) P.ep) (sub_pos.mpr P.q1)
  field_simp
  rw [P.unit]
  linarith only [h₁,h₂]

theorem first_eq : P.h / (P.E - P.h) = (1 - P.e) / (P.q + P.e) := by
  rw [div_eq_div_iff (sub_pos.mpr P.he).ne' (add_pos P.qp P.ep).ne']
  linarith only [P.loss,P.unit]

theorem gap : 1 - P.q < P.e := by
  have h := P.chord
  rw [P.first_eq] at h
  have hh : (1 - P.e) / (P.q + P.e) + P.e / (P.q + P.e) < 1 := by
    linarith only [h,P.second_diff]
  rw [← add_div,div_lt_iff₀ (add_pos P.qp P.ep)] at hh
  linarith only [hh]

theorem twice : 2 * P.h < P.E := by
  have h : P.h / (P.E - P.h) < 1 := by
    linarith only [P.chord,P.second_diff,div_pos P.ep (add_pos P.qp P.ep)]
  rw [div_lt_one (sub_pos.mpr P.he)] at h
  linarith only [h]

theorem small_gap : P.h * (1 - P.q) < 2 * P.r * P.q := by
  have h : P.h * P.e < P.r * P.U := P.limit
  rw [P.unit] at h
  have ht : P.e < P.r * (1 + P.q) := by
    apply lt_of_mul_lt_mul_left _ P.hp.le
    linarith only [h]
  unfold r at ht ⊢
  linarith only [ht,P.gap]

theorem hr : 0 < P.h - P.r := by
  unfold r
  linarith only [P.unit,P.u1,mul_pos P.hp (sub_pos.mpr P.q1)]

theorem payment :
    P.K * P.r * (P.h - P.r) < P.h * (P.K - P.U - P.e) := by
  have h₀ : (P.h - P.r) * P.base < P.h ^ 2 * (P.E - 1) := by
    unfold base r
    linarith only [mul_pos (pow_pos (sub_pos.mpr P.h1) 2) (sub_pos.mpr P.twice)]
  apply lt_of_mul_lt_mul_right _ P.bp.le
  linarith only [mul_lt_mul_of_pos_left h₀ (mul_pos P.kp P.rp),
    mul_lt_mul_of_pos_left P.budget P.hp]

end Terminal

end
end SPR.N9.Bend

