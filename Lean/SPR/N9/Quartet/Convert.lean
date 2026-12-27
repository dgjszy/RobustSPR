import SPR.N9.Quartet.Model

/-!
# Normalize the value test and the derivative without dividing by a width coefficient
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Scalar


variable {m p k q a r e D R g T J : ℝ} (hm : 0 < m) (hp : p = m + 1)
  (ha : 0 < a) (hr : m / p * r = R) (hd : D = R + (e - 1) * (1 + q))

include hm hp ha hr hd

theorem as_value :
    m / p * value m p k q a (e - 1) r = budget m k q e D R a := by
  rw [hd,←hr,hp]
  unfold value budget cost
  field_simp
  ring

theorem as_phi (he : a = 2 * q - g) :
    lhs m p k q e D R a J = phi m p k q a g (e - 1) r J := by
  rw [show g = 2 * q - a by linarith only [he],hd,←hr,hp]
  unfold lhs cost phi value
  field_simp
  ring

theorem as_loose (hl : 0 < r) (hu : r < 1) :
    R ^ 2 * (1 - 1 / m + a / (1 + a)) + 2 * R * ((1 + 2 * q) * e - q + D / m + m * e * q) <
      m / p * loose m p q (e - 1) r := by
  have ht : 0 < p := by linarith only [hm,hp]
  have hz := div_pos hm ht
  have h₁ := mul_pos (mul_pos (mul_pos hz hl) (sub_pos.mpr hu)) (add_pos zero_lt_one hz)
  have h₂ := div_pos (mul_pos (sq_pos_of_pos hz) (sq_pos_of_pos hl)) (add_pos zero_lt_one ha)
  rw [← sub_pos]
  refine lt_of_lt_of_eq (add_pos h₁ h₂) ?_
  rw [hd,←hr,hp]
  unfold loose
  field_simp
  ring

end Scalar

end
end SPR.N9.Quartet

