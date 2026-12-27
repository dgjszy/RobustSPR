import SPR.N8.Projection566.Early

/-!
# A single lower estimate for both branches of the supporting line
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

/-- Monotonicity of the linear part after dropping the nonnegative
product of the two tail fractions. -/
theorem slant {b C : ℝ} (hb : b ≤ P.vPrice) (hb₀ : 0 ≤ b) (hC : P.room ≤ C) :
    b * (1 - C + C * P.t) ≤ P.vPrice * (1 - P.room + P.room * P.t) := by
  have h : 1 - C + C * P.t ≤ 1 - P.room + P.room * P.t := by
    linarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr P.t1.le)]
  exact (mul_le_mul_of_nonneg_left h hb₀).trans
    (mul_le_mul_of_nonneg_right hb
      (add_pos (sub_pos.mpr P.room_one) (mul_pos P.room_pos P.tp)).le)

private theorem gm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : z ^ 2 ≤ x * y) :
    2 * z ≤ x + y := by
  by_contra! h
  have hp := add_nonneg hx hy
  have hu := pow_lt_pow_left₀ h hp (by decide : (2 : ℕ) ≠ 0)
  linarith only [hu, hs, sq_nonneg (x - y)]

/-- Using w near min(b C j, a/(1-j)) avoids a case split at the
transition of the two formulas in (95). -/
theorem price {R a j w b C s : ℝ} (hr : P.V ≤ R)
    (ha : a ≤ P.height R * P.Z) (hj : j ≤ P.length R) (hj₀ : 0 ≤ j)
    (hw : 0 ≤ w) (hc : w * (1 - j) ≤ a)
    (hb : b ≤ P.vPrice) (hb₀ : 0 ≤ b) (hC : P.room ≤ C)
    (hs : s ^ 2 ≤ b * C * w * j) :
    b * (1 - C) + a + 2 * s - w < P.μ := by
  have h := (add_le_add (P.support hr ha hj hw hc) (P.slant hb hb₀ hC)).trans_lt
    P.real_price
  have ht := P.tp
  have hh := gm (z := s) (mul_nonneg (mul_nonneg hb₀ (P.room_pos.le.trans hC)) ht.le)
    (mul_nonneg hw (div_nonneg hj₀ ht.le)) (hs.trans_eq (by field_simp))
  linarith only [hh, h]

end Profile

end
end SPR.N8.Projection566
