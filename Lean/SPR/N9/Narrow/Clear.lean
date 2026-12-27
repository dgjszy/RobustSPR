import SPR.N9.Narrow.Form

/-!
# Exact conversion of the three cleared factors
-/

namespace SPR.N9.Narrow

noncomputable section


open Cross.Cone

namespace Price

variable (s j k B V p e X r E a z d u L D f q A : ℝ)

theorem slope_eq (hd : 0 < d) (hz : 0 < z) (ha : 0 < a) (hu : 0 < u)
    (he : d = 1 - B) :
    slope s j k B z a V X e u p d =
      d * z * a * u * (1 + B * (2 / d + e / a + (k * V + j * X) / z + s * p / u)) := by
  simp only [slope,N,Nat.cast_one]
  field_simp
  rw [he]
  ring

theorem rate_eq (c : ℝ) (hc : B * E * c = E * e - d * (1 - B * f) * e * a ^ 3)
    (hf : L * V - z * D = L * f) (hq : D = L * q) :
    rate j k B E (L * V - z * D) (V * (L - d * D)) z X V L d D e a =
      B * E * L * (f + c + k * (V * (1 - d * q)) + j * (z * X ^ 2 + (1 - V - d * q) * X)) := by
  rw [hf,hq]
  simp only [rate,N,Nat.cast_one]
  linear_combination -L * hc

theorem deduction (g : ℕ) (M w Z : ℝ)
    (hm : E * u * M = d ^ 2 * z ^ (g + 1) * Z) :
    E * u ^ 2 * a - d * z ^ g * Z * (d * z * a * u * (1 + B * w)) =
      E * u ^ 2 * a * (1 - (1 + B * w) * M) := by
  rw [pow_succ] at hm
  linear_combination u * a * (1 + B * w) * hm

theorem final_sum (fee due tax R : ℝ) (hb : 0 < B)
    (hu : 3 * u * due =
      3 * s * ((p - (1 + B) / 2 * V) * (1 + p) + p * d * f) - s * A * (1 + B) * (1 + p))
    (ht : 3 * tax = (3 - 2 * r) * A) :
    6 * (B * E * L * fee) * u ^ 2 * a +
      3 * B * (L * (2 * p - (1 + B) * V) * (1 + p) + 2 * p * d * (L * f)) * E * u * a * s -
      2 * B * L * E * u * a * s * A * (1 + B) * (1 + p) -
      2 * L * A * (3 - 2 * r) * (E * u ^ 2 * a * R) =
      6 * B * L * E * u ^ 2 * a * (fee + due - tax * (R / B)) := by
  have he := mul_div_cancel₀ R hb.ne'
  linear_combination -2 * B * L * E * u * a * hu + 2 * L * E * u ^ 2 * a * R * ht +
    6 * L * E * u ^ 2 * a * tax * he

end Price

end
end SPR.N9.Narrow

