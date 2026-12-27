import SPR.N9.NearAngle.Drop

/-!
# Evaluate the two price polynomials before the final decrease in H
-/

noncomputable section
namespace SPR.N9.NearAngle

open NearTable
variable {C H z n w q i β T : ℝ}

theorem scale (hz : 0 < z) (hc : 0 < C) (hn : 0 < n) (hp : 0 < H)
    (hw : 0 < w) (hq : 0 < q) (hi : i < q)
    (ht : C = (q - 1) * w) (he : H = 1 - i)
    (ha : β * (C * (n + C + H) + n * (z + H)) ≤ z * C * (n + C + H))
    (hb : T * (n + C + H) ≤ β * (z + H) * (C + H)) :
    (β + T / q) * I₀ C w H n (z + H) ≤ (q - i) * I₁ C w z H n (z + H) := by
  have he₀ : I₀ C w H n (z + H) =
      w * (q - i) * (w * q) * (C * (n + C + H) + n * (z + H)) := by
    rw [I₀,show C + w * H = w * (q - i) by rw [he,ht]; ring,show C + w = w * q by rw [ht]; ring]
  have he₁ : I₁ C w z H n (z + H) =
      w * z * C * (w * q * (n + C + H) + w * (z + H) * (C + H)) := by
    rw [I₁,show C + w = w * q by rw [ht]; ring, mul_assoc w (z + H)]
  have h₀ : 0 < n + C + H := by positivity
  have h₁ : 0 < C * (n + C + H) + n * (z + H) := by positivity
  have h₂ : 0 < q * (n + C + H) + (z + H) * (C + H) := by positivity
  have hs : (β * q + T) * (C * (n + C + H) + n * (z + H)) ≤
      z * C * (q * (n + C + H) + (z + H) * (C + H)) := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [mul_le_mul_of_nonneg_right ha h₂.le,mul_le_mul_of_nonneg_right hb h₁.le]
  rw [he₀,he₁]
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hi.le))
  rw [← sub_nonneg] at h ⊢
  convert h using 1
  field_simp

end SPR.N9.NearAngle
end
