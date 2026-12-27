import SPR.N9.NearTable.Actual

/-!
# Separate the common factor before dividing by either ratio denominator
-/

noncomputable section
namespace SPR.N9.NearTable

variable {C u m w z n E δ f h F' B' H' G' J K I a b Z A : ℝ}

def residual (C u m w E δ h Z : ℝ) :=
  h * E * (C + m) * (C + w * m) - Z * (1 - u * w) * δ * m * C

private theorem charge (hk : K = I * (1 - a)) (hz : Z = z + (1 - a) * m)
    (hh : n * H' = G' * h) :
    n * H' * E * (C + m) * (C + w * m) * I - (z * I + K * m) * (1 - u * w) * δ * m * C * G' =
      G' * I * residual C u m w E δ h Z := by
  rw [hh,hk,hz,residual]
  ring

private theorem first_eq (hj : J = I * a) (hk : K = I * (1 - a)) (hz : Z = z + (1 - a) * m)
    (hf : F' = B' * f) (hh : n * H' = G' * h) (hb : a * f = b * u * δ) :
    G' * I * A * (z * I * u * δ * B' + J * F' * m) - C * (z * I + K * m) * δ * B' * E * E * I * n * H' =
      G' * I * I * B' * δ * (u * A * (z + b * m) - C * Z * E * E * h) := by
  rw [hj,hk,hz,hf, mul_assoc _ n H',hh]
  linear_combination G' * I * I * A * B' * m * hb

private theorem second_eq (hj : J = I * a) (hk : K = I * (1 - a))
    (hf : F' = B' * f) (hh : n * H' = G' * h) (hb : a * f = b * u * δ) :
    G' * I * A * J * F' - C * K * δ * B' * E * E * I * n * H' =
      G' * I * I * B' * δ * (u * A * b - C * (1 - a) * E * E * h) := by
  rw [hj,hk,hf, mul_assoc _ n H',hh]
  linear_combination G' * I * I * A * B' * hb

theorem ratios (hi : 0 < I) (hp : 0 < B') (hg : 0 < G') (hd : 0 < δ)
    (hb : 0 < b) (hzm : 0 < z + b * m)
    (hj : I₀ C w m n E = I * a) (hk : I₁ C w z m n E = I * (1 - a))
    (hs : I₀ C w m n E + I₁ C w z m n E = I)
    (hz : Z = z + (1 - a) * m) (hf : F' = B' * f) (hh : n * H' = G' * h)
    (he : a * f = b * u * δ)
    (h₁ : 0 ≤ pairForm .first C u m w z n E δ F' B' H' G')
    (h₂ : 0 ≤ pairForm .second C u m w z n E δ F' B' H' G') :
    ∀ d, d = Z / (z + b * m) ∨ d = (1 - a) / b →
      d * (C * E * E * h) ≤ u * residual C u m w E δ h Z := by
  have hy : 0 < G' * I * I * B' * δ := by positivity
  intro d ha
  rcases ha with rfl | rfl
  · simp only [pairForm,Cross.Cone.N,Nat.cast_one] at h₁
    rw [hs,charge hk hz hh,first_eq hj hk hz hf hh he] at h₁
    rw [div_mul_eq_mul_div,div_le_iff₀ hzm]
    linarith only [nonneg_of_mul_nonneg_right h₁ hy]
  · simp only [pairForm,Cross.Cone.N,Nat.cast_one] at h₂
    rw [hs,charge hk hz hh,second_eq hj hk hf hh he] at h₂
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith only [nonneg_of_mul_nonneg_right h₂ hy]

end SPR.N9.NearTable
end
