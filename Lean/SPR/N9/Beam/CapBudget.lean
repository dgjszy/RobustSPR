import SPR.N9.Beam.ChordCap

/-!
# Two small-budget comparisons and a common contradiction
-/

namespace SPR.N9.Beam

noncomputable section


namespace Cap

variable {t S Z q R L U : ℝ}

theorem first (ht : 0 < t) :
    (2 - t) * (1 / 2) * (1 - 4 / 3 * (1 - t ^ 2)) ≤ t * (2 * t - 1) := by
  linarith only [mul_nonneg (add_pos ht zero_lt_two).le (sq_nonneg (2 * t - 1))]

theorem middle (ht : 0 < t) :
    (2 - t) * (97 / 100) ^ 2 * (1 - 9 / 5 * (1 - t ^ 2)) < t * (2 * t - 1) := by
  have h₁ := mul_nonneg ht.le (sq_nonneg (t - 9 / 10))
  linarith only [h₁,ht,sq_nonneg (t - 9 / 10),sq_nonneg (t - 19 / 20)]

theorem shortfall {r l : ℝ} (hz : 0 < Z) (he : Z = 1 - t ^ 2) (ht : t < 1)
    (hq : 2 * t - 1 < t * (2 - t) * q) (hp : 0 < t) (h : Z * U * R + t ^ 2 * q / L ^ 2 < 1)
    (hu : 1 ≤ U) (hr : r ≤ R) (hr' : 0 < R) (hl : 0 < L) (hl' : L ^ 2 ≤ l)
    (h₀ : 0 ≤ t ^ 2 * q)
    (hf : (2 - t) * l * (1 - r * (1 - t ^ 2)) ≤ t * (2 * t - 1)) : False := by
  have h₁ : Z * r ≤ Z * U * R :=
    (mul_le_mul_of_nonneg_left hr hz.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hz.le hu) hr'.le)
  have h₂ : t ^ 2 * q / L ^ 2 < 1 - Z * r := by linarith only [h,h₁]
  have h₃ := (div_nonneg h₀ (sq_nonneg _)).trans_lt h₂
  have ht' : 0 < 2 - t := by linarith only [ht]
  have h₄ := ((div_lt_iff₀ (pow_pos hl 2)).mp h₂).trans_le
    (mul_le_mul_of_nonneg_left hl' h₃.le)
  rw [← he] at hf
  linarith only [hf,mul_lt_mul_of_pos_left hq hp,mul_lt_mul_of_pos_left h₄ ht']

theorem longfall (hz : 0 < Z) (he : Z = 1 - t ^ 2)
    (hq : 2 * t ^ 2 - 1 < t ^ 2 * q) (hp : 0 < t) (h : Z * U * R + t ^ 2 * q / L ^ 2 < 1)
    (hr : 1 + 2 * t ^ 2 < U * R) (hl : 0 < L) (ht : L * t < 1) (h₀ : 0 < q) : False := by
  have h₁ : t ^ 2 * (t ^ 2 * q) < t ^ 2 * q / L ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hl 2)]
    have hu : (L * t) ^ 2 < 1 := pow_lt_one₀ (mul_pos hl hp).le ht (by decide)
    linarith only [mul_lt_mul_of_pos_right hu (mul_pos (pow_pos hp 2) h₀)]
  have h₂ := mul_lt_mul_of_pos_left hr hz
  rw [he] at h₂ h
  linarith only [h₁,h₂,h,mul_lt_mul_of_pos_left hq (pow_pos hp 2)]

end Cap

end
end SPR.N9.Beam

