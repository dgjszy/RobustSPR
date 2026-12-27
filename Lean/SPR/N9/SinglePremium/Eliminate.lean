import SPR.N9.SinglePremium.Pair

/-!
# A cross pairing eliminates both late positions

Compare the factor at j on one side to the factor at ν on the other.
The two possible comparisons lead to the very same square bound.
-/
noncomputable section
namespace SPR.N9.SinglePremium

def floor (r : ℝ) := 4 * r / (1 + r)^2

private theorem cross {J M H L r : ℝ}
    (hp : 0 < H) (hj : 0 < J) (hm : 0 < M) (hl : 0 < L)
    (hr : 0 < r) (hh : r * (J / H - 1) < 1 - M / L) :
    floor r < H / M * (L / J) := by
  have hq : r * (J / H) * (M / L) < (M / L) * (1 + r - M / L) := by
    linarith only [mul_lt_mul_of_pos_left hh (div_pos hm hl)]
  have he : 4 * r * (J / H) * (M / L) < (1 + r)^2 := by
    linarith only [hq,sq_nonneg (1 + r - 2 * (M / L))]
  rw [floor]
  field_simp at he ⊢
  linarith only [he]

/-- J and M can coincide. There is no comparison between these two gaps. -/
theorem eliminate {J M H L r : ℝ} (hp : 0 < H) (hj : H < J) (hm : H < M)
    (hl : J < L) (hn : M < L) (hr : 0 < r)
    (hh : r^2 * ((J / H - 1) * (M / H - 1)) < (1 - J / L) * (1 - M / L)) :
    floor r < H / M * (L / J) := by
  have hpj := hp.trans hj
  have hpm := hp.trans hm
  have hpl := hpj.trans hl
  rcases lt_or_ge (r * (J / H - 1)) (1 - M / L) with h₁|h₁
  · exact cross hp hpj hpm hpl hr h₁
  rcases lt_or_ge (r * (M / H - 1)) (1 - J / L) with h₂|h₂
  · have he := cross hp hpm hpj hpl hr h₂
    rw [div_mul_div_comm,mul_comm J] at he
    rw [div_mul_div_comm]
    exact he
  have h₃ := sub_pos.mpr ((div_lt_one hpl).mpr hl)
  have h₄ := sub_pos.mpr ((div_lt_one hpl).mpr hn)
  linarith only [hh,mul_le_mul h₂ h₁ h₄.le (h₃.le.trans h₂)]

end SPR.N9.SinglePremium
end
