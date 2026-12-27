import SPR.N9.Chord12.Zero

/-!
# Eliminating the gain and reading the centre of the residual
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

def test (L : Twin.Pair) (m t : ℝ) := (m-t)*L.val t

theorem cubic (L : Twin.Pair) (m : ℝ) :
    bend a b c (test L m) = (b-a)*(c-b)*(c-a)*(2*L.m+m-a-b-c) := by
  unfold bend test Twin.Pair.val Twin.quad
  ring

theorem center {L : Twin.Pair} {m k : ℝ} (hab : a < b) (hbc : b < c)
    (hk : 0 < k) (hc : 0 ≤ bend a b c f)
    (u : k * f a < test L m a) (v : test L m b < k * f b) (w : k * f c < test L m c) :
    a+b+c-m < 2*L.m := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbc
  have h₃ := sub_pos.mpr (hab.trans hbc)
  have h : 0 < bend a b c (test L m) := by
    unfold bend at *
    linarith only [mul_nonneg hk.le hc,mul_lt_mul_of_pos_left u h₂,
      mul_lt_mul_of_pos_left v h₃,mul_lt_mul_of_pos_left w h₁]
  rw [cubic] at h
  linarith only [pos_of_mul_pos_right h (mul_pos (mul_pos h₁ h₂) h₃).le]

end
end SPR.N9.Chord12
