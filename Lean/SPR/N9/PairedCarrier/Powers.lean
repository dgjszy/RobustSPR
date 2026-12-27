import SPR.N9.CrossedMean.Above

/-!
# A common exponent for three readings of one ordinary width

The three coefficients of the functional are nonnegative. Thus it is
enough to compare the two endpoint powers. The reciprocal chart has
no constant coefficient, so its first power is one.
-/
namespace SPR.N9.PairedCarrier
noncomputable section
open Polynomial SPR.N8 CrossedMean

variable {A B C h t z x : ℝ} {rev : Bool}

/-- Price of the same power at all three marks. -/
def cost (A B C h t z x : ℝ) (i : ℕ) :=
  A * (h / x) ^ i + B * (t / x) ^ i + C * (z / x) ^ i

private theorem chord_sum {a b c : ℝ} (i : ℕ) (hi : i ≤ 4)
    (hr : rev = true → 0 < i)
    (hl : A * a ^ (if rev then 1 else 0 : ℕ) + B * b ^ (if rev then 1 else 0 : ℕ) +
      C * c ^ (if rev then 1 else 0 : ℕ) ≤ 1)
    (hu : A * a ^ 4 + B * b ^ 4 + C * c ^ 4 ≤ 1) :
    A * (left rev a + i * tilt rev a) + B * (left rev b + i * tilt rev b) +
      C * (left rev c + i * tilt rev c) ≤ 1 := by
  cases rev
  · norm_num [left, tilt] at hl ⊢
    have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hi'),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) i)]
  · norm_num [left, tilt] at hl ⊢
    have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
    have hn : (1 : ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt (hr rfl)
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hi'),
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hn)]

theorem powers (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hz : 0 ≤ z) (hx : 0 < x)
    (hl : cost A B C h t z x (if rev then 1 else 0) ≤ 1)
    (hu : cost A B C h t z x 4 ≤ 1)
    (i : ℕ) (hi : i ≤ 4) (hr : rev = true → 0 < i) :
    A * h ^ i + B * t ^ i + C * z ^ i ≤ x ^ i := by
  have he := chord_sum i hi hr hl hu
  linarith only [mul_le_mul_of_nonneg_left (chord hh hx rev i hi hr) ha,
    mul_le_mul_of_nonneg_left (chord ht hx rev i hi hr) hb,
    mul_le_mul_of_nonneg_left (chord hz hx rev i hi hr) hc,
    mul_le_mul_of_nonneg_right he (pow_pos hx i).le]

theorem endpoints {W : ℝ[X]} (hw : Middle.Width W)
    (hr : rev = true → W.coeff 0 = 0) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hz : 0 ≤ z) (hx : 0 < x)
    (he : W.eval x < A * W.eval h + B * W.eval t + C * W.eval z) :
    1 < cost A B C h t z x (if rev then 1 else 0) ∨
      1 < cost A B C h t z x 4 := by
  by_contra! hn
  apply (not_le.mpr he)
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw.degree), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hw.coeff i).eq_or_lt with h₀|h₀
  · simp [← h₀]
  have hp : rev = true → 0 < i := by
    intro e
    by_contra! hs
    obtain rfl : i = 0 := by omega
    exact h₀.ne' (hr e)
  have h₁ := powers ha hb hc hh ht hz hx hn.1 hn.2 i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀.le]

end
end SPR.N9.PairedCarrier
