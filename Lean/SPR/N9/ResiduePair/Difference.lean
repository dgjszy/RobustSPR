import Mathlib.Tactic

/-!
# Difference of reciprocal low quotients

Subtract the two partial fractions before applying any estimates.
The two residues have opposite signs, and the same high price
multiplies their difference.
-/

namespace SPR.N9.ResiduePair

variable {r c e s v f j k S U V B C : ℝ}

theorem inverse (hr : r < s) (ht : s < v) :
    (s - r) * ((v - c) * (v - e)) / ((v - r) * (v - s)) =
      s - r + (s - c) * (s - e) / (v - s) - (c - r) * (e - r) / (v - r) := by
  have h₁ := sub_pos.mpr (hr.trans ht)
  have h₂ := sub_pos.mpr ht
  field_simp
  ring

theorem at_point (hr : r < s) (ht : s < v)
    (hq : j = (v - r) * (v - s) / ((v - c) * (v - e))) :
    (s - r) / j = s - r + (s - c) * (s - e) / (v - s) - (c - r) * (e - r) / (v - r) := by
  rw [← inverse hr ht,hq,div_div_eq_mul_div]

theorem secant (hr : r < s) (hs : s < v) (ht : v < f)
    (hv : (s - r) / j =
      s - r + (s - c) * (s - e) / (v - s) - (c - r) * (e - r) / (v - r))
    (hf : (s - r) / k =
      s - r + (s - c) * (s - e) / (f - s) - (c - r) * (e - r) / (f - r)) :
    (s - r) / j - (s - r) / k =
    (f - v) * ((s - c) * (s - e) / ((v - s) * (f - s)) -
      (c - r) * (e - r) / ((v - r) * (f - r))) := by
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr (hs.trans ht)
  have h₃ := sub_pos.mpr (hr.trans hs)
  have h₄ := sub_pos.mpr ((hr.trans hs).trans ht)
  rw [hv,hf]
  field_simp
  ring

/-- When the low residue difference is positive, the price lower bound
can be used. Otherwise only the positive part of the high saving is needed. -/
theorem common (hr : r < s) (ht : v < f) (hj : 0 < j) (hk : 0 < k)
    (hsp : 0 < S) (hv : k * V < j * U) (hs : S < j * U)
    (hp : (s - r) / j - (s - r) / k = (f - v) * B)
    (hd : U - V = (f - v) * C) :
    j * U * B < (s - r) * C ∧ S * B ≤ (s - r) * max 0 C := by
  have h₁ : j * U * B < (s - r) * C := by
    have he : j * U * ((s - r) / j - (s - r) / k) < (s - r) * (U - V) := by
      field_simp
      linarith only [mul_lt_mul_of_pos_left hv (sub_pos.mpr hr)]
    rw [hp,hd] at he
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
    linarith only [he]
  refine ⟨h₁,?_⟩
  rcases le_total 0 B with hb | hb
  · exact (mul_le_mul_of_nonneg_right hs.le hb).trans (h₁.le.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_pos.mpr hr).le))
  · have h₂ : S * B ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hsp.le hb
    exact h₂.trans (mul_nonneg (sub_pos.mpr hr).le (le_max_left _ _))

end SPR.N9.ResiduePair
