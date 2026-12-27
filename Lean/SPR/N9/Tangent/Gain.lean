import Mathlib.Tactic

/-!
# A strict excess over the tangent line

A product of positive gains pays the sum of their individual increments.
The four factors below come from three simple roots and three double roots.
No root or reading is varied.
-/

namespace SPR.N9.Tangent

/-- An increment supported by the given numerator and denominator. -/
structure Gain (n d h : ℝ) : Prop where
  pos : 0 < d
  nonneg : 0 ≤ h
  paid : (1 + h) * d ≤ n

variable {n d h k a b : ℝ}

theorem Gain.mul (x : Gain n d h) (y : Gain a b k) :
    Gain (n * a) (d * b) (h + k) := by
  refine ⟨mul_pos x.pos y.pos, add_nonneg x.nonneg y.nonneg, ?_⟩
  have hn := x.nonneg
  have hk := y.nonneg
  have hd := x.pos
  have hb := y.pos
  calc
    _ ≤ (1 + h) * (1 + k) * (d * b) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hn hk]
    _ = ((1 + h) * d) * ((1 + k) * b) := by ring
    _ ≤ _ := mul_le_mul x.paid y.paid (by positivity)
      (le_trans (by positivity) x.paid)

theorem Gain.excess (g : Gain n d h) (hlt : k < h) : (1 + k) * d < n :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) g.pos) g.paid

theorem three_roots {A B C D U Z : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hz : 0 ≤ Z) (hz' : Z < 1) (hb : B ≤ U) (hu : 0 ≤ U) (hd : U < D)
    (hd' : D < 1) (hp : (1 - D) * (1 - U) < (1 - A) * (1 - C)) :
    ∃ r : ℝ, Gain ((1-A)*(1-B)*(1-C)) ((1-D)^2*(1-U)^2*(1-Z)^2) r ∧
      2*(D+U+Z) - A - B - C < r := by
  have hd₀ : 0 < D := hu.trans_lt hd
  have hu' := hd.trans hd'
  have hd₁ := sub_pos.mpr hd'
  have hu₁ := sub_pos.mpr hu'
  have hz₁ := sub_pos.mpr hz'
  have h₁ : Gain ((1-A)*(1-C)) ((1-D)*(1-U)) ((1-A)*(1-C)-(1-D)*(1-U)) := by
    refine ⟨mul_pos hd₁ hu₁, sub_nonneg.mpr hp.le, ?_⟩
    have hle : (1-D)*(1-U) ≤ 1 := mul_le_one₀ (by linarith) hu₁.le (by linarith)
    linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hle)]
  have h₂ : Gain 1 (1-D) (D + D^2) :=
    ⟨hd₁, by positivity, by linarith only [pow_pos hd₀ 3]⟩
  have h₃ : Gain (1-B) (1-U) (U-B) :=
    ⟨hu₁, sub_nonneg.mpr hb, by linarith only [mul_nonneg hu (sub_nonneg.mpr hb)]⟩
  have h₄ : Gain 1 ((1-Z)^2) (2*Z) := by
    refine ⟨pow_pos hz₁ _, by positivity, ?_⟩
    have h : 0 ≤ Z^2*(3-2*Z) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [h]
  have hh := ((h₁.mul h₂).mul h₃).mul h₄
  rw [show (1-A)*(1-C)*1*(1-B)*1 = (1-A)*(1-B)*(1-C) by ring,
    show (1-D)*(1-U)*(1-D)*(1-U)*(1-Z)^2 = (1-D)^2*(1-U)^2*(1-Z)^2 by ring] at hh
  exact ⟨_, hh, by linarith only [mul_pos hd₀ (sub_pos.mpr hd), mul_nonneg ha hc]⟩

end SPR.N9.Tangent
