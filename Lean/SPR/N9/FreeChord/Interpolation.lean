import SPR.N9.FreeChord.Quadratic

/-!
# One strict quadratic budget for the actual sixth and seventh contacts
-/

noncomputable section
namespace SPR.N9.FreeChord
namespace Chord
variable (F : Chord)

theorem before_T {X : ℝ} (hx : 0 < X) (hs : F.S * X < 1) : F.T * X < 1 :=
  (mul_lt_mul_of_pos_right F.ts hx).trans hs

/-- g already contains the positive factor L. The two terminal inequalities
are strict because the original δ is strictly between N and q. -/
theorem budget {g D J X : ℝ} (hx : 0 < X) (hs : F.S * X < 1)
    (h₁ : F.weight F.S * (1 - F.d * (F.S - F.T)) < rev g D J F.S)
    (h₂ : rev g D J F.T < F.weight F.T) :
    direct g D J 0 + (-direct g D J X) / ((1 - F.S * X) * (1 - F.T * X)) < X * F.quote X := by
  have ht := sub_pos.mpr (F.before_T hx hs)
  have hp := sub_pos.mpr hs
  have hd := sub_pos.mpr F.ts
  have ht2 : 0 < 1 - X * F.T := by simpa only [mul_comm X] using ht
  have hp2 : 0 < 1 - X * F.S := by simpa only [mul_comm X] using hp
  have he := sub_lt_sub (mul_lt_mul_of_pos_left h₂ hp) (mul_lt_mul_of_pos_left h₁ ht)
  have hh := mul_lt_mul_of_pos_left he hx
  unfold quote
  field_simp
  linarith only [hh,interpolate g D J X F.T F.S]

/-- Clearing only the farther of the two denominators leaves a decreasing
linear fractional function. -/
theorem discount {X : ℝ} (hx : 0 < X) (hs : F.S * X < 1) :
    (1 - F.T * X) * F.quote X = F.pivot - F.bend * X / (1 - F.S * X) := by
  have ht := sub_pos.mpr (F.before_T hx hs)
  have hp := sub_pos.mpr hs
  have hd := sub_pos.mpr F.ts
  have ht2 : 0 < 1 - X * F.T := by simpa only [mul_comm X] using ht
  have hp2 : 0 < 1 - X * F.S := by simpa only [mul_comm X] using hp
  unfold quote weight pivot offset bend
  field_simp
  ring

theorem pivot_lt {X : ℝ} (hx : 0 < X) (hs : F.S * X < 1) :
    (1 - F.T * X) * F.quote X < F.pivot := by
  rw [F.discount hx hs]
  exact sub_lt_self _ (div_pos (mul_pos F.bend_pos hx) (sub_pos.mpr hs))

end Chord

end SPR.N9.FreeChord
end
