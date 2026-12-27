import SPR.N8.Horizontal.Layout
import SPR.N8.Fourth.Increment

/-!
# Moving the chord to the end of its window
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Middle Chord Horizontal

/-- The four unspent factors imply a strict inequality at w. -/
def EndBound (A : Layout) :=
  1 / A.w + 1 / (A.w - A.α) + 1 / (A.w - A.c) + 1 / (A.w - A.u) <
    2 / (A.w - A.a) + 2 / (A.w - A.b)

private theorem at_end {w t x : ℝ} (a : ℝ) (ht : t < x) (hx : x < w) :
    term t x a w w = (w - a) ^ 2 * (1 / (w - x) - 1 / (w - t)) := by
  have := sub_pos.mpr hx
  have := sub_pos.mpr (ht.trans hx)
  unfold term
  field_simp
  ring

theorem endpoint (A : Layout) {p q : ℝ} (hu : A.u < p) (hp : p < q) (hq : q < A.w)
    (he : Chord.dist p q 0 * Chord.dist p q A.α * Chord.dist p q A.c * Chord.dist p q A.u <
      Chord.dist p q A.a ^ 2 * Chord.dist p q A.b ^ 2) : EndBound A := by
  let f := Chord.dist p q
  have ha := A.ab.trans (A.bu.trans hu)
  have h₀ := dist_pos (A.ap.trans ha) hp
  have h₁ := dist_pos ha hp
  have h₂ := dist_pos (A.bu.trans hu) hp
  have h₃ : f A.α / f A.a * (f A.c / f A.b) * (f A.u / f A.b) < f A.a / f 0 := by
    rw [← mul_div_mul_comm,← mul_div_mul_comm,div_lt_div_iff₀ (mul_pos (mul_pos h₁ h₂) h₂) h₀]
    convert he using 1 <;> unfold f <;> ring
  unfold f at h₃
  rw [increment ha A.aα (A.αb.trans (A.bu.trans hu)) hp,
    increment ha A.bc (A.cu.trans hu) hp,increment ha A.bu hu hp,
    increment ha A.ap ha hp] at h₃
  have hh := (combine (div_pos (sub_pos.mpr hp)
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hp))))
    (small le_rfl A.aα (A.αb.trans (A.bu.trans hu)) hp hq)
    (small A.ab.le A.bc (A.cu.trans hu) hp hq)
    (small A.ab.le A.bu hu hp hq) h₃).trans_le (large A.ap ha hp hq)
  rw [at_end _ A.aα (A.αb.trans A.bw),at_end _ A.bc A.cw,at_end _ A.bu A.uw,
    at_end _ A.ap (A.ab.trans A.bw),sub_zero] at hh
  unfold EndBound
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (A.w-A.a))
  linear_combination hh

end
end SPR.N8.Fourth
