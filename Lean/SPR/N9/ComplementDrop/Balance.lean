import SPR.N9.SlopeDrop.Merge

/-!
# A quadratic upper cutoff for the second weak odd root

Write u and v for the two deviations from the geometric-mean secant.
The determinant on the complement becomes a quadratic inequality in G.
-/
namespace SPR.N9.SlopeDrop
noncomputable section

variable {G g M N : ℝ}

def before (g M : ℝ) := 2 * (g - 1) - g * M

def after (g N : ℝ) := N - 2 * (g - 1)

def center (g M N : ℝ) := g + after g N / before g M + after g N / 2

def radius (g M N : ℝ) :=
  (center g M N + Real.sqrt ((center g M N) ^ 2 - 4 * g * (after g N / before g M))) / 2

/-- Both unused lengths give strict bounds, even at the actual endpoint cut. -/
structure Space (G g M N : ℝ) : Prop where
  left : 0 < before g M
  right : 0 < after g N
  det : after g N * (2 * (G - g) + G * before g M) <
    2 * G * (G - g) * before g M

theorem space (hp : 0 < g) (hg : 0 < G)
    (h : Joint G (G / g) (2 * (1 - 1 / G) - M) (2 * (G - 1) - N)) :
    Space G g M N := by
  obtain ⟨_,_,hl,hr,hd⟩ := h
  field_simp at hl hr hd
  constructor
  · apply lt_of_mul_lt_mul_left _ hg.le
    unfold before
    linarith only [hl]
  · unfold after
    linarith only [hr]
  unfold after before
  linarith only [hd]

theorem Space.below (h : Space G g M N) (hu : 0 < g) (he : g < G) :
    radius g M N < G := by
  have hp := h.left
  let a := after g N / before g M
  let b := after g N / 2
  have h₁ : (G - a) * (G - g) > b * G := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [a,b]
    field_simp
    linarith only [h.det]
  have h₂ : 0 < G - (a + b) := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr he).le
    have hb := h.right
    have hl : 0 < g * b := mul_pos hu (half_pos hb)
    linarith only [hl,h₁]
  have hc : 0 < 2 * G - center g M N := by
    change 0 < 2 * G - (g + a + b)
    linarith only [he,h₂]
  rw [radius,div_lt_iff₀ zero_lt_two,← lt_sub_iff_add_lt',mul_comm G,Real.sqrt_lt' hc]
  change (g + a + b) ^ 2 - 4 * g * a < (2 * G - (g + a + b)) ^ 2
  linarith only [h₁]

end
end SPR.N9.SlopeDrop
