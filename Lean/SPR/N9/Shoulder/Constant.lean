import SPR.N9.Shoulder.Pole

/-!
# Uniform control of the extra inverse distance from a translated constant
-/

namespace SPR.N9.Shoulder

noncomputable section

variable {f g x u r d z : ℝ}

theorem increasing (hg : 0 < g) (hr : 0 ≤ r)
    (hu : 0 < u) (hh : u ≤ 13 * g / 10) :
    let f := g + r
    let x := f + u
    let z := f + 13 * g / 10
    height u r * (2 + x / f + x / g) * z < x ^ 2 * f * g := by
  let f := g + r
  let z := f + 13 * g / 10
  let x := f + u
  have hf : 0 < f := add_pos_of_pos_of_nonneg hg hr
  have hx := add_pos hf hu
  have hz : x ≤ z := add_le_add_right hh _
  have hi : 2 + x / f + x / g ≤ 2 + z / f + z / g := by gcongr
  have ht : height (13 * g / 10) r * (2 + z / f + z / g) < z * f * g := endpoint hg hr
  have he := (hx.trans_le hz)
  have h₁ := height_growth hu hh hf hr
  have h₂ := height_pos (show 0 < 13*g/10 by positivity) hr
  have h₃ := mul_le_mul h₁ hi (by positivity) (by positivity)
  have h₄ := mul_lt_mul_of_pos_left ht (sq_pos_of_pos hx)
  apply lt_of_mul_lt_mul_right _ he.le
  change height u r * z ^ 2 * (2 + x / f + x / g) ≤
    height (13 * g / 10) r * x ^ 2 * (2 + z / f + z / g) at h₃
  change height u r * (2 + x / f + x / g) * z * z < x ^ 2 * f * g * z
  linarith only [h₃,h₄]

/-- The threshold depends just on the two earlier root distances. -/
def length (f g : ℝ) := f + 13 * g / 10

theorem reserve (hg : 0 < g) (hgf : g < f) (hf : f < x) (hx : x ≤ length f g) :
    height (x - f) (f - g) * (2 + x / f + x / g) * length f g < x ^ 2 * f * g := by
  have h := increasing hg (sub_nonneg.mpr hgf.le) (sub_pos.mpr hf)
    (show x - f ≤ 13 * g / 10 by unfold length at hx; linarith only [hx])
  dsimp only at h
  rw [show g + (f - g) = f by ring,show f + (x - f) = x by ring] at h
  exact h
end
end SPR.N9.Shoulder

