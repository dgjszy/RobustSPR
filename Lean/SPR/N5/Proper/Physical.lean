import SPR.General.Split.Cuts

/-!
# Five physical powers above the frozen constant

The general separator theorem gives three ordered points. At the
middle one both upper quadratic edges are strictly negative.
-/

namespace SPR.N5.Proper

open Polynomial General General.Split General.WideBoxes General.RadiusBound

noncomputable section

/-- The value of a quadratic axis with ordinary positive coefficients. -/
def edge (a b c t : ℝ) : ℝ := a - b * t + c * t^2

def el (K : RawBox 5) := edge (K.lower 0) (K.upper 2) (K.lower 4)
def eu (K : RawBox 5) := edge (K.upper 0) (K.lower 2) (K.upper 4)
def jl (K : RawBox 5) := edge (K.lower 1) (K.upper 3) (K.lower 5)
def ju (K : RawBox 5) := edge (K.upper 1) (K.lower 3) (K.upper 5)

variable {K : RawBox 5} {a : ℝ[X]} {t : ℝ}

theorem upper_pos (K : RawBox 5) (i) : 0 < K.upper i :=
  (K.positive i).trans_le (K.ordered i)

private theorem axis_value (X : Axis ℝ 3) (t : ℝ) :
    X.value t = (X.lo 0 + X.w 0) - (X.lo 1 + X.w 1) * t + (X.lo 2 + X.w 2) * t^2 := by
  simp [Axis.value, Fin.sum_univ_three]
  ring

private theorem axis_radius (X : Axis ℝ 3) (t : ℝ) :
    X.radius t = X.w 0 + X.w 1 * t + X.w 2 * t^2 := by
  simp [Axis.radius, Fin.sum_univ_three]

theorem even_range (ha : K.Contains a) (ht : 0 ≤ t) :
    el K t ≤ (evenAxis a).eval t ∧ (evenAxis a).eval t ≤ eu K t := by
  have h := abs_le.mp (in_interval (by decide) (p := 0) (by decide) ha ht)
  erw [axis_value, axis_radius] at h
  norm_num [part, axisPoly, power, length,
    el, eu, edge] at h ⊢
  constructor <;> linarith! only [h.1, h.2]

theorem odd_range (ha : K.Contains a) (ht : 0 ≤ t) :
    jl K t ≤ (oddAxis a).eval t ∧ (oddAxis a).eval t ≤ ju K t := by
  have h := abs_le.mp (in_interval (by decide) (p := 1) (by decide) ha ht)
  erw [axis_value, axis_radius] at h
  norm_num [part, axisPoly, power, length,
    jl, ju, edge] at h ⊢
  constructor <;> linarith! only [h.1, h.2]

/-- Three cuts with alternating signs on the extreme edges. -/
theorem physical (hs : K.Stable) :
    ∃ l m r : ℝ, 0 < l ∧ l < m ∧ m < r ∧
      eu K l < 0 ∧ 0 < jl K l ∧ eu K m < 0 ∧ ju K m < 0 ∧
      0 < el K r ∧ ju K r < 0 := by
  obtain ⟨d, hd, hm, hg⟩ := rational_cuts (by decide) hs
  have he := hg 0 0 0 0 (by decide)
  have ho := hg 0 0 0 1 (by decide)
  refine ⟨d 0, d 1, d 2, Rat.cast_pos.mpr (hd _),
    Rat.cast_lt.mpr (hm (by decide)), Rat.cast_lt.mpr (hm (by decide)), ?_⟩
  have he₀ := he 0
  have he₁ := he 1
  have he₂ := he 2
  have ho₀ := ho 0
  have ho₁ := ho 1
  have ho₂ := ho 2
  unfold gap at he₀ he₁ he₂ ho₀ ho₁ ho₂
  erw [axis_value, axis_radius] at he₀ he₁ he₂ ho₀ ho₁ ho₂
  norm_num [sign, part, power, length,
    el, eu, jl, ju, edge] at he₀ he₁ he₂ ho₀ ho₁ ho₂ ⊢
  exact ⟨by linarith! only [he₀], by linarith! only [ho₀], by linarith! only [he₁],
    by linarith! only [ho₁], by linarith! only [he₂], by linarith! only [ho₂]⟩

end
end SPR.N5.Proper
