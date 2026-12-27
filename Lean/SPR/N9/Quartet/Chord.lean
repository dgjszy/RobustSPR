import Mathlib.Tactic

/-!
# Products bounded below on both sides of a fixed point
-/

namespace SPR.N9.Quartet

noncomputable section

/-- A slope at two marks, with the second mark to the right of the reference. -/
structure Chord (u v p r : ℝ) (f : ℝ → ℝ) : Prop where
  cost : 0 < r
  vp : 0 < f v
  pp : 0 < f p
  left : 1 + (v - u) * r ≤ f u / f v
  right : 1 - (p - v) * r ≤ f p / f v

namespace Chord

variable {u v p a b r s : ℝ} {f g : ℝ → ℝ}

theorem mul (h : Chord u v p r f) (k : Chord u v p s g) (hu : u < v) :
    Chord u v p (r + s) (fun t ↦ f t * g t) := by
  have hl := mul_pos (sub_pos.mpr hu) h.cost
  have hr := mul_pos (sub_pos.mpr hu) k.cost
  refine ⟨add_pos h.cost k.cost, mul_pos h.vp k.vp, mul_pos h.pp k.pp, ?_, ?_⟩
  · rw [← div_mul_div_comm]
    have he := mul_le_mul h.left k.left (by linarith only [hr]) (by linarith only [hl,h.left])
    linarith only [he,mul_pos hl hr]
  rw [← div_mul_div_comm]
  have hp := div_pos h.pp h.vp
  have hq := div_pos k.pp k.vp
  rcases le_total 0 (1 - (p - v) * s) with h₁|h₁
  · have he := mul_le_mul h.right k.right h₁ hp.le
    linarith only [he,mul_nonneg (sq_nonneg (p - v)) (mul_pos h.cost k.cost).le]
  have ht : 0 < p - v := pos_of_mul_pos_left (by linarith only [h₁] : 0 < (p - v) * s) k.cost.le
  linarith only [h₁,mul_pos ht h.cost,mul_pos hp hq]

def front (a b t : ℝ) := (t - a) / (t - b)

theorem early (hab : a < b) (hb : b < u) (hu : u < v) (hv : v < p) :
    Chord u v p ((b - a) / ((v - a) * (u - b))) (front a b) := by
  have h₁ := sub_pos.mpr (hb.trans hu)
  have h₂ := sub_pos.mpr (hab.trans (hb.trans hu))
  have h₃ := sub_pos.mpr (hb.trans (hu.trans hv))
  have h₄ := sub_pos.mpr hb
  have hd := sub_pos.mpr hab
  unfold front
  refine ⟨div_pos hd (mul_pos h₂ h₄),div_pos h₂ h₁,div_pos
    (sub_pos.mpr (hab.trans (hb.trans (hu.trans hv)))) h₃, ?_, ?_⟩
  · field_simp
    exact le_of_eq (by ring)
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (hu.trans hv))) hd]

def endPair (a b t : ℝ) := (a - t) ^ 2 / (b - t)

theorem late (hu : u < v) (hv : v < p) (ha : p < a) (hab : a < b) :
    Chord u v p (2 / (a - v) - 1 / (b - v)) (endPair a b) := by
  have h₀ := sub_pos.mpr (hu.trans (hv.trans (ha.trans hab)))
  have h₁ := sub_pos.mpr (hv.trans ha)
  have h₂ := sub_pos.mpr (hv.trans (ha.trans hab))
  have h₃ := sub_pos.mpr (ha.trans hab)
  have h₄ := sub_pos.mpr ha
  unfold endPair
  refine ⟨?_,by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith only [h₁,hab]
  · field_simp
    linarith only [sq_nonneg ((v - u) * (b - a))]
  field_simp
  linarith only [sq_nonneg ((p - v) * (b - a))]

end Chord
end
end SPR.N9.Quartet

