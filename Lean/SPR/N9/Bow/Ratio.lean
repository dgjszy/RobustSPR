import SPR.N9.Bow.Fall

/-!
# One ordered pair and its support
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

def term (a b t : ℝ) := (a-t)/(b-t)

theorem term_fall {b : ℝ} (hx : x < v) (ha : v ≤ a) (hb : a < b) :
    Fall v x (term a b) := by
  have hv := ha.trans_lt hb
  have hp := sub_pos.mpr (hx.trans hv)
  have hk := sub_pos.mpr (hx.trans_le ha)
  have hz := sub_pos.mpr hb
  have hg := sub_pos.mpr hx
  have hh (t : ℝ) (ht : t < v) :
      term a b t - term a b x = -(b-a)*(t-x)/((b-t)*(b-x)) := by
    have ht' := sub_pos.mpr (ht.trans hv)
    unfold term
    field_simp
    ring
  refine ⟨div_pos hk hp,fun t ht ↦ (div_pos (sub_pos.mpr (ht.trans_le ha))
    (sub_pos.mpr (ht.trans hv))).le,?_,(b-a)*(v-x)/(b-x)^2,by positivity,?_⟩
  · intro t ht
    rw [hh t ht,← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (by
      linarith only [mul_nonneg hz.le (sq_nonneg (t-x))])
      (mul_pos (sub_pos.mpr (ht.trans hv)) hp).le
  intro t ht
  have ht' := sub_pos.mpr (ht.trans hv)
  rw [hh t ht]
  field_simp
  linarith only [mul_nonneg (sub_pos.mpr hv).le (sq_nonneg (t-x))]

theorem Fall.support (h : Fall v x F) :
    ∃ d, 0 < d ∧ ∀ t, t < v →
      (v-x)*F x - d*(t-x) ≤ (v-t)*F t := by
  obtain ⟨d,hd,he⟩ := h.line
  exact ⟨d+F x,add_pos_of_nonneg_of_pos hd h.pos,fun t ht ↦ by
    linarith only [he t ht]⟩

end
end SPR.N9.Bow
