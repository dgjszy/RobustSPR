import SPR.N9.Chord12.Secant

/-!
# Both signs of a simple pole have the same chord numerator
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem gap_price {n : ℝ} (hab : a < b) (hbc : b < c) (hc : c < n) :
    0 ≤ bend a b c (fun t => 1/(n-t)) := by
  have h₁ := sub_pos.mpr (hab.trans (hbc.trans hc))
  have h₂ := sub_pos.mpr (hbc.trans hc)
  have h₃ := sub_pos.mpr hc
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos h₁ h₂) h₃)
  unfold bend
  convert (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))
    (sub_pos.mpr (hab.trans hbc))).le using 1
  field_simp
  ring

theorem past {r : ℝ} (hab : a < b) (hbc : b < c) (ha : r < a) :
    0 ≤ bend a b c (fun t => 1/(t-r)) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr (ha.trans hab)
  have h₃ := sub_pos.mpr (ha.trans (hab.trans hbc))
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos h₁ h₂) h₃)
  unfold bend
  convert (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))
    (sub_pos.mpr (hab.trans hbc))).le using 1
  field_simp
  ring

def first (r t : ℝ) := t/(t-r)

theorem first_drop {r : ℝ} (hr : 0 < r) (ha : r < a) (hb : a < b) :
    first r b ≤ first r a := by
  rw [first,first,div_le_div_iff₀ (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr ha)]
  linarith only [mul_pos hr (sub_pos.mpr hb)]

theorem Falling.first {r : ℝ} (hr : 0 < r) (ha : r < a) (hab : a < b) (hbc : b < c) :
    Falling a b c (Chord12.first r) := by
  have hc := ha.trans (hab.trans hbc)
  refine ⟨div_pos (hr.trans hc) (sub_pos.mpr hc),first_drop hr ha hab,
    first_drop hr (ha.trans hab) hbc,?_⟩
  have he (t : ℝ) (ht : r < t) : Chord12.first r t = 1 + r*(1/(t-r)) := by
    have := sub_pos.mpr ht
    unfold Chord12.first
    field_simp
    ring
  have h := mul_nonneg hr.le (past hab hbc ha)
  unfold bend at *
  rw [he _ ha,he _ hc,he _ (ha.trans hab)]
  linarith only [h]

end
end SPR.N9.Chord12
