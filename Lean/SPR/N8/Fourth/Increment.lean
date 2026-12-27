import SPR.N8.Middle.Distances

/-!
# Comparing three increments without differentiating

A positive scale common to all three increments lets us move both ends
of the chord to w by monotonicity of linear fractional functions.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Chord Middle

def term (t x a p q : ℝ) := (p-a)/(p-x)*((q-a)/(q-t))*(x-t)

variable {p q w t x a : ℝ}

theorem increment (ha : a < p) (ht : t < x) (hx : x < p) (hp : p < q) :
    Chord.dist p q x / Chord.dist p q t =
      1 + (q - p) / ((p - a) * (q - a)) * term t x a p q := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr (ht.trans hx)
  have h₃ := sub_pos.mpr (hx.trans hp)
  have h₄ := sub_pos.mpr ((ht.trans hx).trans hp)
  have h₅ := sub_pos.mpr ha
  have h₆ := sub_pos.mpr (ha.trans hp)
  rw [Chord.dist,Chord.dist,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,abs_of_pos h₄,term]
  field_simp
  ring

theorem fall (ht : a ≤ t) (hp : t < p) (hw : p < w) :
    (w - a) / (w - t) ≤ (p - a) / (p - t) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hp.trans hw)) (sub_pos.mpr hp)]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hw.le)]

theorem small (ha : a ≤ t) (ht : t < x) (hx : x < p) (hp : p < q) (hq : q < w) :
    0 ≤ term t x a w w ∧ term t x a w w ≤ term t x a p q := by
  have h₁ := sub_pos.mpr (ha.trans_lt (ht.trans (hx.trans (hp.trans hq))))
  have h₂ := sub_pos.mpr (hx.trans (hp.trans hq))
  have h₃ := sub_pos.mpr (ht.trans (hx.trans (hp.trans hq)))
  have h₄ := sub_pos.mpr ht
  have h₅ := sub_pos.mpr (ha.trans_lt (ht.trans hx))
  have h₆ := sub_pos.mpr hx
  rw [term,term]
  refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ h₄.le⟩
  exact mul_le_mul (fall (ha.trans ht.le) hx (hp.trans hq))
    (fall ha (ht.trans (hx.trans hp)) hq) (by positivity) (by positivity)

theorem large (ha : 0 < a) (hp : a < p) (h : p < q) (hw : q < w) :
    term 0 a a p q ≤ term 0 a a w w := by
  simp only [term,sub_zero,div_self (sub_pos.mpr hp).ne',
    div_self (sub_pos.mpr (hp.trans (h.trans hw))).ne',one_mul]
  apply mul_le_mul_of_nonneg_right _ ha.le
  have hq := ha.trans (hp.trans h)
  rw [div_le_div_iff₀ hq (hq.trans hw)]
  linarith only [mul_pos ha (sub_pos.mpr hw)]

theorem combine {k l m n b c d : ℝ} (hk : 0 < k)
    (hl : 0 ≤ l ∧ l ≤ b) (hm : 0 ≤ m ∧ m ≤ c) (hn : 0 ≤ n ∧ n ≤ d)
    (ht : (1 + k * b) * (1 + k * c) * (1 + k * d) < 1 + k * a) : l + m + n < a := by
  have h₁ := mul_nonneg hk.le hl.1
  have h₂ := mul_nonneg hk.le hm.1
  have h₃ := mul_nonneg hk.le hn.1
  have hh : (1+k*l)*(1+k*m)*(1+k*n) ≤ (1+k*b)*(1+k*c)*(1+k*d) := by
    have := hl.1
    have := hm.1
    have := hn.1
    have := hl.1.trans hl.2
    have := hm.1.trans hm.2
    gcongr
    all_goals first | exact hl.2 | exact hm.2 | exact hn.2
  apply lt_of_mul_lt_mul_left _ hk.le
  linarith only [hh.trans_lt ht,mul_nonneg h₁ h₂,mul_nonneg h₂ h₃,mul_nonneg h₁ h₃,
    mul_nonneg (mul_nonneg h₁ h₂) h₃]

end
end SPR.N8.Fourth
