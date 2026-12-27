import SPR.N9.LastSeven.Peel

/-!
# A common supporting line even when the two interpolation roots coincide
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

/-- Product of factors whose falls are supported after multiplying by v−t. -/
structure Fall (v x : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 0 < F x
  positive : ∀ t, t < v → 0 ≤ F t
  falls : ∀ t, t < v → (t-x)*(F t-F x) ≤ 0
  line : ∃ d, 0 ≤ d ∧ ∀ t, t < v → -d*(t-x) ≤ (v-t)*(F t-F x)

private theorem together {a b c : ℝ} (ha : a*b ≤ 0) (hb : a*c ≤ 0)
    (h : a = 0 → b = 0) : 0 ≤ b*c := by
  rcases lt_trichotomy a 0 with he|he|he
  · exact mul_nonneg (nonneg_of_mul_nonpos_right ha he)
      (nonneg_of_mul_nonpos_right hb he)
  · rw [h he,zero_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonpos_right ha he)
    (nonpos_of_mul_nonpos_right hb he)

theorem Fall.mul (h : Fall v x F) (k : Fall v x G) :
    Fall v x (fun t ↦ F t * G t) := by
  obtain ⟨d,hd,h₁⟩ := h.line
  obtain ⟨e,he,h₂⟩ := k.line
  have hf := h.pos
  have hg := k.pos
  refine ⟨mul_pos hf hg,fun t ht ↦ mul_nonneg (h.positive t ht) (k.positive t ht),?_,d*G x + e*F x,by positivity,?_⟩
  · intro t ht
    have ht₁ := h.falls t ht
    have ht₂ := k.falls t ht
    linarith only [mul_nonpos_of_nonneg_of_nonpos (h.positive t ht) ht₂,
      mul_nonpos_of_nonneg_of_nonpos hg.le ht₁]
  intro t ht
  have hm := together (h.falls t ht) (k.falls t ht)
    (by intro he; rw [sub_eq_zero.mp he,sub_self])
  linarith only [mul_le_mul_of_nonneg_left (h₁ t ht) hg.le,
    mul_le_mul_of_nonneg_left (h₂ t ht) hf.le,mul_nonneg (sub_pos.mpr ht).le hm]

end
end SPR.N9.Bow
