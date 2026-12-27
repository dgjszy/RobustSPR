import SPR.N5.Proper.Physical

/-!
# Moving the two outer cuts by quadratic reciprocity

The middle cut m gives two reflected negative values. Taking one
minimum and one maximum leaves the three strict sign conditions in
place and additionally puts the two middle constructed roots in order.
-/

namespace SPR.N5.Proper

open General General.WideBoxes

noncomputable section

variable {a b c t m x y z : ℝ} {K : RawBox 5}

private theorem reciprocal (ha : 0 < a) (hc : 0 < c) (hm : 0 < m)
    (h : edge a b c m < 0) : edge a b c (a / (c * m)) < 0 := by
  have he : edge a b c (a / (c * m)) = a / (c * m^2) * edge a b c m := by
    unfold edge
    field_simp
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg (by positivity) h

private theorem convexity (hc : 0 < c) (h₁ : x ≤ y) (h₂ : y ≤ z) :
    (z - x) * edge a b c y ≤ (z - y) * edge a b c x + (y - x) * edge a b c z := by
  unfold edge
  linarith only [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h₁))
    (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (h₁.trans h₂)))]

private theorem left (hc : 0 < c) (h₁ : x ≤ y) (h₂ : y < z)
    (hy : 0 < edge a b c y) (hz : edge a b c z < 0) : 0 < edge a b c x := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr h₂.le)
  linarith only [convexity (a := a) (b := b) hc h₁ h₂.le,
    mul_pos (sub_pos.mpr (h₁.trans_lt h₂)) hy,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hz.le]

private theorem right (hc : 0 < c) (h₁ : x < y) (h₂ : y ≤ z)
    (hy : 0 < edge a b c y) (hx : edge a b c x < 0) : 0 < edge a b c z := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr h₁.le)
  linarith only [convexity (a := a) (b := b) hc h₁.le h₂,
    mul_pos (sub_pos.mpr (h₁.trans_le h₂)) hy,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂) hx.le]

theorem ordered (K : RawBox 5) (ht : 0 ≤ t) : el K t ≤ eu K t ∧ jl K t ≤ ju K t := by
  have ha := K.contains_polynomial K.lower fun i ↦ ⟨le_rfl, K.ordered i⟩
  exact ⟨(even_range ha ht).1.trans (even_range ha ht).2,
    (odd_range ha ht).1.trans (odd_range ha ht).2⟩

/-- Physical cuts with a bound on each of the two reflected points. -/
structure Cuts (K : RawBox 5) where
  l : ℝ
  m : ℝ
  r : ℝ
  hl : 0 < l
  lm : l < m
  mr : m < r
  eu_neg : eu K l < 0
  jl_pos : 0 < jl K l
  el_pos : 0 < el K r
  ju_neg : ju K r < 0
  even : K.upper 4 * l * m ≤ K.upper 0
  odd : K.upper 1 ≤ K.upper 5 * r * m

/-- The construction needs no nondegeneracy of either axis. -/
theorem cuts (hs : K.Stable) : Nonempty (Cuts K) := by
  obtain ⟨l, m, r, hl, lm, mr, he, hj, he', hj', he'', hj''⟩ := physical hs
  have hm := hl.trans lm
  have h₀ := upper_pos K 0
  have h₁ := upper_pos K 1
  have h₄ := upper_pos K 4
  have h₅ := upper_pos K 5
  let u := K.upper 0 / (K.upper 4 * m)
  let v := K.upper 1 / (K.upper 5 * m)
  have hu := div_pos h₀ (mul_pos h₄ hm)
  have h₂ : eu K u < 0 := reciprocal h₀ h₄ hm he'
  have h₃ : ju K v < 0 := reciprocal h₁ h₅ hm hj'
  refine ⟨min l u, m, max r v, lt_min hl hu,
    (min_le_left l u).trans_lt lm, mr.trans_le (le_max_left r v), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases min_choice l u with e | e <;> rw [e] <;> assumption
  · exact left (K.positive 5) (min_le_left l u) lm hj ((ordered K hm.le).2.trans_lt hj')
  · exact right (K.positive 4) mr (le_max_left r v) he'' ((ordered K hm.le).1.trans_lt he')
  · rcases max_choice r v with e | e <;> rw [e] <;> assumption
  · linarith only [(le_div_iff₀ (mul_pos h₄ hm)).mp (min_le_right l u)]
  · linarith only [(div_le_iff₀ (mul_pos h₅ hm)).mp (le_max_right r v)]

end
end SPR.N5.Proper
