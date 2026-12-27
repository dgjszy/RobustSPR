import SPR.N9.RatioCost.Cone

/-!
# A linear comparison of two secants from opposite convex triples
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- For a common upper model with values (1,Y,Z), compare a summand on 0,b,p. -/
structure Below (Y Z x y z : ℝ) : Prop where
  level : Y * z ≤ Z * y
  slope : (Y - 1) * (z - y) ≤ (Z - Y) * (y - x)

variable {b d x y z u v w Y Z : ℝ}

/-- Multiplying the determinant by yz leaves only two products of increments. -/
theorem below_of_convex (hb : 0 < b) (h : Rising d b z y 1) (q : Rising b d 1 v w) :
    Below (v / y) (w / z) 1 (1 / y) (1 / z) := by
  have hz := h.pos
  have hy := hz.trans_le h.xy
  constructor
  · field_simp
    exact q.yz
  have hs : (v - 1) * (y - z) ≤ (w - v) * (1 - y) := by
    have h₁ := mul_le_mul_of_nonneg_right h.turn (sub_nonneg.mpr q.xy)
    have h₂ := mul_le_mul_of_nonneg_right q.turn (sub_nonneg.mpr h.yz)
    apply le_of_mul_le_mul_left _ hb
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_left _ (mul_pos hy hz)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hy.le,hs]

theorem Below.sum {ι : Type*} (s : Finset ι) (a f g : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, Below Y Z 1 (f i) (g i)) :
    Below Y Z (∑ i ∈ s, a i) (∑ i ∈ s, a i * f i) (∑ i ∈ s, a i * g i) := by
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (h i hi).level (ha i hi)]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (h i hi).slope (ha i hi)]

end
end SPR.N9.RatioCost
