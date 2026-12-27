import SPR.N9.ArcPair.Support

/-!
# Relative prices paid by a product of two positive upper tangents
-/
namespace SPR.N9.ArcPair
noncomputable section

variable {p q : ℝ} {f g : ℝ → ℝ}

theorem product (hf : Supported p q f) (hg : Supported p q g) :
    ∃ a : ℝ, 0 < a ∧ (q - p) * a < 2 ∧
      HasDerivAt (fun t => f t * g t) (f q * g q * a) q ∧
      4 * (f p * g p) ≤ f q * g q * (2 - (q - p) * a) ^ 2 := by
  obtain ⟨b, hb, db, eb⟩ := hf.rising
  obtain ⟨c, hc, dc, ec⟩ := hg.rising
  have h₁ := hf.upper
  have h₂ := hg.upper
  have ha := div_pos hb h₁
  have ha' := div_pos hc h₂
  refine ⟨_, add_pos ha ha',?_,?_,?_⟩
  · rw [mul_add]
    have q₁ : (q - p) * (b / f q) < 1 := by
      rw [← mul_div_assoc, div_lt_one h₁]
      linarith only [hf.pos, eb]
    have q₂ : (q - p) * (c / g q) < 1 := by
      rw [← mul_div_assoc, div_lt_one h₂]
      linarith only [hg.pos, ec]
    linarith
  · convert db.mul dc using 1
    field_simp
  · have hle := mul_le_mul eb ec hg.pos.le (hf.pos.le.trans eb)
    apply (mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 4 by norm_num)).trans
    field_simp
    nlinarith only [sq_nonneg ((q - p) * (b * g q - c * f q))]

/-- A downward jump relative to the product would reverse both strict inequalities. -/
theorem price {x y d u v a : ℝ} (hp : p < q) (hy : 0 < y)
    (hv : 0 < v) (ha : 0 < a) (hl : (q - p) * a < 2)
    (h : 4 * u ≤ v * (2 - (q - p) * a) ^ 2)
    (hval : x * v < y * u) (hd : d < y * a) :
    x < y ∧ (0 < x - y + (q - p) * d → 0 < d ∧
      4 * y * (x - y + (q - p) * d) < (q - p) ^ 2 * d ^ 2) := by
  have hz := sub_pos.mpr hp
  have hx : 4 * x < y * (2 - (q - p) * a) ^ 2 := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [hval, mul_le_mul_of_nonneg_left h hy.le]
  have hxy : x < y := by
    have hm : (2 - (q - p) * a) ^ 2 < 4 := by
      nlinarith only [mul_pos (mul_pos hz ha) (show 0 < 4 - (q - p) * a by linarith)]
    linarith only [mul_lt_mul_of_pos_left hm hy, hx]
  refine ⟨hxy, fun he => ?_⟩
  have h₁ : 0 < d := pos_of_mul_pos_right (show 0 < (q - p) * d by linarith) hz.le
  have h₂ : 0 < y * (2 - (q - p) * a) := mul_pos hy (sub_pos.mpr hl)
  have h₃ : y * (2 - (q - p) * a) < 2 * y - (q - p) * d := by
    linarith only [mul_lt_mul_of_pos_left hd hz]
  refine ⟨h₁,?_⟩
  nlinarith only [pow_lt_pow_left₀ h₃ h₂.le (show (2:ℕ) ≠ 0 by decide),
    mul_lt_mul_of_pos_left hx hy]

end
end SPR.N9.ArcPair
