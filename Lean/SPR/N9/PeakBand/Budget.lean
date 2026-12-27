import SPR.N9.PeakBand.Split

/-!
# A common upper bound on the early budget

After the fourth test has crossed one, s is bounded in terms of
the displacement W. The early tests are complementary shares of
a single budget Z. If Z reaches one, allocation gives a contradiction.
-/

noncomputable section
namespace SPR.N9.PeakBand

variable {W U r R z P c s e Y τ : ℝ}

variable {Z : ℝ}

theorem supply (hr : 0 < r) (hr' : r < R) (hP : R < P) (hs : P + R < z)
    (he : R < e) (he' : e < z)
    (hw : W * (z - r) = c - r) (hu : U * (P - R) = c - R)
    (ht : R * τ = r) (ha : W < Z * τ) (hb : U < Z * (1 - τ))
    (hc : s ≤ e + (z - e) * W) (hd : 12 * (z + e - R) * Z ≤ 17 * s) :
    Z < 1 := by
  have hR := hr.trans hr'
  have ht₀ := pos_of_mul_pos_right (hr.trans_eq ht.symm) hR.le
  have ht₁ : τ < 1 := (mul_lt_mul_iff_right₀ hR).mp (by rw [ht,mul_one]; exact hr')
  by_contra! hz
  have hm : R + (P - R) * Z ≤ (z - R) * Z := by
    linarith only [mul_le_mul_of_nonneg_left hz hR.le,
      mul_pos (sub_pos.mpr hs) (zero_lt_one.trans_le hz)]
  have hn : W * (z - R * τ) < (z - R) * Z * (1 - τ) := by
    rw [ht,hw]
    linarith only [hu,ht,mul_lt_mul_of_pos_right hb (sub_pos.mpr hP),
      mul_le_mul_of_nonneg_right hm (sub_pos.mpr ht₁).le]
  have h₀ : 2 * R < z := by linarith only [hs,hP]
  have h₁ := split_cost hR h₀ he he' hz (allocate hR h₀ ht₀ ht₁ hz ha hn)
  linarith only [h₁,hc,hd]

/-- The third and fourth tests demand more than the two shares. -/
theorem incompatible (hr : 0 < r) (hr' : r < R) (hP : R < P) (hs : P + R < z)
    (he : R < e) (he' : e < z)
    (hw : W * (z - r) = c - r) (hu : U * (P - R) = c - R)
    (ht : R * τ = r) (ha : W < Z * τ) (hb : U < Z * (1 - τ))
    (hc : s ≤ e + (z - e) * W) (hd : 12 * (z + e - R) * Z ≤ 17 * s)
    (hh : 1 ≤ U + W) : False := by
  linarith only [supply hr hr' hP hs he he' hw hu ht ha hb hc hd,ha,hb,hh]

end SPR.N9.PeakBand
end
