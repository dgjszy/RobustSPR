import SPR.N9.Tail667.Lower

/-!
# Clipping the third upper height at the weak height
-/
namespace SPR.N9.LastSeven.Scalar
noncomputable section

open LastSeven.Face
variable {O A B U V S P X R T C J K D I : ℝ}

theorem even_left {k b n j P : ℝ} (hk : 0 < k) (hb : k < b) (hj : 0 < j)
    (hp : b < P) (hn : P < n)
    (he : (P+j)*(P-k)*(n-P) ≤ (b+j)*(b-k)*(n-b)) :
    (n-P)*(b+P+j) < b*(b+j) := by
  have h₁ : (n-P)*(b+P+j-k) ≤ (b+j)*(b-k) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith only [he]
  have h₂ : n-P < b+j := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hb).le
    linarith only [h₁,mul_pos (sub_pos.mpr hn) (add_pos ((hk.trans hb).trans hp) hj)]
  linarith only [h₁,mul_pos hk (sub_pos.mpr h₂)]

theorem even_up {b b' J p s : ℝ} (hb : 0 < b) (ht : b ≤ b') (hj : 1 < J)
    (hp : 0 < p) (he : (s-p)*(b+p+J) < b*(b+J-1)) :
    (s-p)*(b'+p+J) < b'*(b'+J-1) := by
  have hx := add_pos (add_pos hb hp) (zero_lt_one.trans hj)
  have hh : s-p < b := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [he,hb,mul_pos hb hp]
  linarith only [he,mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (hh.le.trans ht)),mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ b+J-1 by linarith only [hb,hj])]

theorem from_width {b s p u r J : ℝ} (hb : 0 < b) (hj : 1 < J)
    (hp : 0 < p) (hr : p < r) (hu : r < u) (hs : u < s)
    (he : (s-p)*(b+p+J) < b*(b+J-1)) :
    s-p < b ∧ (u-p)*(u+J) < b*(b+J-1) ∧ (u-r)*(b+r+J) < b*(b+J-1) := by
  have ht : s-p < b := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ b+p+J)
    linarith only [he,mul_pos hb hp,hb]
  have hJ := zero_lt_one.trans hj
  refine ⟨ht,?_,?_⟩
  · apply lt_trans _ he
    exact mul_lt_mul (sub_lt_sub_right hs p) (by linarith only [hs,ht])
      (by linarith) (by linarith)
  apply lt_trans _ he
  linarith only [mul_pos (sub_pos.mpr hr) (show 0 < b+p+J-(s-r) by linarith),
    mul_pos (sub_pos.mpr hs) (show 0 < b+r+J by linarith)]

end
end SPR.N9.LastSeven.Scalar
