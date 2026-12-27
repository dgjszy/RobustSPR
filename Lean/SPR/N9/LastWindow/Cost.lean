import SPR.N9.LastWindow.Across
import SPR.N9.ArcPair.Transfer

/-!
# A second, independent restriction from an unmarked point

Test the real lower corner at j + M. The result is expressed in
M, the distance of d from j, and the first terminal distance only.
-/
namespace SPR.N9.LastWindow
noncomputable section
variable {M x C D : ℝ}

theorem cost (hm : 0 < M) (hx : 0 < x) (hd : 0 < D) (hc : D < C)
    (he : (M + C) * (M + D) * M / (M + M) ^ 2 <
      12 * ((x + C) * (x + D) * x / (x + M) ^ 2)) :
    x * D ^ 2 < 48 * M * (x + D) ^ 2 := by
  have ht := hd.trans hc
  have h₁ : C * D / (4 * M) ≤ (M + C) * (M + D) * M / (M + M) ^ 2 := by
    have e : (M + M) ^ 2 = 4 * M * M := by ring
    rw [e, mul_div_mul_right _ _ hm.ne']
    exact div_le_div_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hm.le) (le_add_of_nonneg_left hm.le)
        hd.le (add_pos hm ht).le) (by positivity)
  have h₂ : (x + C) * (x + D) * x / (x + M) ^ 2 ≤ (x + C) * (x + D) / x := by
    rw [div_le_div_iff₀ (by positivity) hx, mul_assoc _ x x, ← sq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.le (le_add_of_nonneg_right hm.le) 2) (by positivity)
  have h₃ := h₁.trans_lt (he.trans_le (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hx] at h₃
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [mul_lt_mul_of_pos_left h₃ hd,
    mul_pos (mul_pos (mul_pos hm (add_pos hx hd)) hx) (sub_pos.mpr hc)]

end
end SPR.N9.LastWindow

namespace SPR.N9.FreePin.Layout
noncomputable section
open LastWindow LastHermite
variable (M : Layout)

theorem unmarked_cost (h : M.lengthM < M.seven.t - M.D.w 7) :
    (M.seven.t - M.D.w 7) * (M.D.w 7 - M.D.w 5) ^ 2 <
      48 * M.lengthM * (M.seven.t - M.D.w 5) ^ 2 := by
  obtain ⟨L, H⟩ := M.obtain_tail
  have ht := M.seven.left 7 (by decide) (by decide)
  have hm := M.six.right 7 (by decide) (by decide)
  have hp : M.D.w 7 < M.D.w 7 + M.lengthM := lt_add_of_pos_right _ (sub_pos.mpr hm)
  have f := H.body_limit hp (show M.D.w 7 + M.lengthM < M.seven.t by linarith only [h])
  rw [lastBody, cubic_eq (hm.trans hp), cubic_eq (hm.trans ht)] at f
  have hd := M.ok.mono 5 7 (by decide) (by decide) (by decide)
  have hc := M.ok.mono 3 5 (by decide) (by decide) (by decide)
  have he := LastWindow.cost (M := M.lengthM) (sub_pos.mpr hm) (sub_pos.mpr ht)
    (sub_pos.mpr hd) (sub_lt_sub_left hc _)
  simp only [sub_add_sub_cancel] at he
  apply he
  convert f using 2 <;> unfold lengthM <;> ring

end
end SPR.N9.FreePin.Layout
