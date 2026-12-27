import SPR.N9.SecondBill.Both

/-!
# The fifth position contracts the shared pair even when h and Y are unordered
-/
namespace SPR.N9.EndPair
noncomputable section

open SecPair

namespace Contraction

variable {i m f d g h Y x : ℝ}

/-- Convert the secant reversal to the required product bound. -/
theorem product (hx : 0 < x) (xf : x < f) (fd : f < d) (if' : i < f)
    (h₁ : (h-x)*(Y-x)/(d-x) > (h-f)*(Y-f)/(d-f)) :
    (h-d)*(Y-d) < d*(d-i) := by
  rw [gt_iff_lt,div_lt_div_iff₀ (sub_pos.mpr fd) (sub_pos.mpr (xf.trans fd))] at h₁
  have hz : (h-d)*(Y-d) < (d-x)*(d-f) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr xf).le
    linarith only [h₁]
  exact hz.trans (mul_lt_mul_of_pos_right (sub_lt_self _ hx) (sub_pos.mpr fd) |>.trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_left if' d) (hx.trans (xf.trans fd))))

/-- Either the new pole is paid directly or the two cross ratios must be paired. -/
theorem split (hi : 0 < i) (id' : i < d) (dg : d ≤ g) (gh : g < h)
    (my : m < Y) (hm : m*(m-i) = (Y-m)^2)
    (h₀ : (h-d)*(Y-d) < d*(d-i)) :
    m ≤ g ∨ h + m ≤ g + Y := by
  rcases le_or_gt m g with h' | h'
  · exact Or.inl h'
  right
  have dm := dg.trans_lt h'
  have he : d*(d-i) < (Y-m)^2 := by
    rw [← hm]
    exact mul_lt_mul dm (sub_le_sub_right dm.le _) (sub_pos.mpr id')
      ((hi.trans id').trans dm).le
  have hl : h-d < Y-m := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr my).le
    rw [← sq]
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_left dm Y)
      (sub_pos.mpr (dg.trans_lt gh))).trans (h₀.trans he)
  linarith only [hl,dg]

end Contraction

end
end SPR.N9.EndPair
