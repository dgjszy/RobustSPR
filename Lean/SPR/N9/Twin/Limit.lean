import SPR.N9.Twin.Far

/-!
# The isolated factors at the physical origin and beyond one
-/
namespace SPR.N9.Twin
noncomputable section

open Set
variable {P Q : Segment}
namespace Nest
variable (N : Nest P Q)
include N

theorem zero : P.val 0 ≤ Q.val 0 := by
  by_contra! h
  let d := P.val 0 - Q.val 0
  have hd : 0 < d := sub_pos.mpr h
  have hr := neg_neg_of_pos (one_div_pos.mpr hd)
  have ht := N.compare hr.le (.inl le_rfl)
  have h₁ := (P.left_tail hr).2
  rw [neg_neg,one_div_one_div] at h₁
  have h₂ := (Q.left_tail hr).1
  unfold d at h₁
  linarith only [ht,h₁,h₂]

theorem large {a : ℝ} (ha : 1 ≤ a) : Q.val a ≤ P.val a := by
  by_contra! h
  let d := Q.val a - P.val a
  have hd : 0 < d := sub_pos.mpr h
  let r := a + 1 / d
  have hr : a < r := lt_add_of_pos_right _ (one_div_pos.mpr hd)
  have ht := N.compare hr.le (.inr ha)
  have h₁ := (Q.right_tail (ha.trans_lt hr)).1
  have h₂ := (P.right_tail (ha.trans_lt hr)).2
  have h₃ : 1 / (r - 1) ≤ d := by
    rw [div_le_iff₀ (sub_pos.mpr (ha.trans_lt hr))]
    unfold r
    linarith only [mul_le_mul_of_nonneg_left ha hd.le,mul_one_div_cancel hd.ne']
  unfold d at h₃
  linarith only [ht,h₁,h₂,h₃]

end Nest

end
end SPR.N9.Twin
