import SPR.N8.Central.Separation

/-!
# An anchor bound at the middle odd root

The old product argument uses only a lower bound on the normalized value
at d. Keeping that value explicit lets us retain the last weak root.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central

/-- The sharp input to the central length argument. -/
theorem anchor (A : Data) : A.d * A.g A.d < A.part A.p A.i := by
  by_contra! hp
  have he : (A.d-A.e)*(A.d-A.p)*((A.d-A.s)/(A.d-A.u)) ≤ A.d*A.g A.d := by
    have h₁ := sub_pos.mpr A.ed
    have h₂ := sub_pos.mpr (A.pe.trans_lt A.ed)
    have h₃ := sub_pos.mpr A.sd
    have h₄ := sub_pos.mpr A.ud
    refine le_trans ?_ hp
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left A.iv.le _))
  have hu := A.up
  have hd := A.dp
  have h₁ := sub_pos.mpr A.ud
  have ht := A.slope A.sd.le le_rfl
  have hb : (A.d-A.e)*((A.u-A.s)/(A.d-A.u))*(1-A.p/A.u) ≤ A.g A.e := by
    field_simp at ht he ⊢
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right ht h₁.le,mul_le_mul_of_nonneg_right he hu.le]
  have hr : (A.u-A.s)*(1-A.p/A.u) < A.g A.e := by
    refine lt_of_lt_of_le ?_ hb
    apply mul_lt_mul_of_pos_right _ (sub_pos.mpr
      ((div_lt_one hu).mpr (A.pe.trans_lt (A.ea.trans A.au))))
    rw [← mul_div_assoc,lt_div_iff₀ h₁,mul_comm (A.d-A.e)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (A.ea.trans A.au) _) (sub_pos.mpr A.su)
  have hi : A.s-A.b < A.a-A.e := by
    by_contra! hh
    have hs := A.slope le_rfl A.sd.le
    rw [mul_div_mul_right _ _ A.sp.ne'] at hs
    linarith only [A.odd_order hh,mul_lt_mul_of_pos_right hr (sub_pos.mpr A.es),
      mul_le_mul_of_nonneg_right hs (sub_pos.mpr A.su).le]
  exact (not_lt.mpr (A.lower hi.le)) ((add_le_add hp
    (mul_le_mul_of_nonneg_left A.mass_lower A.rate_pos.le)).trans_lt A.upper)

/-- Both true positions can replace the fourth-cell test nodes. -/
theorem genuine (A : Data) :
    (A.h - A.d) * (A.k - A.d) * (A.l - A.d) < (A.d - A.u) * (A.d - A.v) * (A.N - A.d) := by
  have h₁ := sub_pos.mpr A.ud
  have h₂ := sub_pos.mpr A.vd
  have h₃ := sub_pos.mpr A.dN
  have h₄ := sub_pos.mpr (A.dN.trans A.Nn)
  have ht := anchor A
  unfold Layout.part at ht
  field_simp at ht
  have hx := mul_pos (mul_pos (mul_pos (sub_pos.mpr A.ed)
    (sub_pos.mpr (A.pe.trans_lt A.ed))) (sub_pos.mpr A.sd)) (sub_pos.mpr A.id')
  apply lt_of_mul_lt_mul_left _ (mul_pos hx h₄).le
  linarith only [A.center_bound,
    mul_lt_mul_of_pos_right ht (mul_pos (mul_pos h₁ h₂) (mul_pos h₃ h₄))]

end
end SPR.N8.Stack
