import SPR.N8.Stack.Anchor

/-!
# The true distance product relative to the late quadratic radius
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

theorem center :
    P.L.val A.d * P.R.val A.d * ((A.d - A.v) ^ 2 * (A.d - A.u) ^ 2) ≥
      (A.d - A.e) * (A.d - A.p) * (A.d - A.s) * (A.d - A.i) * ((A.h - A.d) * (A.k - A.d))*
        (A.l - A.d) * (A.n - A.d) := by
  have h := A.center_bound
  have he := P.amount A.dp A.dN
  unfold g Q wall at he
  rw [div_mul_eq_mul_div,eq_div_iff A.dp.ne'] at he
  refine h.le.trans_eq ?_
  symm
  linear_combination -((A.d-A.v)^2*(A.d-A.u)^2)*he

/-- Quantitative separation at d, with both late true distances. -/
theorem gain (hm : A.b < P.R.m) :
    (A.h - A.d) * (A.k - A.d) * (A.l - A.d) * (A.n - A.d) <
      (A.d - A.u) * (A.d - A.v) * P.R.val A.d := by
  have h₁ := sub_pos.mpr A.ud
  have h₂ := sub_pos.mpr A.vd
  have ht := P.anchor hm
  unfold Central.Layout.part g at ht
  rw [mul_div_cancel₀ _ A.dp.ne'] at ht
  field_simp at ht
  have hx := mul_pos (mul_pos (mul_pos (sub_pos.mpr A.ed)
    (sub_pos.mpr (A.pe.trans_lt A.ed))) (sub_pos.mpr A.sd)) (sub_pos.mpr A.id')
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [P.center,mul_lt_mul_of_pos_right ht (mul_pos (mul_pos h₁ h₂) (P.pos hm le_rfl))]

end Slice

end
end SPR.N8.Stack
