import SPR.N8.RateTables12.Enter

/-!
# All endpoint choices for the tangent comparison
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


/-- The three lower bounds for the same physical ratio b. -/
structure Limits (Z e b : ℝ) : Prop where
  zp : 0 < Z
  ep : 0 < e
  e1 : e < 1
  first : 2 ≤ b * (Z * (1 + Z))
  line : 31 - 11 * Z ≤ 16 * b
  broad : 1 + e / (1 + Z) ≤ b

namespace Limits

variable {Z e b : ℝ} (L : Limits Z e b)
include L

theorem wa : 0 ≤ b * (Z * (1 + Z)) - 2 := sub_nonneg.mpr L.first
theorem wb : 0 ≤ 16 * b - (31 - 11 * Z) := sub_nonneg.mpr L.line

theorem wc : 0 ≤ b * (Z * (1 + Z)) - (Z * (1 + Z) + e * Z) := by
  have h := L.broad
  have hz := L.zp
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_right h hz.le]

theorem y_pos (h : 1 ≤ e * Z) : 1 < Z :=
  h.trans_lt (mul_lt_of_lt_one_left L.zp L.e1)

theorem y_upper (h : 1 ≤ e * Z) :
    0 ≤ (e * Z - 1) / (Z - 1) ∧ (e * Z - 1) / (Z - 1) < 1 ∧
    1 + (e * Z - 1) / (Z - 1) * (Z - 1)=e * Z := by
  have hp := sub_pos.mpr (L.y_pos h)
  exact ⟨div_nonneg (sub_nonneg.mpr h) hp.le,
    (div_lt_one hp).mpr (sub_lt_sub_right (mul_lt_of_lt_one_left L.zp L.e1) _),
    by rw [div_mul_cancel₀ _ hp.ne', add_sub_cancel]⟩

theorem bandA (h : Z < 4 / 5) : ∃ r, 0 ≤ r ∧ 4 * r / (5 + 5 * r)=Z := by
  have hp : 0 < 4 - 5 * Z := by linarith
  have hz := L.zp
  let r := 5 * Z / (4 - 5 * Z)
  have hr : 0 ≤ r := by unfold r;positivity
  refine ⟨r, hr, ?_⟩
  rw [div_eq_iff (by positivity : 0 < 5 + 5 * r).ne']
  unfold r
  field_simp
  ring

omit L in
theorem bandB (h : 4 / 5 ≤ Z) (h' : Z < 1) : ∃ r, 0 ≤ r ∧ (4 + 5 * r) / (5 + 5 * r)=Z := by
  have hp' := sub_pos.mpr h'
  have hp : 0 < 5 - 5 * Z := by linarith
  let r := (5 * Z - 4) / (5 - 5 * Z)
  have hr : 0 ≤ r := div_nonneg (by linarith) hp.le
  refine ⟨r, hr, ?_⟩
  rw [div_eq_iff (by positivity : 0 < 5 + 5 * r).ne']
  unfold r
  field_simp
  ring

omit L in
theorem bandC (h : 1 ≤ Z) (h' : Z < 6 / 5) : ∃ r, 0 ≤ r ∧ (5 + 6 * r) / (5 + 5 * r)=Z := by
  have hp : 0 < 6 - 5 * Z := by linarith
  let r := (5 * Z - 5) / (6 - 5 * Z)
  have hr : 0 ≤ r := div_nonneg (by linarith) hp.le
  refine ⟨r, hr, ?_⟩
  rw [div_eq_iff (by positivity : 0 < 5 + 5 * r).ne']
  unfold r
  field_simp
  ring

end Limits

end
end SPR.N8.RateTables12
