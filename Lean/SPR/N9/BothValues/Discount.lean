import SPR.N9.BothValues.UpperAxis

/-!
# The full upper axis pays both the residual value and a root separation
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem second_bill : bill C < full C * r C C.N := by
  have h₁ := later C C.vγ (C.γn.trans C.ny)
  have h₂ := later C (vN C) C.Nδ
  have h := mul_lt_mul_of_pos_of_nonneg' h₁ h₂.le (rp C (vδ C)) (rp C C.vγ).le
  have hp := mul_pos (mul_pos (lp C (C.ρη.trans C.ηu)) (lp C (πu C))) (rp C (vδ C))
  unfold bill full
  linarith only [mul_lt_mul_of_pos_right h hp]

theorem full_paid : T C < saving C * full C * (r C C.Y*r C C.O) := by
  have h := compare_core C (show r C C.O ≤ r C C.O from le_rfl)
  have hp : 0 < part C := mul_pos (mul_pos (mul_pos (lp C (cu C)) (lp C (ξu C)))
    (rp C (vj C))) (lp C C.zero_u)
  apply h.trans
  convert mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (second_bill C) (rp C (vY C)))
    (mul_pos hp (rp C (vO C))) using 1
  unfold saving part
  ring

def share :=
  ((C.v-C.K)*(E C).eval C.v)/((C.v-C.i)*(C.F true).eval C.v)

theorem share_pos : 0 < share C :=
  div_pos (mul_pos (sub_pos.mpr C.Kv) (Wpos (Set.right_mem_Icc.mpr C.uv.le)))
    (mul_pos (sub_pos.mpr (iv C)) (Fv C))

theorem share_lt : share C < 1 := by
  have h : (E C).eval C.v < (C.F true).eval C.v := by
    rw [even_diff]
    exact sub_lt_self _ (Fv_pos C)
  rw [share,div_lt_one (mul_pos (sub_pos.mpr (iv C)) (Fv C))]
  exact mul_lt_mul_of_pos_of_nonneg' (sub_lt_sub_left C.iK _) h.le
    (Wpos (Set.right_mem_Icc.mpr C.uv.le)) (sub_pos.mpr (iv C)).le

/-- The same share will also occur on the opposite side of v. -/
theorem finite : r C C.d < share C * (r C C.Y*r C C.O) := by
  have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lower_pin C) (Upos C))
    (sub_pos.mpr (iv C))
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (full_paid C)
    (Wpos (Set.right_mem_Icc.mpr C.uv.le))) (sub_pos.mpr C.Kv)
  have hh := h₁.trans ((push C).trans h₂)
  rw [share,div_mul_eq_mul_div,lt_div_iff₀ (mul_pos (sub_pos.mpr (iv C)) (Fv C))]
  apply lt_of_mul_lt_mul_left _ (mul_pos (paid C) (full_pos C)).le
  rw [show U C = saving C * r C C.d by unfold U saving; ring] at hh
  linarith only [hh]

theorem range : right C.d C.v - right C.Y C.v <
    right C.O C.v * (1+(C.v-C.u)*right C.Y C.v) := by
  have h := (finite C).trans (mul_lt_of_lt_one_left
    (mul_pos (rp C (vY C)) (rp C (vO C))) (share_lt C))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr C.uv).le
  unfold r fall at h
  linarith only [h]

end
end SPR.N9.BothValues
