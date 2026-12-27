import SPR.N9.BothValues.Shorten

/-!
# An alternative cancellation using the value of the actual upper axis
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem push :
    (C.v-C.i) * (U C * (E C).eval C.u) <
      (C.v-C.K) * (T C * (E C).eval C.v) := by
  have hu := Set.left_mem_Icc.mpr C.uv.le
  have hv := Set.right_mem_Icc.mpr C.uv.le
  have h₁ := lhs_pos hu
  have h₂ := rhs_pos hv
  have h₃ : (C.v-C.i)*(lhs C C.u*rhs C C.v) < (C.v-C.K)*(lhs C C.v*rhs C C.u) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr C.ui).le
    have he := at_u C
    have hf := at_v C
    have hj : affine C C.v = (C.i-C.u)*(C.v-C.K) := by unfold affine; ring
    rw [hj] at hf
    rw [affine,sub_self,zero_mul,sub_zero] at he
    linarith only [congrArg (fun z => z * rhs C C.v) he,
      congrArg (fun z => z * rhs C C.u) hf,
      mul_pos (mul_pos (sub_pos.mpr C.iK) (sub_pos.mpr (iv C))) (mul_pos h₁ h₂)]
  have he := mul_lt_mul_of_pos_right h₃ (Wpos hv)
  rw [right_move] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos (lhs_pos hv) h₂).le
  linarith only [he,congrArg (fun z => z * rhs C C.v * (C.v-C.i)) (left_move C)]

def full := l C C.ρ * l C C.π * r C C.γ * r C C.δ

theorem upper_move :
    (C.F true).eval C.u = (C.F true).eval C.v * full C := by
  rw [C.Fplus,C.Fplus,← grow_eq C (ρv C) C.u,← grow_eq C (πv C) C.u,
    ← fall_eq C C.vγ C.u,← fall_eq C (vδ C) C.u]
  unfold full l r
  ring

theorem full_pos : 0 < full C :=
  mul_pos (mul_pos (mul_pos (lp C (C.ρη.trans C.ηu))
    (lp C (πu C))) (rp C C.vγ)) (rp C (vδ C))

theorem even_diff (z : ℝ) :
    (E C).eval z = (C.F true).eval z - (C.F false).eval z := by
  rw [Ew,Layout.W,Shift.Data.W,eval_sub]
  simp only [F,taylor_eval]

theorem lower_pin :
    (C.F true).eval C.v * full C < (E C).eval C.u := by
  rw [← upper_move,even_diff,lt_sub_iff_add_lt,add_lt_iff_neg_left,F_at]
  have hh : 0 < Fbar C C.u := by
    rw [Fbar]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (C.lead_pos _ _)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (αu C))
        (sub_pos.mpr (C.uv.trans (vY C)))) (sub_pos.mpr (C.uv.trans (vO C)))))
        neg_one_lt_zero
  exact mul_neg_of_neg_of_pos (sub_neg.mpr C.ui) hh

end
end SPR.N9.BothValues
