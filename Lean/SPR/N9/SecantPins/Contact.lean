import SPR.N9.SecantPins.Full

/-!
# The exact derivative at the right pin after removal of the crossing factors
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem difference (t : ℝ) :
    (t-C.i)*(affine C t*rhs C t)+(C.K-t)*num C t =
      affine C t * (C.F true).eval t * (C.sheet false false).eval t := by
  have hw : (E C).eval t = (C.F true).eval t - (C.F false).eval t := by
    rw [Ew,Layout.W,Shift.Data.W,eval_sub]
    simp only [F,taylor_eval]
  rw [rhs,num,lhs,big,actual,actual,hw,H_at,F_at]
  ring

theorem minimum_at_v : IsLocalMin
    (fun t => (t-C.i)*(affine C t*rhs C t)+(C.K-t)*num C t) C.v := by
  have hz : (C.sheet false false).eval C.v = 0 := by
    rw [sheet,taylor_eval,v,sub_add_cancel]
    exact C.fourH.zero _ _ (by decide) (by decide)
  have hc : ContinuousAt (fun t => affine C t * (C.F true).eval t) C.v := by
    unfold affine
    fun_prop
  have hh := hc.eventually (lt_mem_nhds (mul_pos (affine_pos (C := C) le_rfl) (Fv C)))
  filter_upwards [hh,lt_mem_nhds C.zero_v] with t ht hp
  simp only [difference,hz,mul_zero]
  exact mul_nonneg (le_of_lt ht) (((source C).ray false).2 t hp.le)

theorem at_pin :
    left C.i C.v + ((C.i-C.K)/affine C C.v + g C C.v) =
      left C.K C.v + f C C.v := by
  have hv : C.v ∈ Icc C.u C.v := right_mem_Icc.mpr C.uv.le
  have hi : Rate C.v (fun t => t-C.i) (left C.i C.v) := by
    unfold Rate left
    rw [mul_one_div,div_self (sub_pos.mpr (iv C)).ne']
    exact (hasDerivAt_id' _).sub_const _
  have hf := hi.mul ((affine_rate (C := C) le_rfl).mul (den_rate C hv))
  have hh := (Rate.linear C.Kv.ne').mul (num_rate hv)
  apply hf.equal hh (minimum_at_v C)
  · rw [difference,sheet,taylor_eval,v,sub_add_cancel,C.fourH.zero _ _ (by decide)
      (by decide),mul_zero]
  exact mul_pos (sub_pos.mpr (iv C)) (mul_pos (affine_pos le_rfl) (rhs_pos hv))

end
end SPR.N9.SecantPins
