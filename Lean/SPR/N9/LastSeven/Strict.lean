import SPR.N9.LastSeven.Floor

/-!
# A strictly negative error at the first contact
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

theorem late_base : M.late M.a < M.κ * M.base M.a := by
  have hz := M.expression M.a false
  rw [M.reducedZero,zero_add,M.C_at] at hz
  have hd := sub_pos.mpr (M.af.trans M.fd)
  have hj := sub_pos.mpr (M.aw.trans M.wj)
  have hz' := sub_pos.mpr (M.aq.trans (M.qn.trans M.nz))
  have hp := mul_pos M.sp (mul_pos (mul_pos hd hj) hz')
  have ht : (M.r-M.a)*(M.s-M.a) < (M.c-M.a)*(M.η-M.a) := by
    rw [mul_comm (M.c-M.a)]
    exact M.start_rate.trans (mul_lt_mul_of_pos (sub_lt_sub_right (M.bρ.trans M.ρη) _)
      (sub_lt_sub_right M.uc _) (sub_pos.mpr M.ab) (sub_pos.mpr (M.au.trans M.uc)))
  have hr := sub_pos.mpr M.ar
  have hs := sub_pos.mpr (M.ar.trans M.rs)
  apply lt_of_mul_lt_mul_left _ (mul_pos hr hs).le
  calc
    _ < _ := mul_lt_mul_of_pos_right ht (mul_pos hp (M.higher M.aA M.aN M.aW))
    _ = (M.σ*((M.d-M.a)*(M.j-M.a)*(M.z-M.a))*(M.c-M.a)) *
        ((M.η-M.a)*M.price M.a) := by ring
    _ < _ := mul_lt_mul_of_pos_left M.discount (mul_pos hp (sub_pos.mpr (M.au.trans M.uc)))
    _ = _ := by rw [← hz]; ac_rfl

theorem strict_error : (M.reduced true).eval M.a < M.early M.a*M.base M.a := by
  apply sub_neg.mp
  rw [M.line_eq]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (M.au.trans M.uc))
    (sub_pos.mpr M.aξ)) (sub_neg.mpr M.late_base)

end
end SPR.N9.LastSeven.Face
