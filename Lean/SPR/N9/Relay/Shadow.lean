import SPR.N9.Relay.Read

/-!
# The retained four factors at the first weak root
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def phi (t : ℝ) := (1-t/T.c)*(1-t/T.d)*(1-t/T.z) /
  ((1-t/T.u)^2*(1-t/T.v)*(1-t/T.q))

theorem bound : T.U < T.cells.H := by
  have hh : T.widthO.eval 0 ≤ T.widthO.eval T.r := by
    rw [eval_eq_sum_range,eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ le_rfl T.rp.le i) (T.ok.widths true i)
  have hp : 0 < T.F.C.eval 0 := T.ok.start true
  apply T.cells.compare T.order T.qzero T.npos T.fees T.budget
  apply (mul_le_mul_of_nonneg_right T.slope_bound T.U_pos.le).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (mul_pos T.rp hp).le) T.U_pos.le).trans
  rw [T.second,T.right_fit.read,T.left_fit.read]

theorem phi_lt_one : T.phi T.r < 1 := by
  have hu := sub_pos.mpr ((div_lt_one T.up).mpr T.ru)
  have hv := sub_pos.mpr ((div_lt_one T.vp).mpr T.F.rv)
  have hq := sub_pos.mpr ((div_lt_one T.qp).mpr T.rq)
  have hj := sub_pos.mpr ((div_lt_one T.jp').mpr T.rj)
  rw [phi,div_lt_one (mul_pos (mul_pos (sq_pos_of_pos hu) hv) hq)]
  apply lt_of_mul_lt_mul_right _ hj.le
  have h := T.bound
  change (1-T.r/T.c)*(1-T.r/T.d)*(1-T.r/T.j)*(1-T.r/T.z) <
    (1-T.r/T.q)*(1-T.r/T.j)*(1-T.r/T.v)*(1-T.r/T.u)^2 at h
  convert h using 1 <;> ring

theorem distance : 2 * T.c < T.u + T.r := by
  have hh := T.phi_lt_one
  have hu := sub_pos.mpr ((div_lt_one T.up).mpr T.ru)
  have hv := sub_pos.mpr ((div_lt_one T.vp).mpr T.F.rv)
  have hq := sub_pos.mpr ((div_lt_one T.qp).mpr T.rq)
  have hc := sub_pos.mpr ((div_lt_one T.cp).mpr T.F.rc)
  rw [phi,div_lt_one (mul_pos (mul_pos (sq_pos_of_pos hu) hv) hq)] at hh
  have hm := sub_le_sub_left (div_lt_div_of_pos_left T.rp T.vp T.F.vd).le 1
  have hn := sub_le_sub_left (div_lt_div_of_pos_left T.rp T.qp T.qz).le 1
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hm hc.le) hn hq.le
    (mul_pos hc (hv.trans_le hm)).le
  have hx := ht.trans_lt hh
  have ha := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hx hq.le) hv.le
  have h₁ := T.up
  have h₂ := T.cp
  field_simp at ha
  have h₃ : T.c*(2*T.u-T.r) < T.u^2 := by
    apply lt_of_mul_lt_mul_left _ T.rp.le
    linarith only [ha]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (show T.r < 2*T.u by
    linarith only [T.ru,T.up])).le
  linarith only [h₃,mul_pos T.rp (sub_pos.mpr T.ru)]

end Rows

end
end SPR.N9.Relay

