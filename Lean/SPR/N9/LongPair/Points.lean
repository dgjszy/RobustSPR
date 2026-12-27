import SPR.N9.LongPair.Fixed

/-!
# The three mixed contacts and the remote endpoint
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

theorem upper_zero {i : ℕ} {b : Bool} (m : Mark C.R i b)
    (hf : choice false i = true) (hh : choice true i = true) :
    (C.F false*C.H false*C.sheet true true).eval m.x = 0 := by
  rw [eval_mul,show (C.sheet true true).eval m.x = 0 from m.zero _ _ hf hh,mul_zero]

theorem signw : Signed true (C.Lp.eval C.w) := by
  have h := C.R.joint_sign C.six.live
  rw [C.six.cell] at h
  have hw : 0 < (joint C.box C.num).eval C.w := h
  have hξ := C.ξπ.trans (C.πu.trans (C.us.trans (C.sv.trans C.vi)))
  have hK := C.Kf.trans (C.fd.trans (C.dg.trans (C.gB.trans (C.BY.trans C.Yγ))))
  have hγ := C.γL.trans C.Lw
  have hN := C.wj.trans (C.jp.trans C.pN)
  have hm : 0 < C.mid C.w :=
    Coupled.middle C.weight_pos
      (C.πu.trans (C.us.trans (C.sv.trans (C.vi.trans (C.iK.trans hK)))))
      (hγ.trans (hN.trans C.Nδ)) (hξ.trans C.iK) (hK.trans (hγ.trans hN))
      hγ (hN.trans C.Nδ) (hK.trans hγ) hN
  have hw' := C.move.outside C.vf (C.fd.trans (C.dg.trans (C.gB.trans
    (C.BY.trans (C.Yγ.trans hγ)))))
  have hj : (C.F true*C.H true).eval C.w ≤ C.J.eval C.w := by
    rw [C.old_value,C.new_value]
    exact mul_le_mul_of_nonneg_right hw' hm.le
  change 0 < C.Lp.eval C.w
  rw [C.original,eval_add,eval_mul (p := C.F true*C.H true)] at hw
  rw [C.cross,eval_add,eval_mul (p := C.J)]
  exact hw.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj ((full_sheet C.R.ref false false).nonneg _ C.six.pos.le)))

theorem signo : Signed true (C.Lp.eval C.o) := by
  have h : (C.F false*C.H false*C.sheet true true).eval C.o = 0 := by
    rw [eval_mul,eval_mul,H,show (SPR.General.Loss.edge C.box true false).eval C.o = 0 from
      root_eval C.R.ref.stable true false 3,mul_zero,zero_mul]
  have ht := C.start_bounds.2.trans (C.ξv.trans (C.vf.trans (C.fq₀.trans (C.qW.trans C.Wo))))
  exact C.transfer h (mul_pos
    (mul_pos (sub_pos.mpr (C.start_bounds.1.trans_lt ht)) (sub_pos.mpr C.Wo))
    (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (C.move.wo.trans_lt C.Wo))))
    (joint_root C.R.ref true false 3)

end
end SPR.N9.LongPair.Chart
