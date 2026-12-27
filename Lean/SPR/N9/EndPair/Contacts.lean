import SPR.N9.EndPair.Read

/-!
# One strict improvement and the two unchanged mixed readings
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem signw : Signed true (C.Lp.eval C.w) := by
  have hw : 0 < C.base.eval C.w := by
    have h := C.pin_sign 3 (C.tp _ (by decide))
    cases he : C.late <;> rw [he] at h <;> exact h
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
  have hj : (C.F true*C.H true).eval C.w ≤ C.newJ.eval C.w := by
    rw [C.old_value,C.new_value]
    exact mul_le_mul_of_nonneg_right hw' hm.le
  change 0 < C.Lp.eval C.w
  rw [C.original,eval_add,eval_mul (p := C.F true*C.H true)] at hw
  rw [C.cross,eval_add,eval_mul (p := C.newJ)]
  exact hw.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj (C.nonneg false false (C.xp 3 (by decide)))))

theorem signv : Signed true (C.Lp.eval C.v) := by
  rw [C.same (Or.inl rfl)]
  have h := C.pin_sign 6 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

theorem signf : Signed true (C.Lp.eval C.f) := by
  rw [C.same (Or.inr rfl)]
  have h := C.pin_sign 5 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

theorem signg : Signed false (C.Lp.eval C.g) := by
  rw [C.kept (C.atPin 4 (C.tp _ (by decide)) false (by cases C.late <;> decide)
    (by cases C.late <;> decide))]
  have h := C.pin_sign 4 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

end
end SPR.N9.EndPair.Chart
