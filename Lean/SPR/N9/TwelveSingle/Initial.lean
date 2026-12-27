import SPR.N9.TwelveSingle.Live

/-!
# The same width at the first pin and at the second even root
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem τa : C.τ < C.a := C.τr.trans C.ra
theorem τb : C.τ < C.b := C.τa.trans C.ab
theorem τw : C.τ < C.w := C.τb.trans (C.bc.trans C.cw)
theorem τs : C.τ < C.s := C.τw.trans C.ws
theorem τh' : C.τ < C.h := C.τs.trans (C.sd.trans C.dh)
theorem τl : C.τ < C.l := C.τh'.trans (C.hj.trans (C.jp.trans C.pl))
theorem τi : C.τ < C.i := C.τw.trans (C.wξ.trans (C.ξπ.trans C.πi))
theorem iγ : C.i < C.γ := C.iu.trans (C.uv.trans (C.vd.trans
  (C.dx.trans (C.xβ.trans (C.βk.trans C.kγ)))))
theorem γδ : C.γ < C.δ := C.γj.trans C.jδ

theorem first_spend : (C.F true).eval C.τ < C.E.eval C.τ := by
  rw [C.evalE,lt_sub_iff_add_lt,add_lt_iff_neg_left,C.evalF0]
  have hk := C.τi.trans (C.iu.trans (C.uv.trans (C.vd.trans (C.dx.trans (C.xβ.trans C.βk)))))
  have hn := hk.trans (C.kγ.trans (C.γδ.trans C.δn))
  exact mul_neg_of_pos_of_neg (C.lp _ _) (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (sub_pos.mpr C.ατ) (sub_neg.mpr C.τi))
    (sub_neg.mpr hk)) (sub_neg.mpr hn))

theorem first_gain : (C.F true).eval C.τ < (C.F true).eval C.i := by
  have he : C.E.eval C.τ ≤ C.E.eval C.i := (C.width true).mono C.τp.le C.τi.le
  have hz : (C.F false).eval C.i = 0 := by simp [C.evalF0]
  rw [C.evalE C.i,hz,sub_zero] at he
  exact C.first_spend.trans_le he

end
end SPR.N9.Pole44.Chart
