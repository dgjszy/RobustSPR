import SPR.N9.FreePin.Tangency

/-!
# A sharp threshold at the second weak even root
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem s_pos : 0 < C.s := C.origin.trans (C.ωr.trans
  (sub_lt_sub_right (C.ok.mono 2 4 (by decide) (by decide) (by decide)) _))

theorem sK : C.s < C.K := C.su.trans (C.ui.trans C.iK)

theorem s_val : C.Q C.s = C.Vw.eval C.s * (C.H false).eval C.s ∧
    (C.sheet true false).eval C.s = C.Vw.eval C.s * (C.H true).eval C.s := by
  have hx : C.Xw.eval C.s = 0 := by rw [C.toFrame.high]; ring
  simp only [Q,C.corner,eval_add,eval_mul,hx,zero_mul,add_zero,and_self]

theorem s_nonzero : 0 < C.Q C.s := by
  have hp : 0 < C.Vw.eval C.s := by
    rw [C.toFrame.low]
    have h₁ := sub_lt_sub_right (C.ok.mono 3 4 (by decide) (by decide) (by decide)) C.zero
    have h₂ := sub_lt_sub_right (C.ok.mono 4 5 (by decide) (by decide) (by decide)) C.zero
    exact mul_pos C.lop (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h₁)
      (sub_neg.mpr h₂)) (sub_neg.mpr ((show C.s < C.d from h₂).trans C.dj)))
  have ht : C.ξ < C.s := sub_lt_sub_right
    (C.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)) _
  have hn : C.K < C.N := C.Kx.trans (C.xk.trans (C.kY.trans (C.Yγ.trans C.γN)))
  rw [C.s_val.1,C.Hplus]
  exact mul_pos hp (mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos C.s_pos (sub_pos.mpr ht)) (sub_neg.mpr C.sK))
    (sub_neg.mpr (C.sK.trans hn))))

theorem threshold {g : ℝ} (hg : 0 ≤ g) (ha : C.oddTest C.a g)
    (hv : C.evenTest C.v g) (hy : C.oddTest C.y g) (hu : C.evenTest C.u g)
    (hs : C.π < C.s) :
    (C.F true).eval C.s * (C.H true).eval C.s ≤ g*C.price.eval C.s := by
  apply le_of_mul_le_mul_right _ C.s_nonzero
  have h := C.physical hg ha hv hy hu hs C.su
  rw [demand,toll,C.s_val.1,C.s_val.2] at h
  rw [C.s_val.1]
  linarith only [h]

end
end SPR.N9.FreePin.Layout
