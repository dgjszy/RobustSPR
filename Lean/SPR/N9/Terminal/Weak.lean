import SPR.N9.Terminal.Order

/-!
# Actual scales and the two weak factors
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Frame
variable (C : Frame)

theorem high (t : ℝ) :
    C.Xw.eval t = C.hi*((t-C.r)*(t-C.s)*(t-C.h)*(t-C.l)) := by
  rw [Xw,taylor_eval,C.ok.hi_eval]
  unfold r s h l hi
  ring

theorem low (t : ℝ) :
    C.Vw.eval t = C.lo*((t-C.c)*(t-C.d)*(t-C.j)) := by
  rw [Vw,taylor_eval]
  conv => lhs; rw [C.ok.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  unfold c d j lo
  ring

theorem cd : C.c < C.d :=
  sub_lt_sub_right (C.ok.mono 3 5 (by decide) (by decide) (by decide)) _
theorem dj : C.d < C.j :=
  sub_lt_sub_right (C.ok.mono 5 7 (by decide) (by decide) (by decide)) _
theorem lop : 0 < C.lo := by
  have hh : 0 < C.Vw.eval C.q := by
    rw [Vw,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.sign false
  rw [C.low] at hh
  have hj := C.jp.trans (C.pN.trans (C.Nδ.trans C.δq))
  have hd := C.dj.trans hj
  exact pos_of_mul_pos_left hh (mul_pos
    (mul_pos (sub_pos.mpr (C.cd.trans hd)) (sub_pos.mpr hd)) (sub_pos.mpr hj)).le

theorem Fplus (t : ℝ) : (C.F true).eval t =
    C.lead true true * ((t-C.ρ)*(t-C.π)*(t-C.γ)*(t-C.δ)) := by
  rw [F,taylor_eval,C.ok.edge_eval]
  unfold ρ π γ δ lead
  ring

theorem Hplus (t : ℝ) : (C.H false).eval t =
    C.lead false false * (t*(t-C.ξ)*(t-C.K)*(t-C.N)) := by
  rw [H,taylor_eval,C.ok.edge_eval]
  unfold ξ K N lead zero
  ring

theorem Hminus (t : ℝ) : (C.H true).eval t =
    C.lead false true * ((t-C.ω)*(t-C.η)*(t-C.k)*(t-C.n)) := by
  rw [H,taylor_eval,C.ok.edge_eval]
  unfold ω η k n lead
  ring

end Frame

end
end SPR.N9.Terminal
