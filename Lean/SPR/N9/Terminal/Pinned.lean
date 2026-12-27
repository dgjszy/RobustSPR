import SPR.N9.Terminal.Roots
import SPR.N9.PairWidth.End

/-!
# The original two contacts give one zero jet
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

open Set Topology

theorem pq : C.p < C.q := C.pN.trans (C.Nδ.trans C.δq)
theorem zp : 0 < C.p := (C.origin.trans C.ωr).trans
  (sub_lt_sub_right (C.seven.left 2 (by decide) (by decide)) _)
def B : Span := ⟨C.p,C.q,C.pq⟩

theorem pin (b : Bool) : (C.sheet false true).eval (C.B.node b) = 0 := by
  rw [Frame.sheet,taylor_eval]
  cases b
  · change (C.D.Q false true).eval (C.seven.t-C.zero+C.zero) = _
    rw [sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · change (C.D.Q false true).eval (C.sevenH.t-C.zero+C.zero) = _
    rw [sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

theorem flat : jet C.B (C.sheet false true) = 0 := by
  apply read_zero C.pin
  intro b
  have hp := C.zp.trans_le (C.B.lower b)
  have hm : IsLocalMin (fun t => (C.sheet false true).eval t) (C.B.node b) := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    rw [C.pin b,sheet,taylor_eval]
    exact (C.ok.sheet false true).nonneg _ (add_nonneg (le_of_lt ht) C.pos.le)
  exact hm.hasDerivAt_eq_zero ((C.sheet false true).hasDerivAt _)

theorem corner (u v : Bool) :
    C.sheet u v = C.Vw * C.H u + C.Xw * C.F v := by
  apply Polynomial.funext
  intro t
  simp only [sheet,Vw,Xw,H,F,taylor_eval,Data.Q,eval_add,eval_mul]

theorem cross :
    C.base = C.H true*C.F false*C.sheet false true + C.H false*C.F true*C.sheet true false := by
  apply Polynomial.funext
  intro t
  rw [Frame.base,taylor_eval,diagonal C.D false true]
  simp only [H,F,sheet,eval_add,eval_mul,taylor_eval,Bool.not_true,Bool.not_false]

end Chart

end
end SPR.N9.Terminal
