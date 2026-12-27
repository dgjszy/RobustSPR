import SPR.N9.Span45.Debit

/-!
# Either third root is an exact reading of the same corner
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

structure Probe (L : Layout) (t : ℝ) : Prop where
  at_root : t = L.h ∨ t = L.γ

namespace Probe
variable {L} {t : ℝ} (I : L.Probe t)
include I

theorem vt : L.v < t := L.next_pos I.at_root

theorem dt : L.d < t := by
  rcases I.at_root with rfl|rfl
  · exact L.dx.trans L.xh
  exact L.dx.trans L.xγ

theorem tj : t < L.j := by
  rcases I.at_root with rfl|rfl
  · exact L.hj
  exact L.γj

theorem pos : 0 < t := L.vpos.trans I.vt
theorem tm : t < L.m := I.tj.trans L.jm
theorem tp : t < L.p := I.tm.trans L.mp
theorem tN : t < L.N := I.tm.trans L.mN
theorem tO : t < L.O := I.tN.trans (L.Nδ.trans (L.δn.trans L.nO))
theorem tz : t < L.z := I.tp.trans L.pz

theorem teval : 0 < L.T.eval t := by
  rw [L.ok.weak_eval true]
  exact mul_pos (L.ok.lead _) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (L.cu.trans (L.uv.trans I.vt))) (sub_pos.mpr I.dt))
    (sub_neg.mpr I.tj)) (sub_neg.mpr I.tz))

theorem one : 0 < L.H₁.eval t :=
  L.ok.third true true (L.βv.trans I.vt) I.tN

theorem contact : L.K.eval t = t * L.T.eval t * L.H₁.eval t := by
  rw [K,Normal.Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X]
  rcases I.at_root with rfl|rfl
  · rw [show (L.D.P false).eval L.h = 0 from L.ok.w_zero false 2,zero_mul,zero_add]
  rw [L.ok.root false true 2,mul_zero,zero_add]
end Probe

end
end SPR.N9.Across45.Layout
