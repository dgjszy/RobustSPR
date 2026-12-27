import SPR.N9.Across45.Toll

/-!
# Both rows at the ends of the unmarked interval
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

variable {t : ℝ}

structure Inside (L : Layout) (t : ℝ) : Prop where
  lo : L.k < t
  hi : t < L.h

namespace Inside
variable {L} (I : L.Inside t)

theorem dk : L.d < L.k := L.dx.trans L.xk

include I

theorem dt : L.d < t := dk.trans I.lo
theorem vt : L.v < t := L.vd.trans I.dt
theorem pos : 0 < t := L.vpos.trans I.vt
theorem tj : t < L.j := I.hi.trans L.hj
theorem tN : t < L.N := I.tj.trans (L.jm.trans L.mN)
theorem tn : t < L.n := I.tN.trans (L.Nδ.trans L.δn)
theorem tl : t < L.l := I.tj.trans (L.jm.trans (L.mp.trans L.pl))

theorem peval : 0 < L.P.eval t := by
  rw [L.ok.weak_eval false]
  have hs := L.su.trans (L.uv.trans I.vt)
  have hr := L.rc.trans (L.ca.trans (L.ab.trans (L.bs.trans hs)))
  exact mul_pos (L.ok.lead _) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)) (sub_neg.mpr I.hi)) (sub_neg.mpr I.tl))

theorem teval : 0 < L.T.eval t := by
  rw [L.ok.weak_eval true]
  exact mul_pos (L.ok.lead _) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr (L.cu.trans (L.uv.trans I.vt))) (sub_pos.mpr I.dt))
    (sub_neg.mpr I.tj)) (sub_neg.mpr (I.tl.trans L.lz)))

theorem feval : L.F.eval t < 0 := by
  rw [L.ok.edge_eval false false]
  exact mul_neg_of_pos_of_neg (L.ok.top _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr (L.fu.trans (L.uv.trans I.vt)))
      (sub_pos.mpr (L.ix.trans (L.xk.trans I.lo)))) (sub_pos.mpr I.lo)) (sub_neg.mpr I.tn))

theorem heval : 0 < L.H.eval t :=
  L.ok.third true false (L.Bk.trans I.lo) (I.hi.trans L.hV)

theorem one : 0 < L.H₁.eval t :=
  L.ok.third true true (L.βv.trans I.vt) I.tN
end Inside

end
end SPR.N9.Across45.Layout
