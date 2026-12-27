import SPR.N9.SingleLate.Middle
import SPR.N9.SingleLate.Charges

/-!
# Apply the movable comparison at any positive step

If the point is beyond i, the trivial bound suffices. A zero rounded
denominator returns zero. The other cases use the comparison on the
actual open interval with that same point.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {v : State} {f : Early} {w : Fourth} {t : Layout} {y : Charges}

theorem point_le {d : ℕ} (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (hh : Fees y t) (hd : 0 < val d) :
    val (fee v f w y d) ≤ t.I := by
  let z := f.G + d
  have hs : t.s < val z := by
    unfold z
    rw [sum]
    exact h.G.trans_lt (lt_add_of_pos_right _ hd)
  have hp := t.sp.trans hs
  have he : val d ≤ val z - t.s := by
    unfold z
    rw [sum]
    linarith only [h.G]
  unfold fee
  dsimp only
  split
  · rename_i hv
    apply down t.Ip.le
    have hb : val (v.x + v.extra) ≤ t.I := by
      have hz := addL a.x a.extra
      linarith only [hz,dI t]
    have hn := h.n.trans (t.nk.trans (t.kX.trans t.XI)).le
    have hf := Dyadic.le.mpr (Nat.ble_eq.mp hv)
    rw [mul_comm]
    exact hf.trans (prod_lower le_rfl (lower_hi hn hb))
  split
  · rw [zero]
    exact t.Ip.le
  rename_i hz
  apply down t.Ip.le
  rw [mul_comm t.I]
  rcases le_or_gt t.i (val z) with hi|hi
  · have hf : 1 ≤ val z * t.I := by
      rw [Layout.I,mul_one_div]
      exact (one_le_div (one_pos.trans t.wi)).mpr hi
    exact (Dyadic.le.mpr (Nat.sub_le _ _)).trans (unit.le.trans hf)
  have hn : 0 < val (denD v z y.h) :=
    positive.mpr (Nat.pos_of_ne_zero (by simpa using! hz))
  exact compare_le u a h e hh.h he hs hi hn

theorem middle_le (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (hh : Fees y t) : val (middle v f w y) ≤ t.I := by
  unfold middle
  dsimp only
  refine lower_hi (lower_hi (lower_hi a.i ?_) ?_) (lower_hi (lower_hi ?_ ?_) ?_)
  all_goals
    apply point_le u a h e hh
    exact positive.mpr (by decide)

end SPR.N9.SingleLate
end
