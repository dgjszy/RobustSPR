import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Target

/-!
# An explicit supporting line with integer coefficients
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem room (h : Fits A b) : Hi b.room A.room :=
  ((h.h.comp (A.HM.trans A.M1).le).mul
    (h.k.comp (A.KH.trans (A.HM.trans A.M1)).le)).trim A.room_one.le

theorem piece (h : Fits A b) : Lo b.piece (A.height (b.pivot A) * A.Z) :=
  h.height.mul h.tightenZ

theorem lean (h : Fits A b) :
    val b.lean * (1 - val b.length) ≤ val b.piece := by
  have hl := h.length.lt_one (A.jone h.pivot)
  have ht := vsub hl.le
  rw [vone] at ht
  rw [← ht]
  exact (mul_le_mul_of_nonneg_right (vle.mpr (min_le_right _ _)) (nn _)).trans
    (floor_div _ _)

theorem mean (b : Cell) :
    val b.mean ^ 2 ≤ val b.priceV * val b.room * val b.lean * val b.length := by
  have hh := ((Lo.self b.priceV).mul (Lo.self b.room)).mul (Lo.self b.length)
  apply (hh.mul (Lo.self b.lean)).square_root.trans
  exact le_of_eq (by ring)

theorem sum (h : Fits A b) : Lo b.sum A.μ := by
  have hs := A.price h.pivot h.piece.le h.length.le (nn _) (nn _) h.lean
    h.priceV.le (nn _) h.room.le (mean b)
  have hc := (Lo.self b.priceV).mul (Lo.compl (Hi.self b.room)
    (show val b.room ≤ 1 from atMost _))
  have hv := (hc.add (Lo.self b.piece)).add ((Lo.self b.mean).times 2)
  norm_num only [Nat.cast_ofNat] at hv
  unfold Cell.sum
  rcases le_total b.lean (down b.priceV (unit - b.room) + b.piece + 2 * b.mean)
    with he | he
  · exact (vsub he).le.trans ((sub_le_sub hv.le le_rfl).trans hs.le)
  · rw [Nat.sub_eq_zero_of_le he]
    exact Lo.zero A.μp.le

theorem joint (h : Fits A b) : Fits A b.joint :=
  { h.pay h.sum with z := h.tightenZ }

end Fits

end
end SPR.N8.Bounds566
