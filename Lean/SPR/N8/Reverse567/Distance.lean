import SPR.N8.Reverse567.Limits
import SPR.N8.Reverse567.OddBudget

/-!
# True odd-root displacements after either choice of pivot (235)
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def reach (B : Frame) (w : ℝ) :=
  min w (min ((B.δ - B.n) * (B.n - B.i) / (B.k - w))
    ((B.k - B.i) * (B.n - B.i) / (B.n - B.i + (B.k - w))))

variable {w : ℝ} (P : B.Pivot w) (C : B.Coefficients)

include H P

theorem Data.baseLoss : (B.k - w) * (B.ξ - B.η) / (B.n - B.i) < B.gapH := by
  have he := H.shifted P
  rw [div_lt_iff₀ (sub_pos.mpr B.i_n)]
  have hh : 0 < B.gapH := sub_pos.mpr H.spread
  linarith only [he,mul_pos hh (sub_pos.mpr B.iA)]

theorem Data.contactGap :
    (B.x - w) * (B.x - B.v) / (B.n - B.v + (B.x - w)) < B.gapH := by
  have hx := sub_pos.mpr (P.wi.trans B.ix)
  have hk := sub_pos.mpr (P.wi.trans B.ik)
  have hv := sub_pos.mpr (B.vx.trans B.xn)
  apply lt_trans _ (H.longGap P)
  have h₁ : (B.x-w)*(B.x-B.v)/(B.n-B.v+(B.x-w)) <
      (B.x-w)*(B.x-B.A)/(B.n-B.A+(B.x-w)) := by
    rw [div_lt_div_iff₀ (add_pos hv hx) (add_pos (sub_pos.mpr B.An) hx)]
    linarith only [mul_pos (mul_pos hx (sub_pos.mpr B.Av)) (sub_pos.mpr (P.wi.trans B.i_n))]
  apply h₁.trans
  have h₂ : (B.x-w)/(B.n-B.A+(B.x-w)) < (B.k-w)/(B.n-B.A+(B.k-w)) := by
    rw [div_lt_div_iff₀ (add_pos (sub_pos.mpr B.An) hx)
      (add_pos (sub_pos.mpr B.An) hk)]
    linarith only [mul_pos (sub_pos.mpr B.An) (sub_pos.mpr B.xk)]
  rw [mul_div_right_comm,mul_div_right_comm (B.k-w)]
  exact mul_lt_mul_of_pos h₂ (sub_lt_sub_right B.xk _)
    (div_pos hx (add_pos (sub_pos.mpr B.An) hx)) (sub_pos.mpr B.Ak)

include C

theorem Data.reach : B.ξ - B.η < B.reach w := by
  have hk := sub_pos.mpr (P.wi.trans B.ik)
  have hi := sub_pos.mpr B.i_n
  have hr := (div_lt_iff₀ hi).mp (H.baseLoss P)
  have ht : B.gapH < B.δ-B.n := ((C.gap P).trans (C.last P)).trans_lt (sub_lt_sub_right B.Nδ _)
  rw [Frame.reach,lt_min_iff,lt_min_iff]
  refine ⟨by linarith only [B.ξπ,P.pπ,B.ηp],?_,?_⟩
  · rw [lt_div_iff₀ hk]
    linarith only [hr,mul_lt_mul_of_pos_right ht hi]
  · rw [lt_div_iff₀ (add_pos hi hk)]
    unfold gapH at hr
    linarith only [hr,mul_pos (sub_pos.mpr B.iA) hi]

theorem Data.distance :
    max ((B.x - w) * (B.x - B.v) / (B.n - B.v + (B.x - w))) (B.x - B.v - w) < B.δ - B.n := by
  have ht : B.gapH < B.δ-B.n := ((C.gap P).trans (C.last P)).trans_lt (sub_lt_sub_right B.Nδ _)
  refine max_lt ((H.contactGap P).trans ht) ?_
  unfold gapH at ht
  linarith only [ht,B.ξπ,P.pπ,B.ηp,B.xk,B.Av]

end Frame

end
end SPR.N8.Reverse567
