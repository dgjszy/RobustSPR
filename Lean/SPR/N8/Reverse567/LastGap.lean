import SPR.N8.Reverse567.Poles

/-!
# The terminal weak pole is strictly beyond the secant price
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

variable {w : ℝ} (P : B.Pivot w)

include H P

theorem Data.lastPrice (hc : B.Curved) :
    (B.p - B.γ) * B.q / B.γ < B.l - B.q := by
  have ht := div_pos (mul_pos (sub_pos.mpr B.γp') B.qp) B.γp
  have hs : B.M w B.p < B.rightPole w/(B.l-B.p) := by
    rw [M]
    exact add_lt_of_neg_left _ (div_neg_of_pos_of_neg P.left (sub_neg.mpr B.hp'))
  have hd : B.rightPole w/((B.l-B.p)*(B.l-B.q)) < B.sec w := by
    rw [sec]
    exact lt_add_of_pos_left _ (div_pos P.left (mul_pos_of_neg_of_neg (sub_neg.mpr B.hp')
      (sub_neg.mpr (B.hp'.trans B.pq))))
  have he := (one_div_pos.mpr (sub_pos.mpr (P.wi.trans B.iγ))).trans (H.intercept P hc)
  rw [valueAt] at he
  have hr := ((mul_lt_mul_of_pos_left hd ht).trans (sub_pos.mp he)).trans hs
  have hp := sub_pos.mpr B.pl
  have hq := sub_pos.mpr B.ql
  have hb := P.right
  field_simp at hr
  linarith only [hr]

theorem Data.lastGap (hc : B.Curved) : B.n - B.γ < B.l - B.δ := by
  have h₁ : B.p-B.γ < (B.p-B.γ)*B.q/B.γ := by
    rw [lt_div_iff₀ B.γp]
    exact mul_lt_mul_of_pos_left (B.γp'.trans B.pq) (sub_pos.mpr B.γp')
  linarith only [h₁,H.lastPrice P hc,B.np',B.δq]

end Frame

end
end SPR.N8.Reverse567
