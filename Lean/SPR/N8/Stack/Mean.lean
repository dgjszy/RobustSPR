import SPR.N8.Stack.Product

/-!
# A single geometric mean for both late even distances
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def Y (_ : Model A) := A.y-A.d
def χ' (u : ℝ) := (u-B.Y)/(u-B.X)

theorem xy : B.X < B.Y := sub_lt_sub_right A.xy _
theorem yh : B.Y < B.H := sub_lt_sub_right A.yh _
theorem yj : B.Y < B.J := B.yh.trans B.hj'
theorem yl : B.Y < B.Λ := B.yj.trans B.jl'
theorem xj' : B.X < B.J := B.xy.trans B.yj
theorem xl : B.X < B.Λ := B.xy.trans B.yl
theorem ex : B.χ A.y B.top = B.χ' B.J := by unfold χ χ' X Y J; ring_nf
theorem exH : B.χ A.y A.h = B.χ' B.H := by unfold χ χ' X Y H; ring_nf
theorem exG : B.χ A.y B.G = B.χ' (B.G - A.d) := by unfold χ χ' X Y; ring_nf

theorem mean : B.cost ≤ B.χ' B.Λ ^ 2 := by
  have hu := sub_pos.mpr (B.xj'.trans B.upper)
  have hw := sub_pos.mpr (B.xj'.trans B.lower)
  have hl := sub_pos.mpr B.xl
  have hs : 0 ≤ B.U+B.W-2*B.Λ := by
    have he := congrArg (fun z => 4*z) B.sqla
    dsimp only at he
    nlinarith only [he,B.up,B.Wp,sq_nonneg (B.U-B.W)]
  have hp := B.Xp
  have hy := hp.trans B.xy
  have ht : 0 ≤ B.Λ^2-B.X*B.Y := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul B.xl.le B.yl.le hy.le B.lap.le)
  have hc : B.cost = B.χ' B.U*B.χ' B.W := by unfold cost χ χ' U W X Y; ring_nf
  rw [hc,χ',χ',χ',div_pow,div_mul_div_comm,div_le_div_iff₀ (mul_pos hu hw) (sq_pos_of_pos hl)]
  have hv := mul_nonneg (mul_nonneg hs ht) (sub_pos.mpr B.xy).le
  linear_combination hv - ((B.Λ-B.X)^2-(B.Λ-B.Y)^2)*B.sqla

theorem far : (B.J - B.X) * (B.J - B.Y) < (B.Λ - B.J) ^ 2 := by
  have h := B.cost_gt.trans_le B.mean
  rw [B.ex,χ',χ',div_pow,div_lt_div_iff₀ (sub_pos.mpr B.xj')
    (sq_pos_of_pos (sub_pos.mpr B.xl))] at h
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.xy).le
  linarith only [h]

end Model

end
end SPR.N8.Stack
