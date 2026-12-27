import SPR.N8.Reverse567.Order

/-!
# The actual odd gap prices both early contacts

Comparing D at the first two upper roots forces k−A to exceed ξ−η.
At an early contact one keeps a definite fraction of this cost.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

include H

theorem Data.spread : B.ξ - B.η < B.k - B.A := by
  have hh := H.dm B.ξp B.ξA
  simp only [D,Layout.highH,Layout.lowH,sub_self,mul_zero,zero_mul,zero_sub] at hh
  have ha : B.A < B.n := B.Av.trans (B.vd.trans (B.dx.trans (B.xk.trans
    (B.kY.trans (B.Yγ.trans B.γn)))))
  have h₁ : (B.ξ-B.η)*(B.n-B.A+B.k-B.ξ) ≤ (B.k-B.A)*(B.n-B.A) := by
    apply le_of_mul_le_mul_left _ (mul_pos B.gp (sub_pos.mpr B.ξA))
    linarith only [hh]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ha).le
  linarith only [h₁,mul_pos (sub_pos.mpr B.ηξ) (sub_pos.mpr B.ξk)]

theorem Data.budget : B.i - B.s + (B.ξ - B.η) < B.Y - B.s := by
  linarith only [H.spread,B.iA,B.kY]

theorem Data.oddLoss {w : ℝ} (hw : 0 < w) (hwη : w < B.η) :
    B.G * (B.A - w) * (B.N - w) * (B.Y - w) <
      B.g * (B.k - w) * (B.n - w) * (B.Y - w - (B.ξ - B.η)) := by
  have hwξ := hwη.trans B.ηξ
  have hn := hwη.trans B.ηn
  have hy := hwη.trans B.ηY
  have he := H.dm hw hwξ
  simp only [D,Layout.highH,Layout.lowH,sub_self,mul_zero,zero_mul,zero_sub] at he
  have hf : B.G*(B.A-w)*(B.N-w) <
      B.g*((B.k-w)*(B.n-w) - (B.ξ-B.η)*(B.n-w)) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hwξ).le
    have hp := mul_pos (mul_pos B.gp (sub_pos.mpr B.ηξ))
      (mul_pos (sub_pos.mpr hwξ) (sub_pos.mpr B.ξk))
    linarith only [hp,he]
  have hp := mul_pos (mul_pos B.gp (sub_pos.mpr B.ηξ))
    (mul_pos (sub_pos.mpr B.kY) (sub_pos.mpr hn))
  linarith only [mul_lt_mul_of_pos_right hf (sub_pos.mpr hy),hp]

end Frame

end
end SPR.N8.Reverse567
