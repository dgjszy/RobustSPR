import SPR.N8.Reverse567.EvenBudget

/-!
# Independent amplitudes and the true odd tail (234)
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def gapH (B : Frame) := B.k-B.A-(B.ξ-B.η)
def ratioH (B : Frame) (w : ℝ) := B.G*(B.N-w)/(B.g*(B.n-w))
def sumH (B : Frame) (w : ℝ) := w+B.ξ+B.A

theorem An (B : Frame) : B.A < B.n :=
  B.Av.trans (B.vd.trans (B.dx.trans (B.xk.trans (B.kγ.trans B.γn))))

theorem Ak (B : Frame) : B.A < B.k :=
  B.Av.trans (B.vd.trans (B.dx.trans B.xk))

variable {w : ℝ} (P : B.Pivot w) (C : B.Coefficients)

include H P

theorem Data.shifted : (B.ξ - B.η) * (B.k - w) < B.gapH * (B.n - B.A) := by
  have hh := H.dm B.ξp B.ξA
  simp only [D,Layout.highH,Layout.lowH,sub_self,mul_zero,zero_mul,zero_sub] at hh
  have he : (B.ξ-B.η)*(B.n-B.A+B.k-B.ξ) ≤ (B.k-B.A)*(B.n-B.A) := by
    apply le_of_mul_le_mul_left _ (mul_pos B.gp (sub_pos.mpr B.ξA))
    linarith only [hh]
  unfold gapH
  linarith only [he,mul_pos (sub_pos.mpr B.ηξ) (sub_pos.mpr (B.ξπ.trans P.pπ))]

theorem Data.longGap :
    (B.k - w) * (B.k - B.A) / ((B.n - B.A) + (B.k - w)) < B.gapH := by
  rw [div_lt_iff₀ (add_pos (sub_pos.mpr B.An) (sub_pos.mpr (P.wi.trans B.ik)))]
  have he := H.shifted P
  unfold gapH at he ⊢
  linarith only [he]

theorem Data.shortGap :
    (B.ξ - B.η) * (B.k - w) / (B.n - B.A)
      < (B.k - w) * (B.k - B.A) / ((B.n - B.A) + (B.k - w)) := by
  have hn := sub_pos.mpr B.An
  have hk := sub_pos.mpr (P.wi.trans B.ik)
  rw [div_lt_div_iff₀ hn (add_pos hn hk)]
  have he := H.shifted P
  unfold gapH at he
  linarith only [mul_lt_mul_of_pos_left he hk]

omit H

include C

omit P in
theorem Coefficients.ratioBudget : B.g * B.gapH + (B.g - B.G) * B.sumH w ≤
    B.G * (B.N - w) - B.g * (B.n - w) := by
  have he := C.odd2
  unfold d2 at he
  unfold gapH sumH
  linarith only [he]

theorem Coefficients.gap :
    B.gapH ≤ (B.n - w) * (B.ratioH w - 1) := by
  have hp := sub_pos.mpr (P.wi.trans B.i_n)
  have hs : 0 < B.sumH w := add_pos (add_pos P.pw B.ξp) B.Ap
  have hg := B.gp
  unfold ratioH
  field_simp
  linarith only [C.ratioBudget (w := w),mul_nonneg (sub_nonneg.mpr C.odd3) hs.le]

theorem Coefficients.last :
    (B.n - w) * (B.ratioH w - 1) ≤ B.N - B.n := by
  have hp := sub_pos.mpr (P.wi.trans B.i_n)
  have hg := B.gp
  unfold ratioH
  field_simp
  linarith only [mul_le_mul_of_nonneg_right C.odd3 (sub_pos.mpr (P.wi.trans B.iN)).le]

theorem Coefficients.ratio :
    (B.N - w) * (B.n - w + B.gapH + B.sumH w)
      / ((B.n - w) * (B.N - w + B.sumH w)) ≤ B.ratioH w := by
  have hp := sub_pos.mpr (P.wi.trans B.i_n)
  have hs : 0 < B.sumH w := add_pos (add_pos P.pw B.ξp) B.Ap
  have hg := B.gp
  have hn := sub_pos.mpr (P.wi.trans B.iN)
  unfold ratioH
  field_simp
  linarith only [C.ratioBudget (w := w)]

end Frame

end
end SPR.N8.Reverse567
