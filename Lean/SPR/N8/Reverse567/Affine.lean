import SPR.N8.Reverse567.Distance

/-!
# Two lower affine functions for the odd gain
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def bias (B : Frame) (w : ℝ) := w+B.i
def driftK (B : Frame) (w : ℝ) := (B.k-w)/(B.n-B.i)
def prefactor (B : Frame) (w : ℝ) :=
  (B.p - w) / ((B.n - w) * (B.p - w + B.bias w))

variable {w : ℝ} (P : B.Pivot w) (C : B.Coefficients)

include H P C

theorem Data.firstAffine :
    1 + B.driftK w / (B.n - w) * (B.ξ - B.η) < B.ratioH w := by
  have hn := sub_pos.mpr (P.wi.trans B.i_n)
  have hi := sub_pos.mpr B.i_n
  have he := (H.baseLoss P).trans_le (C.gap P)
  unfold driftK
  field_simp at he ⊢
  linarith only [he]

theorem Data.secondAffine :
    B.prefactor w * (B.n - w + B.bias w) +
      B.prefactor w * B.driftK w * (B.ξ - B.η) < B.ratioH w := by
  have hp := sub_pos.mpr (wp P)
  have hn := sub_pos.mpr (P.wi.trans B.i_n)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have hc : 0 < B.bias w := add_pos P.pw B.ip
  have hs : 0 < B.sumH w := add_pos (add_pos P.pw B.ξp) B.Ap
  have hi := sub_pos.mpr B.i_n
  have he : B.bias w < B.sumH w := by
    unfold bias sumH
    linarith only [B.iA,B.ξp]
  have hg := (C.gap P).trans (C.last P)
  have hb : 0 < B.gapH := sub_pos.mpr H.spread
  have h₁ : (B.n-w+B.gapH+B.bias w)/(B.N-w+B.bias w) ≤
      (B.n-w+B.gapH+B.sumH w)/(B.N-w+B.sumH w) := by
    rw [div_le_div_iff₀ (add_pos hN hc) (add_pos hN hs)]
    linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_pos.mpr he).le]
  have h₂ : (B.p-w)/(B.p-w+B.bias w) < (B.N-w)/(B.N-w+B.bias w) := by
    rw [div_lt_div_iff₀ (add_pos hp hc) (add_pos hN hc)]
    linarith only [mul_pos (sub_pos.mpr B.pN) hc]
  have h₃ : B.prefactor w*(B.n-w+B.gapH+B.bias w) < B.ratioH w := by
    apply lt_of_lt_of_le _ (C.ratio P)
    have h₄ := mul_lt_mul_of_pos_right h₂ (add_pos (add_pos hn hb) hc)
    have h₅ := mul_le_mul_of_nonneg_left h₁ hN.le
    unfold prefactor
    field_simp at h₄ h₅ ⊢
    linarith only [mul_lt_mul_of_pos_right h₄ (add_pos (add_pos hn hb) hs),
      mul_le_mul_of_nonneg_right h₅ hp.le]
  have hf : 0 < B.prefactor w := div_pos hp (mul_pos hn (add_pos hp hc))
  have h₄ : B.driftK w*(B.ξ-B.η) < B.gapH := by
    rw [driftK,div_mul_eq_mul_div]
    exact H.baseLoss P
  linarith only [h₃,mul_lt_mul_of_pos_left h₄ hf]

end Frame

end
end SPR.N8.Reverse567
