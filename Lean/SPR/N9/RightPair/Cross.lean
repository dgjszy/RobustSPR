import SPR.N9.RightPair.Second
import SPR.N9.RightPair.OddBound

/-!
# Signed endpoint data and the size of the odd debit
-/
namespace SPR.N9.RightPair
noncomputable section

open SecPair

namespace Odd
variable (P : Span) (g Y i δ : ℝ)

theorem signed {C : Jet} {σ : ℝ} (h : Price C (1+P.gap*σ) σ)
    (hs : 0 ≤ σ) (hg : g < P.p) (hy : Y < P.p) (hi : i < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q) :
    Crosses (cross P g Y δ C * (P.shift i)⁻¹) := by
  have hd := P.pos
  have hc : 0 < val C false :=
    (mul_pos (show 0 < 1+P.gap*σ by positivity) h.pos).trans_le h.first
  constructor
  · simp only [cross,val_mul,val_inv,Span.val_shift,Span.low]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hp) (mul_pos hc (mul_pos (sub_pos.mpr hg)
        (inv_pos.mpr (sub_pos.mpr hy)))).le) (inv_pos.mpr (sub_pos.mpr hi)).le
  simp only [cross,val_mul,val_inv,Span.val_shift,Span.high]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (mul_pos h.pos
    (mul_pos (sub_pos.mpr (hg.trans P.lt))
      (inv_pos.mpr (sub_pos.mpr (hy.trans P.lt))))).le)
    (inv_pos.mpr (sub_pos.mpr (hi.trans P.lt))).le

theorem debit_nonneg (hg : g < P.p) (hy : Y < P.p) (hi : i < P.p)
    (hp : P.p ≤ δ) (hq : δ ≤ P.q) : 0 ≤ debit P g Y i δ :=
  add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hq)
    (sub_pos.mpr (hg.trans P.lt)).le) (sub_pos.mpr (hi.trans P.lt)).le)
    (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp)
      (sub_pos.mpr hg).le) (sub_pos.mpr (hy.trans P.lt)).le)
      (mul_pos (sub_pos.mpr hy) (sub_pos.mpr hi)).le)

end Odd

end
end SPR.N9.RightPair
