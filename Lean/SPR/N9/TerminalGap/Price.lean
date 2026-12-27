import SPR.N9.TerminalGap.Physical
import SPR.N9.TailQuad.Extract

/-!
# A price on the upper residual before the last weak cubic root

The estimate involves no terminal pin positions. It only uses the
gap from the upper triple to the third weak cubic root.
-/
namespace SPR.N9
noncomputable section

theorem TerminalGap.enlarge {p q j t r : ℝ}
    (hp : j < p) (hq : j < q) (ht : t ≤ j)
    (h : r ^ 2 < (p - j) * (q - j)) :
    (j - t + r) ^ 2 < (p - t) * (q - t) := by
  have ha : 2*r ≤ (p-j)+(q-j) := by
    apply le_of_sq_le_sq _ (add_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le))
    linarith only [h,sq_nonneg (p-q)]
  linarith only [h,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)]

namespace FreePin.Layout.Tail
open Polynomial
variable {M : Layout} {L : ℝ[X]} (h : M.Tail L)
include h

/-- A radius estimate and the positive residue difference are applied
on the very same interval, including its two endpoints. -/
theorem cost {t r : ℝ} (hs : M.D.w 4 ≤ t) (ht : t ≤ M.D.w 7)
    (hr : r ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7)) :
    L.coeff 2 * (M.D.w 7 - t + r) ^ 2 < L.eval t := by
  have hp := M.seven.left 7 (by decide) (by decide)
  have hq := hp.trans M.order_pq
  have hv := h.lower t hs (ht.trans_lt hp)
  rw [← h.top] at hv
  exact (mul_lt_mul_of_pos_left (TerminalGap.enlarge hp hq ht hr) h.positive).trans hv

/-- All three prices concern the original upper spectrum, with its
actual leading coefficient. -/
theorem prices {t : ℝ} (hs : M.D.w 4 ≤ t) (ht : t ≤ M.D.w 7) :
    let j := M.D.w 7
    let d := j - M.six.t
    let k := L.coeff 2
    k * (j - t + 3 * d / 7) ^ 2 < L.eval t ∧
      (13 * d ≤ 4 * (j - M.D.w 4) → k * (j - t + d) ^ 2 < L.eval t) ∧
      (20 * d ≤ j - M.D.w 4 → k * (j - t + 3 * d / 2) ^ 2 < L.eval t) := by
  obtain ⟨_,a,b⟩ := M.separation
  refine ⟨h.cost hs ht ?_,fun u => h.cost hs ht (b u),fun u => h.cost hs ht ?_⟩
  · linarith only [a]
  · linarith only [h.spread u]

end FreePin.Layout.Tail
end
end SPR.N9
