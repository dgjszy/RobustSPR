import SPR.N8.TailPeak.Largest
import SPR.N8.TailPeak.ChordBound

/-!
# A half-step improvement at the peak from both width budgets
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)


theorem threshold (hs : 2 < P.slope) (hu : 2 < P.curve) (ha : P.A ≤ 3 / 2)
    (hc : (P.G - P.p₀) * P.ℓ < P.G * (P.p₀ - 1)) : 5 / 2 < P.G := by
  by_contra! hh
  have hg := hs.trans_le P.sg
  have he : P.e < 3 := by unfold e; linarith only [P.Ap,P.p₀G,hh]
  have hd := sub_pos.mpr hg
  have hp : 0 < P.charge 4 := by unfold charge; linarith only [P.gp',P.ℓp,he]
  have h₀ : 0 < P.V 4 ∧ (P.G - 2) * P.V 4 ≤ 2 * P.charge 4 := by
    have h := low_ratio P.Ap ha P.ep (show P.A + P.e < P.G by unfold e; linarith [P.p₀G])
      hg.le hh P.ℓp (by unfold e; linarith only [hc])
    unfold V charge
    constructor <;> linarith only [h.1,h.2]
  have ho : (P.G - 2) * (∑ i, P.odd i P.t * ((4 - i.val) * (5 - i.val - 2 * P.G))) ≤
      2 * (∑ i, P.odd i P.t * (4 - i.val)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h : (P.G - 2) * (5 - i.val - 2 * P.G) ≤ 2 := by
      linarith only [hh,mul_le_mul_of_nonneg_left
        (show 5 - (i.val : ℝ) - 2 * P.G ≤ 1 by
          linarith only [hg,Nat.cast_nonneg (α := ℝ) i.val]) hd.le]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (P.odd_nn i) (index i))]
  have hv : (P.G - 2) * (∑ i, P.even i P.t * P.bend (4 - i.val)) ≤
      2 * (∑ i, P.even i P.t * P.cost (4 - i.val)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have ht : (P.G - 2) * P.bend (4 - i.val) ≤ 2 * P.cost (4 - i.val) := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [mul_le_mul_of_nonneg_left (P.allFour i h₀.1 he) hd.le,
        mul_le_mul_of_nonneg_right h₀.2 (P.cost_pos (index i)).le]
    linarith only [mul_le_mul_of_nonneg_left ht (P.even_nn i)]
  linarith only [ho,hv,mul_le_mul_of_nonneg_left P.stationary.2 hd.le,P.balance,
    mul_lt_mul_of_pos_left hu (mul_pos hd P.spos'),mul_lt_mul_of_pos_left hs P.spos']

end Point

end
end SPR.N8.TailPeak
