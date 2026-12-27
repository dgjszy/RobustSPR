import SPR.N8.Radius.Paid

/-!
# Adding the five earlier estimates and retaining the constant term
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem unpaid (h : Small P.toFrame) (B : Budget P) {d r : ℝ}
    (hd : 0 ≤ d) (hd' : floor P d + r ≤ 5 * (2 * P.A ^ 2 + 2 * (P.β - 1)))
    (hs : ∀ i, i ≠ 0 → Paid P d i)
    (h0 : 5 * P.S P.L (before P) * (P.even 0 P.t * P.bend (4 - (0 : Fin 5).val)) ≤
      floor P d * P.S P.L P.t * P.even 0 (before P) + r * P.S P.L P.t * P.S P.L (before P)) :
    False := by
  have hp : 0 < P.S P.L (before P) :=
    P.sp (P.range' (later P)).1 ((P.range' (later P)).2.trans P.tl)
  have hh : 0 < before P := P.hpos.trans (P.range' (later P)).1
  have he : (∑ i, P.even i (before P)) ≤ P.S P.L (before P) := by
    rw [P.evenSum]
    linarith only [P.left _ hh]
  have ha : 0 ≤ floor P d := by unfold floor; positivity
  have hh' : 5*P.S P.L (before P)*
      (∑ i, P.even i P.t * P.bend (4-i.val)) ≤
      floor P d*P.S P.L P.t*(∑ i, P.even i (before P))+r*P.S P.L P.t*P.S P.L (before P) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    have hi (i : Fin 5) :
        5*P.S P.L (before P)*(P.even i P.t*P.bend (4-i.val)) ≤
        floor P d*P.S P.L P.t*P.even i (before P)+
          (if i = 0 then r*P.S P.L P.t*P.S P.L (before P) else 0) := by
      split
      · subst i; exact h0
      · rw [add_zero]; exact hs i ‹_›
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  have ht := mul_lt_mul_of_pos_left (curve P h) (mul_pos P.spos' hp)
  linarith only [hh',ht,mul_le_mul_of_nonneg_right hd' (mul_pos P.spos' hp).le,
    mul_le_mul_of_nonneg_left he (mul_nonneg ha P.spos'.le),
    mul_le_mul_of_nonneg_left (P.bends B.highOdd) hp.le]

end
end SPR.N8.Radius
