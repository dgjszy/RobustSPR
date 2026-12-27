import SPR.N9.CrossedMean.Exterior
import SPR.N9.CrossedMean.Combine

/-!
# Eliminating every coefficient of the physical width

The two values on the affine minorant are paired with the actual fifth
reading and derivative. In the reverse chart the exponent zero is absent.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial CrossedPrice CrossedMean Terminal.Frame FourValues
noncomputable section

variable (M : Layout)

def paid :=
  M.profile M.fourH.t / (M.D.w 5 - M.fourH.t)

def paidSlope :=
  (deriv M.profile M.fourH.t + M.paid) / (M.D.w 5 - M.fourH.t)

theorem paid_pair (a b : ℝ) :
    a * M.paid + b * M.fourH.t * M.paidSlope =
      M.lo * action (M.D.W false) a (b * M.fourH.t) M.fourH.t := by
  have hp := sub_pos.mpr (M.fourH.right 5 (by decide) (by decide))
  rw [paidSlope, paid, (M.contact_at M.fourH).deriv, M.equal_at M.fourH, tariff, action]
  field_simp
  ring

/-- Every supporting line must pass this strict comparison on the same chart. -/
theorem affine_price_at {rev : Bool} (hm : MonicChart M.D rev) {t : ℝ}
    (hc : M.D.w 3 < t) (hu : t < M.four.t) (a b : ℝ)
    (ht : (M.five.t - M.first.t) * (4 / M.five.t) ≤
      endCost (M.D.w 3) (M.D.w 5) t M.fourH.t M.first.t M.five.t)
    (h : ∀ i : ℕ, i ≤ 4 → (rev = true → 0 < i) →
      M.fourH.t ^ i * (a + i * b) ≤
        CrossedMean.price (M.D.w 3) (M.D.w 5) t M.fourH.t M.first.t M.five.t i) :
    a * M.paid + b * M.fourH.t * M.paidSlope <
      (M.five.t - M.first.t) ^ 3 * ((M.D.Q false false).coeff 8 -
        M.last_at t / (M.D.w 7 - M.five.t) ^ 2 / (M.D.w 7 - M.first.t) ^ 2) := by
  obtain ⟨J, K, hj⟩ := M.crossing
  obtain ⟨hz, hx⟩ := M.early_late hj.early
  rw [M.paid_pair]
  have hp := (M.first.right 5 (by decide) (by decide)).trans (M.five.left 5 (by decide) (by decide))
  have hn := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (M.charge_at hu hj.early) (sq_nonneg (M.D.w 7 - M.five.t)))
    (sq_nonneg (M.D.w 7 - M.first.t))
  rw [← hj.early.top]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hn _)
    (pow_nonneg (sub_nonneg.mpr hp.le) 3))
  refine CrossedMean.estimate M.width_positive M.lop hj.early.sheet.degree
    M.first.pos (M.first.right 3 (by decide) (by decide))
    hc hu M.order_uv
    (M.first.right 5 (by decide) (by decide)) M.order_vx
    (M.five.left 5 (by decide) (by decide)) (M.five.right 7 (by decide) (by decide))
    hz hx ht ?_
  intro i hi hi'
  apply h i hi
  intro hr
  subst rev
  by_contra! hzero
  obtain rfl : i = 0 := by omega
  exact hi'.ne' hm.missing

/-- Immediate test at the second weak root. -/
theorem affine_price {rev : Bool} (hm : MonicChart M.D rev) (a b : ℝ)
    (ht : (M.five.t - M.first.t) * (4 / M.five.t) ≤
      endCost (M.D.w 3) (M.D.w 5) (M.D.w 4) M.fourH.t M.first.t M.five.t)
    (h : ∀ i : ℕ, i ≤ 4 → (rev = true → 0 < i) →
      M.fourH.t ^ i * (a + i * b) ≤
        CrossedMean.price (M.D.w 3) (M.D.w 5) (M.D.w 4) M.fourH.t M.first.t M.five.t i) :
    a * M.paid + b * M.fourH.t * M.paidSlope <
      (M.five.t - M.first.t) ^ 3 * ((M.D.Q false false).coeff 8 -
        M.last_min / (M.D.w 7 - M.five.t) ^ 2 / (M.D.w 7 - M.first.t) ^ 2) :=
  M.affine_price_at hm (M.ok.mono 3 4 (by decide) (by decide) (by decide))
    (M.four.left 4 (by decide) (by decide)) a b ht h

end
end SPR.N9.FreePin.Layout
