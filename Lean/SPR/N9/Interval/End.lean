import SPR.N9.Interval.Price
import SPR.N9.Interval.Spectra
import SPR.N8.Vertical.Tangent

/-!
# The last derivative on the original quartic width
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Bands Shift Origin SPR.N8
open SPR.N8.Twin (Pair quad)
open Fourth Filter Topology

theorem cap {E : ℝ[X]} (hw : Middle.Width E) {y : ℝ} (hy : 0 < y) :
    Middle.slope E y ≤ 4 / y := by
  rw [Middle.slope,div_le_div_iff₀ (hw.pos _ hy) hy]
  have hd := hw.degree
  have hd' := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [hw.coeff 0,mul_nonneg (hw.coeff 1) hy.le,mul_nonneg (hw.coeff 2) (sq_nonneg y),
    mul_nonneg (hw.coeff 3) (pow_nonneg hy.le 3)]

namespace Source

variable (B : Source) {L M : Pair}

theorem pay {t : ℝ} (ht : 0 < B.small.eval t)
    (eq : ∀ z, B.small.eval z =
      B.small.coeff 8 * L.val z * M.val z * (B.layout.v - z) ^ 2 * (B.layout.u - z) ^ 2)
    (hp : 0 < t) :
    0 < L.val t ∧ 0 < M.val t := by
  rw [eq] at ht
  have hh := pos_of_mul_pos_left (pos_of_mul_pos_left ht (sq_nonneg _)) (sq_nonneg _)
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left hh (M.nn hp.le)) (B.top false).le,
    pos_of_mul_pos_right hh (mul_nonneg (B.top false).le (L.nn hp.le))⟩

theorem pay_y : 0 < B.small.eval B.layout.y := by
  have he := B.gap B.layout.y
  rw [B.square,show Vertical.line B.layout B.layout.y = 0 by simp [Vertical.line],
    zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  have ht : Vertical.four B.layout B.layout.y < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (B.layout.rc.trans B.layout.cy)) (sub_neg.mpr B.layout.cy))
      (sub_neg.mpr B.layout.dy)) (sub_pos.mpr B.layout.yj)
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.valid.lead ht)
      (B.good.pos _ B.layout.yp)
  linarith only [hn,he]

theorem tangent (eq : ∀ z, B.small.eval z =
    B.small.coeff 8 * L.val z * M.val z * (B.layout.v - z) ^ 2 * (B.layout.u - z) ^ 2) :
    let A := B.layout
    L.rate A.y + M.rate A.y + 2 / (A.y - A.v) + 2 / (A.y - A.u) =
      1 / (A.y - A.r) + 1 / (A.y - A.c) + 1 / (A.y - A.d) + 1 / (A.y - A.j) +
        Middle.slope B.width A.y := by
  let A := B.layout
  obtain ⟨h₁,h₂⟩ := B.pay B.pay_y eq A.yp
  have hv := A.vw.trans A.wy
  have hu := A.uw.trans A.wy
  have hq : Rate A.y (fun z ↦ B.small.eval z)
      (0 + L.rate A.y + M.rate A.y + 2 * (1 / (A.y - A.v)) + 2 * (1 / (A.y - A.u))) := by
    simp_rw [eq]
    exact ((((Rate.constant _).mul (Vertical.Sheets.pair_rate h₁)).mul
      (Vertical.Sheets.pair_rate h₂)).mul (Rate.linear hv.ne').square).mul
      (Rate.linear hu.ne').square
  have he : Rate A.y (fun z ↦ B.width.eval z) (Middle.slope B.width A.y) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.good.pos _ A.yp).ne']
    exact B.width.hasDerivAt _
  have ht := ((Rate.constant (B.P.coeff 4)).mul ((((Rate.linear (A.rc.trans A.cy).ne').mul
    (Rate.linear A.cy.ne')).mul (Rate.linear A.dy.ne')).mul (Rate.linear A.yj.ne))).mul he
  have hz : B.small.eval A.y + B.P.coeff 4 * Vertical.four A A.y * B.width.eval A.y = 0 := by
    rw [← B.gap,B.square]
    simp [Vertical.line,A]
  have hm : IsLocalMin (fun t ↦ B.small.eval t + B.P.coeff 4 * Vertical.four A t * B.width.eval t)
      A.y := by
    filter_upwards with t
    rw [hz,← B.gap,B.square]
    exact mul_nonneg (B.top true).le (sq_nonneg _)
  have h := hq.equal ht hm hz B.pay_y
  dsimp only
  linear_combination h

end Source
end
end SPR.N9.Interval

