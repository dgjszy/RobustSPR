import SPR.N9.Tilt.Rates

/-!
# Slope and quadratic separation at a marked point
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



open Quintic

namespace Split

variable {p : ℝ[X]} (S : Split p) {a y : ℝ}

private theorem times_curve {m : ℕ} {q : ℝ[X]} {u v : ℝ} (h : Terms q m u v)
    (A : Pair) : Terms (q * curve A) (m + 2) u (v - u * (2 * A.m)) := by
  have h₁ := (h.times 0).times (2*A.m)
  have h₂ := Terms.lower (m := m+2) ((natDegree_C_mul_le A.p q).trans
    (h.degree.trans (Nat.le_succ _)))
  rw [coeff_eq_zero_of_natDegree_lt
    ((natDegree_C_mul_le A.p q).trans_lt (h.degree.trans_lt (Nat.lt_succ_self _)))] at h₂
  convert h₁.plus h₂ using 1
  · unfold curve
    rw [map_zero]
    ring
  · ring
  ring

theorem fourth : p.coeff 4 = p.coeff 5 * (S.θ - 2 * S.A.m - 2 * S.B.m) := by
  have ht := times_curve (times_curve ((Terms.line (-S.θ)).scale (p.coeff 5)) S.A) S.B
  rw [map_neg,sub_neg_eq_add,← S.factor] at ht
  exact ht.next.trans (by ring)

theorem first_center (ha : 0 < a) (hp : 0 < p.eval a)
    (he : 1 / a < p.derivative.eval a / p.eval a) : S.A.m < a := by
  by_contra! hh
  obtain ⟨hg,hb⟩ := S.above ha hp
  have h₁ : a^2 ≤ S.A.p :=
    (pow_le_pow_left₀ ha.le hh 2).trans (S.A.bound (ha.le.trans hh))
  have h₂ : S.rate a ≤ 0 := by
    unfold rate
    apply mul_nonpos_of_nonneg_of_nonpos S.qp.le
    have h₃ : S.θ ≤ S.θ * S.A.p / a^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ha)]
      gcongr
      exact S.tp.le
    linarith only [hh,h₃]
  rw [S.normalized ha hp] at he
  have h₄ := div_nonpos_of_nonpos_of_nonneg h₂ hg.le
  have h₅ : 2*(a-S.B.m)/S.B.val a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hh,S.order]) hb.le
  linarith only [he,h₄,h₅]

end Split

/-- Numerator of the derivative of the quadratic divided by the square at y. -/
def phi (B : Pair) (y t : ℝ) := B.val t - (B.m - t) * (y - t)

theorem switch (B : Pair) (a y : ℝ) :
    phi B y a = B.val y - (y - B.m) * (y - a) := by
  unfold phi Pair.val quad
  ring

theorem between {a y : ℝ} {B : Pair} (ha : 0 < a) (hy : a < y)
    (hh : phi B y a < 0) : a < B.m ∧ B.m < y := by
  have hm := sub_pos.mpr hy
  constructor
  · unfold phi at hh
    exact sub_pos.mp (pos_of_mul_pos_left ((B.nn ha.le).trans_lt (sub_neg.mp hh)) hm.le)
  rw [switch] at hh
  exact sub_pos.mp (pos_of_mul_pos_left
    ((B.nn (ha.trans hy).le).trans_lt (sub_neg.mp hh)) hm.le)

end
end SPR.N9.Tilt

