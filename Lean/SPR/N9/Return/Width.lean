import SPR.N9.Normal.Chords

/-!
# Ordinary odd width measured at the first two lower roots
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial

theorem chord_zero {W : ℝ[X]} {a b : ℝ} (h : ∀ i, 0 ≤ W.coeff i)
    (ha : 0 < a) (hab : a < b) :
    b * W.eval a ≤ (b - a) * W.eval 0 + a * W.eval b := by
  rw [eval_eq_sum_range,eval_eq_sum_range,eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro (_|i) _
  · simp only [pow_zero]
    exact le_of_eq (by ring)
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab.le i)
    (mul_nonneg (h (i+1)) (mul_pos ha (ha.trans hab)).le)
  simp only [pow_succ,mul_zero,zero_add]
  linarith only [hp]

variable {η ξ A B L N W o : ℝ}

theorem late_pair (hp : 0 < η) (hx : η < ξ) (ha : ξ < A) (hb : A < B)
    (hn : B < N) (hw : N < W)
    (hs : (η - ξ) * (η - A) * (η - N) * (η - W) ≤ (B - ξ) * (B - A) * (B - N) * (B - W))
    (ht : B * ((η - ξ) * (η - A) * (η - N) * (η - W)) ≤
      (B - η) * (ξ * A * N * W - η * B * L * o) +
      η * ((B - ξ) * (B - A) * (B - N) * (B - W))) : L * o < N * W := by
  let d := η+B-ξ-A
  let b := (ξ-η)*(A-η)
  have he := hx.trans (ha.trans hb)
  have hf := he.trans hn
  have hg := hn.trans hw
  have hk := hp.trans he
  have hi : 0 < b := mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans ha))
  have hr : b*(N+W-B-η) ≤ d*(N-B)*(W-B) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    unfold b d
    linarith only [hs]
  have hj : b < d*(N-B) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hg).le
    exact (mul_lt_mul_of_pos_left (by linarith only [hf]) hi).trans_le hr
  have hd := pos_of_mul_pos_left (hi.trans hj) (sub_pos.mpr hn).le
  have hm : L*o + d*(N+W-B) ≤ N*W + b := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp hk) (sub_pos.mpr he))
    unfold b d
    linarith only [ht]
  linarith only [hm,hj,mul_pos hd (hp.trans (hf.trans hw))]
end
end SPR.N9.Return


