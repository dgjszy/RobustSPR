import Mathlib.Tactic

/-!
# A sign test for two rational comparisons

For a quadratic that is nonpositive at a point to the right, the
nonnegative superlevel set to the left of that point is an interval.
We use a strict gap between the right endpoint and the test point.
-/

noncomputable section
namespace SPR.N9.SingleRatio
variable {p : ℝ → ℝ} {a b t d A B : ℝ}

theorem enclosed (hab : a ≤ t) (hbc : t ≤ b) (hbd : b < d)
    (ha : 0 ≤ p a) (hb : 0 ≤ p b) (hd : p d ≤ 0)
    (h : ∀ x y, p y - p x = (y - x) * (A * (x + y) + B)) :
    0 ≤ p t := by
  by_contra! ht
  have hl : A * (a + t) + B < 0 := by
    by_contra! hn
    linarith only [h a t,ha,ht,mul_nonneg (sub_nonneg.mpr hab) hn]
  have hr : 0 < A * (t + b) + B := by
    by_contra! hn
    linarith only [h t b,hb,ht,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc) hn]
  have hp : 0 < A := by
    by_contra! hn
    linarith only [hl,hr,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr (hab.trans hbc))]
  have hs : 0 < A * (b + d) + B := by
    linarith only [hr,mul_pos hp (sub_pos.mpr (hbc.trans_lt hbd))]
  linarith only [h b d,mul_pos (sub_pos.mpr hbd) hs,hb,hd]

def gap (s r c e m x : ℝ) := (1 - s * x) * (1 - r * x) - m * ((1 - c * x) * (1 - e * x))

theorem inside {s r c e m : ℝ} (hs : 0 < s) (hc : c ≤ s) (he : e ≤ s) (hm : 0 ≤ m)
    (ha : a ≤ t) (hb : t ≤ b) (hbs : s * b < 1)
    (hl : 0 ≤ gap s r c e m a) (hr : 0 ≤ gap s r c e m b) :
    0 ≤ gap s r c e m t := by
  have hd : b < 1 / s := (lt_div_iff₀ hs).mpr ((mul_comm _ _).trans_lt hbs)
  refine enclosed (A := s * r - m * (c * e)) (B := m * (c + e) - s - r) ha hb hd hl hr ?_ ?_
  · rw [gap,mul_one_div,div_self hs.ne',sub_self,zero_mul,mul_one_div,mul_one_div]
    exact sub_nonpos.mpr (mul_nonneg hm (mul_nonneg
      (sub_nonneg.mpr ((div_le_one hs).mpr hc)) (sub_nonneg.mpr ((div_le_one hs).mpr he))))
  intro x y
  unfold gap
  ring

end SPR.N9.SingleRatio
end
