import SPR.N9.SlopeDrop.Ladder

/-!
# The loss in a geometric mean under a common translation

The two-input inequality is used twice. No order between the two
middle roots, and no division by any root difference, is needed.
-/
namespace SPR.N9.RootMean
noncomputable section
open Real

def pair (p q : ℝ) := √(p * q)

theorem pair_nn (a b : ℝ) : 0 ≤ pair a b := sqrt_nonneg _

def four (p q r s : ℝ) := pair (pair p q) (pair r s)

theorem pair_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pair x y ^ 2 = x * y := sq_sqrt (mul_nonneg hx hy)

theorem pair_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * pair x y ≤ x + y := by
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  rw [mul_pow, pair_sq hx hy]
  linarith only [sq_nonneg (x - y)]

theorem expand {a b x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (ha : x + u ≤ a) (hb : y + u ≤ b) :
    pair x y + u ≤ pair a b := by
  have hm := add_nonneg hx hu
  have hn := add_nonneg hy hu
  have he := mul_le_mul ha hb hn (hm.trans ha)
  apply le_of_sq_le_sq _ (pair_nn a b)
  rw [add_sq,pair_sq hx hy,pair_sq (hm.trans ha) (hn.trans hb)]
  linarith only [he,mul_le_mul_of_nonneg_right (pair_bound hx hy) hu]

theorem translate {a b c d r s : ℝ} (hr : r ≤ s)
    (ha : s ≤ a) (hb : s ≤ b) (hc : s ≤ c) (hd : s ≤ d) :
    four (a - s) (b - s) (c - s) (d - s) + (s - r) ≤
      four (a - r) (b - r) (c - r) (d - r) := by
  have h (p q : ℝ) (hp : s ≤ p) (hq : s ≤ q) :
      pair (p - s) (q - s) + (s - r) ≤ pair (p - r) (q - r) :=
    expand (sub_nonneg.mpr hp) (sub_nonneg.mpr hq) (sub_nonneg.mpr hr)
      (by rw [sub_add_sub_cancel]) (by rw [sub_add_sub_cancel])
  exact expand (pair_nn _ _) (pair_nn _ _) (sub_nonneg.mpr hr)
    (h a b ha hb) (h c d hc hd)

theorem power {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (four a b c d ^ 2) ^ 2 = a * b * (c * d) := by
  unfold four
  rw [pair_sq (pair_nn _ _) (pair_nn _ _),mul_pow,pair_sq ha hb,pair_sq hc hd]

end
end SPR.N9.RootMean
