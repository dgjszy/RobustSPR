import SPR.N9.Room115.Advance

/-!
# An odd-width estimate at every positive test point

Move the second pole by an arbitrary nonnegative distance s, keeping
the first pole parameter T. The comparison does not depend on whether
the test point t lies to the left or to the right of k.
-/

noncomputable section
namespace SPR.N9.FreeRate

/-- Denominator of the common - constant extremal pair. -/
def den (k n K T : ℝ) := n * (n + T) + K * (k + n + T)

/-- The part of the last separation already spent. -/
def space (k n K T : ℝ) := K * k * (k + T) / den k n K T

/-- Upper bound for the excess over one in the two early factors. -/
def debit (k n K T t : ℝ) :=
  K * (n - k + K) * ((k + n + T) * (t + T) + k * n) / (t * den k n K T * (t + T))

/-- Lower estimate on the effective amplitude after the translation. -/
def bid (k n K T t : ℝ) :=
  (n + space k n K T) / (1 + debit k n K T t)

section
variable {k n K T t s : ℝ}

theorem den_pos (hk : 0 < k) (hn : 0 < n) (hK : 0 < K) (hT : 0 ≤ T) :
    0 < den k n K T := by unfold den; positivity

theorem space_pos (hk : 0 < k) (hn : 0 < n) (hK : 0 < K) (hT : 0 ≤ T) :
    0 < space k n K T :=
  div_pos (by positivity) (den_pos hk hn hK hT)

theorem debit_pos (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T)
    (ht : 0 < t) : 0 < debit k n K T t := by
  have h := hk.trans hn
  have ha := sub_pos.mpr hn
  have hd := den_pos hk h hK hT
  unfold debit
  positivity

theorem bid_pos (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T)
    (ht : 0 < t) : 0 < bid k n K T t :=
  div_pos (add_pos (hk.trans hn) (space_pos hk (hk.trans hn) hK hT))
    (add_pos one_pos (debit_pos hk hn hK hT ht))

theorem translate (k n K T s : ℝ) :
    den (k + s) (n + s) K (T - s) = den k n K T + s * (n + T + K) := by
  unfold den
  ring

theorem space_shift (hk : 0 < k) (hn : k < n) (hK : 0 < K) (hT : 0 ≤ T)
    (hs : 0 ≤ s) :
    space k n K T ≤ space (k + s) (n + s) K (T - s) := by
  have h := hk.trans hn
  have hd := den_pos hk h hK hT
  rw [space,space,translate,div_le_div_iff₀ hd (by positivity),← sub_nonneg]
  have hr : 0 ≤ K * s * (k + T) * (n + T) * (n - k + K) :=
    by have := sub_pos.mpr hn; positivity
  convert hr using 1
  unfold den
  ring
end

end SPR.N9.FreeRate
end
