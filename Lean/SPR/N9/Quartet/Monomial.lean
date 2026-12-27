import Mathlib.Tactic

/-!
# An individual even monomial in the two corrected derivatives
-/

namespace SPR.N9.Quartet

noncomputable section


/-- Reading of the derivative with coefficient c, less d times the value divided by t. -/
def entry (i : ℕ) (t h c d : ℝ) :=
  t ^ i * (c * t + (c * ((i:ℝ) - 3) - d) * (t - h)) / t ^ 4

def pays (i : ℕ) (m h k : ℝ) : Prop :=
  entry i (m + 1) h 1 (2 - k) ≤ entry i m h (1 + k / m) (2 - k + k / m)

def smallRoot (m b s : ℝ) :=
  m * ((m + 1) * (1 + 2 * b) * (1 + s)) / ((m + 1) * (1 + 2 * b) * (1 + s) + m * b)

theorem close_root {m b s : ℝ} (hm : 0 < m) (hb : 0 < b) (hs : 0 ≤ s)
    (i : ℕ) (hi : i ≤ 4) : pays i m (smallRoot m b s) (b - m) := by
  unfold pays
  interval_cases i <;> norm_num [entry,smallRoot] <;> field_simp <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

def largeRoot (m s : ℝ) := m * (4 + s) / (5 + s)

theorem far_root {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (i : ℕ) (hi : i ≤ 4) : pays i (x + 2) (largeRoot (x + 2) s) (y - 2) := by
  unfold pays
  interval_cases i <;> norm_num [entry,largeRoot] <;> field_simp <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

end
end SPR.N9.Quartet

