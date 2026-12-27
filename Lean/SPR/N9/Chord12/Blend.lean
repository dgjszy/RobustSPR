import SPR.N9.Chord12.Mix

/-!
# Convexity of the late factor at the three actual rows
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem blend {r m n u v w z : ℝ} (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hbc : b < c) (hc : c < m) (hm : m < n)
    (hu : m < u) (ku : u < n) (hv : m < v) (kv : v < n)
    (hw : m < w) (kw : w < n) (hz : m < z) (kz : z < n) :
    0 ≤ bend a b c (price r m n u v w z) := by
  have he := both_same hr ha hab hbc hc hm
  have h {i j : ℝ} (hi : m ≤ i) (hj : m ≤ j) :
      0 ≤ bend a b c (price r m n m n i j) :=
    mixed hr ha hab hbc hc hm hi hj
  have g {i j : ℝ} (hi : m ≤ i) (hj : m ≤ j) :
      0 ≤ bend a b c (price r m n n m i j) := by
    rw [swap]
    exact h hi hj
  apply cut hm hu.le ku.le
  · rw [rotate]
    apply cut hm hv.le kv.le
    · rw [rotate]
      apply cut hm hw.le kw.le
      · rw [rotate]
        apply cut hm hz.le kz.le
        · exact he.1
        exact g le_rfl le_rfl
      rw [rotate,rotate (u := z)]
      rw [rotate]
      exact h hz.le le_rfl
    rw [rotate,rotate (u := w),rotate (u := z)]
    exact h hw.le hz.le
  rw [rotate]
  apply cut hm hv.le kv.le
  · rw [rotate,rotate (u := w),rotate (u := z)]
    exact g hw.le hz.le
  rw [rotate]
  apply cut hm hw.le kw.le
  · rw [rotate,rotate (u := z)]
    rw [rotate]
    exact g hz.le hm.le
  rw [rotate]
  apply cut hm hz.le kz.le
  · exact h hm.le hm.le
  exact he.2

end
end SPR.N9.Chord12
