import SPR.N9.Chord12.Extreme

/-!
# Multiaffine interpolation stops at the first pair of different endpoints
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

variable {r m n u v w z : ℝ}

theorem cut (hm : m < n) (hu : m ≤ u) (hv : u ≤ n)
    (p : 0 ≤ bend a b c (price r m n m v w z))
    (q : 0 ≤ bend a b c (price r m n n v w z)) :
    0 ≤ bend a b c (price r m n u v w z) := by
  have e (t : ℝ) : (n-m)*price r m n u v w z t =
      (n-u)*price r m n m v w z t+(u-m)*price r m n n v w z t := by
    unfold price
    ring
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hm)
  rw [← bend_scale]
  simp_rw [e]
  rw [bend_add,bend_scale,bend_scale]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hv) p) (mul_nonneg (sub_nonneg.mpr hu) q)

theorem rotate : price r m n u v w z = price r m n v w z u := by
  funext t
  unfold price
  ac_rfl

theorem mixed (hr : 0 < r) (ha : r < a) (hab : a < b) (hbc : b < c) (hc : c < m)
    (hm : m < n) (hw : m ≤ w) (hz : m ≤ z) :
    0 ≤ bend a b c (price r m n m n w z) := by
  have hh := Falling.first hr ha hab hbc
  have hg := Falling.gap hab hbc (hc.trans_le hw)
  have hq := Falling.gap hab hbc (hc.trans_le hz)
  refine reduce _ _ hab hbc hc ?_ ((hh.mul hg hab hbc).mul hq hab hbc).convex
  intro t ht
  have := sub_pos.mpr ht
  have := sub_pos.mpr (ht.trans hm)
  unfold price
  field_simp

theorem swap : price r m n u v w z = price r m n v u w z := by
  funext t
  unfold price
  ac_rfl

end
end SPR.N9.Chord12
