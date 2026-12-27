import SPR.N9.Dyadic.Arithmetic

/-!
# Transporting one-sided bounds

All operations expose their order hypotheses. The value zero for
downward division by zero is usable only as a trivial lower bound.
-/

noncomputable section
namespace SPR.N9.Dyadic
variable {a b : ℕ} {x y : ℝ}

theorem diff_lower (ha : val a ≤ x) (hb : y ≤ val b) (hy : y ≤ x) :
    val (a - b) ≤ x - y := by
  rw [sub]
  exact max_le (sub_nonneg.mpr hy) (sub_le_sub ha hb)

theorem diff_upper (ha : x ≤ val a) (hb : val b ≤ y) : x - y ≤ val (a - b) := by
  rw [sub]
  exact (sub_le_sub ha hb).trans (le_max_right _ _)

theorem prod_lower (ha : val a ≤ x) (hb : val b ≤ y) : val (mulD a b) ≤ x * y :=
  (mul_lower a b).trans (mul_le_mul ha hb (nn b) ((nn a).trans ha))

theorem prod_upper (ha : x ≤ val a) (hb : y ≤ val b) (hy : 0 ≤ y) : x * y ≤ val (mulU a b) :=
  (mul_le_mul ha hb hy (nn a)).trans (mul_upper a b)

theorem ratio_lower (ha : val a ≤ x) (hb : y ≤ val b) (hy : 0 < y) :
    val (divD a b) ≤ x / y :=
  (div_lower a b).trans ((div_le_div_of_nonneg_left (nn a) hy hb).trans
    (div_le_div_of_nonneg_right ha hy.le))

theorem ratio_upper (ha : x ≤ val a) (hb : val b ≤ y) (hp : 0 < val b) :
    x / y ≤ val (divU a b) :=
  ((div_le_div_of_nonneg_right ha (hp.le.trans hb)).trans
    (div_le_div_of_nonneg_left (nn a) hp hb)).trans (div_upper a hp)

theorem lower_of_pair (ha : val a ≤ x) (hb : y ≤ val b) (hy : 0 ≤ y) :
    val (divD a (a + b)) ≤ x / (x + y) := by
  rcases eq_zero_or_pos a with h|h
  · subst a
    rw [divD,zero_mul,Nat.zero_div,zero]
    exact div_nonneg ((nn 0).trans ha) (add_nonneg ((nn 0).trans ha) hy)
  have hp := positive.mpr h
  refine (div_lower _ _).trans ?_
  rw [sum,div_le_div_iff₀ (add_pos_of_pos_of_nonneg hp (nn b))
    (add_pos_of_pos_of_nonneg (hp.trans_le ha) hy)]
  linarith only [mul_le_mul ha hb hy (hp.le.trans ha)]

/-- Lower estimate for the complement of a ratio whose denominator
may have a zero lower bound. -/
def complement (a b : ℕ) := if b = 0 then 0 else scale - divU a b

theorem residual (ha : x ≤ val a) (hb : val b ≤ y) (hk : x / y ≤ 1) :
    val (complement a b) ≤ 1 - x / y := by
  unfold complement
  split
  · rw [zero]
    exact sub_nonneg.mpr hk
  · rename_i h
    exact diff_lower unit.le (ratio_upper ha hb (positive.mpr (Nat.pos_of_ne_zero h))) hk

end SPR.N9.Dyadic
end
