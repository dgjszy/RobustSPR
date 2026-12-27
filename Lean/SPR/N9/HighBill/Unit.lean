import SPR.N9.HighBill.Check

/-!
# Transport from h = 1 by homogeneous operations
-/
namespace SPR.N9.HighBill
noncomputable section

def degree (two lower : Bool) : ℕ :=
  (if two then 14 else 10) + if lower then 2 else 0

private def atScale (c : ℝ) (n : ℕ) (x : ℝ) := c^n * x
variable (c : ℝ) (m n : ℕ) (x y : ℝ)

private theorem product :
    atScale c n x * atScale c m y = atScale c (n+m) (x*y) := by
  unfold atScale
  rw [pow_add]
  ring

private theorem power : atScale c n x ^ m = atScale c (n*m) (x^m) := by
  unfold atScale
  rw [mul_pow,pow_mul]

private theorem sum : atScale c n x + atScale c n y = atScale c n (x+y) :=
  (mul_add _ _ _).symm

private theorem diff : atScale c n x - atScale c n y = atScale c n (x-y) :=
  (mul_sub _ _ _).symm


set_option maxHeartbeats 2500000 in
private theorem expand (two lower : Bool) (D i t R j : ℝ) :
    raw two lower (atScale c 1 1) (atScale c 1 D) (atScale c 1 i) (atScale c 1 t)
      (atScale c 1 R) (atScale c 1 j) =
    atScale c (degree two lower) (raw two lower 1 D i t R j) := by
  cases two <;> cases lower <;>
    simp only [raw,degree,Bool.false_eq_true,if_false,if_true,product,power,sum,diff,
      Nat.reduceAdd,Nat.reduceMul]

theorem homogeneous (two lower : Bool) (D i t R j : ℝ) :
    raw two lower c (c * D) (c * i) (c * t) (c * R) (c * j) =
      c ^ degree two lower * raw two lower 1 D i t R j := by
  simpa only [atScale,pow_one,mul_one] using expand c two lower D i t R j

theorem good (two lower : Bool) {h D i t R j : ℝ}
    (hh : 0 < h) (hd : 0 ≤ D) (hi : 0 ≤ i) (ht : 0 ≤ t) (hr : 0 ≤ R) (hj : 0 ≤ j) :
    0 ≤ raw two lower h D i t R j := by
  have hb := normalized two lower (div_nonneg hd hh.le) (div_nonneg hi hh.le)
    (div_nonneg ht hh.le) (div_nonneg hr hh.le) (div_nonneg hj hh.le)
  have ha := mul_nonneg (pow_pos hh (degree two lower)).le hb
  rwa [← homogeneous,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',
    mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne'] at ha

end
end SPR.N9.HighBill
