import SPR.N8.Certificate.Fraction

/-!
# Division, truncated difference and intersection of one-sided bounds

Division requires positivity of the actual denominator, without a
positive lower endpoint. No comparison can succeed solely because a
computed denominator vanished.
-/

namespace SPR.N8.Certificate.Grid

variable {a b : Fr} {x y : ℝ}

theorem Lo.div (h : Lo a x) (k : Hi b y) (hp : 0 < y) : Lo (a / b) (x / y) := by
  refine ⟨div_nonneg h.nn k.nn,?_⟩
  change ((a.n*b.d:ℕ):ℝ) ≤ x/y*(↑(a.d*b.n):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,le_div_iff₀ hp]
  have hv := mul_le_mul h.le k.le (mul_nonneg k.nn (by positivity))
    (mul_nonneg h.nn (by positivity))
  linarith only [hv]

theorem Hi.div (h : Hi a x) (k : Lo b y) (hp : 0 < y) : Hi (a / b) (x / y) := by
  refine ⟨div_nonneg h.nn k.nn,?_⟩
  change x/y*(↑(a.d*b.n):ℝ) ≤ ((a.n*b.d:ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul h.le k.le (by positivity) (by positivity)]

theorem Lo.sub (h : Lo a x) (k : Hi b y) (he : y ≤ x) : Lo (a - b) (x - y) := by
  refine ⟨sub_nonneg.mpr he,?_⟩
  change ((a.n*b.d-b.n*a.d:ℕ):ℝ) ≤ (x-y)*(↑(a.d*b.d):ℝ)
  rcases le_total (b.n*a.d) (a.n*b.d) with ht|ht
  · rw [Nat.cast_sub ht]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
      mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg (α := ℝ) a.d)]
  · rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr he) (by positivity)

theorem Hi.sub (h : Hi a x) (k : Lo b y) (he : y ≤ x) : Hi (a - b) (x - y) := by
  refine ⟨sub_nonneg.mpr he,?_⟩
  change (x-y)*(↑(a.d*b.d):ℝ) ≤ ((a.n*b.d-b.n*a.d:ℕ):ℝ)
  have ht : (a.n:ℝ)*b.d-b.n*(a.d:ℝ) ≤ ((a.n*b.d-b.n*a.d:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show a.n*b.d ≤ a.n*b.d-b.n*a.d+b.n*a.d by omega)
  rw [Nat.cast_mul]
  linarith only [ht,mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) b.d),
    mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg (α := ℝ) a.d)]

theorem Lo.best (h : Lo a x) (k : Lo b x) : Lo (a.lower b) x := by
  unfold Fr.lower
  split <;> assumption

theorem Hi.best (h : Hi a x) (k : Hi b x) : Hi (a.upper b) x := by
  unfold Fr.upper
  split <;> assumption

/-- Truncation is safe for both directions, even when the difference
at the input point is negative. -/
theorem Lo.clip (h : Lo a x) (k : Hi b y) : Lo (a - b) (max 0 (x - y)) := by
  rcases le_total y x with he|he
  · rw [max_eq_right (sub_nonneg.mpr he)]
    exact h.sub k he
  · rw [max_eq_left (sub_nonpos.mpr he),← sub_self y]
    exact (h.weaken he).sub k le_rfl

theorem Hi.clip (h : Hi a x) (k : Lo b y) : Hi (a - b) (max 0 (x - y)) := by
  rcases le_total y x with he|he
  · rw [max_eq_right (sub_nonneg.mpr he)]
    exact h.sub k he
  · rw [max_eq_left (sub_nonpos.mpr he)]
    exact ⟨le_rfl,by simp⟩

theorem Hi.reject {a b : Fr} {x y : ℝ} (h : Hi a x) (k : Lo b y) (hxy : y < x) :
    a.valid b = false := by
  exact Bool.eq_false_iff.mpr fun e => hxy.not_ge (h.check k e)

end SPR.N8.Certificate.Grid
