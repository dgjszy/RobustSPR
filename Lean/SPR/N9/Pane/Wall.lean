import SPR.N9.Pane.Directed

/-!
# A quadratic comparison without division by the tariff difference
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic

theorem gap_sq (n a : ℕ) : val (Cell.gap n a)^2 = (val n-val a)^2 := by
  unfold Cell.gap
  rcases le_total n a with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,vsub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,vsub h]

theorem wall_sqrt (n a e : ℕ) :
    val (root (down (Cell.gap n a) (Cell.gap n a)+4*down a e)) ^ 2 ≤
    (val n-val a)^2 + 4*val a*val e := by
  apply (floor_sq _).trans
  rw [vadd,vmul,← gap_sq,pow_two]
  norm_num
  linarith only [floor_prod (Cell.gap n a) (Cell.gap n a),floor_prod a e]

/-- This includes the degenerate tariff where e is zero. -/
theorem wall_bound {B w a n e y : ℝ} (hb : w < B)
    (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : w^2*e ≤ (B-w)*(B*a-w*n))
    (hy : y^2 ≤ (n-a)^2+4*a*e) :
    w*(a+n+y) ≤ 2*B*a := by
  have hu : 0 ≤ B*a-w*n := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sq_nonneg w) he).trans h) (sub_pos.mpr hb)
  have hv : 0 ≤ 2*B*a-w*(a+n) := by
    linarith only [hu,mul_nonneg (sub_pos.mpr hb).le ha]
  have hp : (w*y)^2 ≤ (2*B*a-w*(a+n))^2 := by
    linarith only [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_left hy (sq_nonneg w)]
  linarith only [(sq_le_sq₀ (abs_nonneg (w*y)) hv).mp
    (by rwa [sq_abs]),le_abs_self (w*y)]

theorem quadraticCap {B a n e : ℕ} {w : ℝ} (hw : 0 < w) (hb : w < val B) (hu : w ≤ 1)
    (h : w^2*val e ≤ (val B-w)*(val B*val a-w*val n)) :
    Hi (cap (2*high B a) (a+n+root (down (Cell.gap n a) (Cell.gap n a)+4*down a e))) w := by
  apply ((Hi.self B).mul (Hi.self a) |>.times 2).cross (Lo.self _) hw.le hu
  rw [vadd,vadd]
  norm_num
  linarith only [wall_bound hb (nn _) (nn _) h (wall_sqrt n a e)]

end
end SPR.N9.Pane
