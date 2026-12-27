import SPR.N9.TerminalGap.Combine
import SPR.N9.TerminalGap.Radius

/-!
# Spacing when the two preceding gaps have different scales

A uniform lower bound for the rates of the quadratic is sufficient when
the gap to the second weak root is at least twenty times the last gap.
-/
namespace SPR.N9.TerminalGap
noncomputable section

variable {x y d t P Q A B k : ℝ}

theorem rate (hx : 0 < x) (hd : 0 < d) (ht : 20 * d ≤ t)
    (ha : 1 / x - 2 / (x + d) - 2 / (x + t) < A) :
    -(3/(10*d)) < A := by
  have ht' : 0 < t := by linarith
  have a : -(1/(5*d)) < 1/x - 2/(x+d) := by
    field_simp
    linarith only [sq_nonneg (x-2*d),sq_pos_of_pos hd]
  have b : 2/(x+t) ≤ 1/(10*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have c : 3/(10*d) = 1/(5*d) + 1/(10*d) := by field_simp; ring
  linarith only [a,b,c,ha]

theorem remote (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (ht : 20 * d ≤ t) :
    1/((x+t)*(y+t)) ≤ 1/(400*d^2) := by
  apply one_div_le_one_div_of_le (by positivity)
  have a : 0 < 20*d := by positivity
  have u : 20*d ≤ x+t := by linarith
  have v : 20*d ≤ y+t := by linarith
  linarith only [mul_le_mul u v a.le (a.le.trans u)]

theorem long_bound (hx : 0 < x) (hxy : x < y) (hd : 0 < d) (ht : 20 * d ≤ t)
    (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (x + t) < P * (y + t))
    (he : Q = P + (y - x) * (P * A + (y - x) * k))
    (hf : P = Q - (y - x) * (Q * B - (y - x) * k))
    (hu : 1 / x - 2 / (x + d) - 2 / (x + t) < A)
    (hv : 1 / y - 2 / (y + d) - 2 / (y + t) < B) :
    A - B ≤ (y-x) * (36 * (1/(400*d^2))) := by
  have hy := hx.trans hxy
  apply both hx hxy (by linarith : 0 < t) hp hq hk hc he hf
  · linarith only [remote hx hy hd ht,show 0 < 1/(400*d^2) by positivity]
  intro ha hb
  have a := neg_lt.mp (rate hx hd ht hu)
  have b := neg_lt.mp (rate hy hd ht hv)
  have hpos : 0 < 3/(10*d) := by positivity
  have e : 36 * (1/(400*d^2)) = 3/(10*d) * (3/(10*d)) := by field_simp; ring
  rw [e,← neg_mul_neg A B]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le b (neg_pos.mpr hb).le hpos

end
end SPR.N9.TerminalGap
