import SPR.N9.SingleEnclosure.Surcharge
import SPR.N9.SingleLate.Fall

/-!
# A lower estimate on the odd-width contribution

The minimum of x(1−x) on the interval is at an endpoint.
For the cost of the last true root we use both the tangent at zero
and a quadratic evaluated at one proposed cutoff.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {v : State} {t : Layout} {f : Early}

def dueD (v : State) (f : Early) :=
  mulD (rootD v.d) (lo (mulD v.x (scale - v.x)) (mulD f.X (scale - f.X)))

theorem due_lower (a : Fits v t) (h : First f t) :
    val (dueD v f) ≤ t.due := by
  apply prod_lower (rootL (d_le a))
  rw [small]
  rcases le_total t.X (1 / 2) with he|he
  · apply min_le_of_left_le
    have hh := a.x.trans t.X1.le
    refine (mul_lower _ _).trans ?_
    rw [comp hh]
    linarith only [mul_nonneg (sub_nonneg.mpr a.x)
      (show 0 ≤ 1 - val v.x - t.X by linarith only [a.x,he])]
  apply min_le_of_right_le
  refine (mul_lower _ _).trans ?_
  rw [comp h.Xu]
  linarith only [mul_nonneg (sub_nonneg.mpr h.X)
    (show 0 ≤ val f.X + t.X - 1 by linarith only [h.X,he])]

variable {m y : ℕ} (u : Laws t) (hm : val m ≤ t.M) (hy : val y ≤ t.due)
include u hm hy

theorem due_real : val y * (1 - 2 * t.Z) + val m / 2 ≤ t.Z := by
  have hz : t.due * (1 - t.Z)^2 ≤ t.Z - t.M / 2 := by
    have hp : 0 < t.Z - t.M / 2 := by linarith only [t.Zp,t.MZ]
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow,← pow_mul]
    norm_num
    linarith only [u.outer.last,sq_nonneg t.M]
  have he : 1 - 2 * t.Z ≤ (1 - t.Z)^2 := by nlinarith only [sq_nonneg t.Z]
  linarith only [hm,hz,mul_le_mul_of_nonneg_left he (nn y),
    mul_le_mul_of_nonneg_right hy (sq_nonneg (1 - t.Z))]

theorem due_linear :
    val (divD (y + m / 2) (scale + 2 * y)) ≤ t.Z := by
  apply down t.Zp.le
  rw [sum,sum,unit,twice]
  have hh : val (m / 2) ≤ val m / 2 := by simpa using cut_down 2 m
  linarith only [hh,due_real u hm hy]

theorem due_square {b : ℕ} (hb : t.Z ≤ val b) :
    val (sqD m + 4 * mulD (sqD y) (sqD (sqD (scale - b)))) ≤ (2 * t.Z - val m)^2 := by
  have he := diff_lower unit.le hb t.Z1.le
  have hf := sqL (sqL he)
  rw [← pow_mul] at hf
  have hh := prod_lower (sqL hy) hf
  rw [sum,times]
  norm_num at hh ⊢
  linarith only [hh,sqL (le_refl (val m)),u.outer.last,
    mul_le_mul_of_nonneg_left hm t.Zp.le]

theorem reserve_le : val (reserve m y) ≤ t.Z := by
  apply lower_hi (due_linear u hm hy)
  rw [small]
  rcases le_total (val (lo scale (m + y))) t.Z with hh|hh
  · exact min_le_of_left_le hh
  apply min_le_of_right_le
  refine (cut_down 2 _).trans ?_
  rw [sum]
  have hp : 0 ≤ 2 * t.Z - val m := by linarith only [t.Zp,t.MZ,hm]
  have he := rootL (due_square u hm hy hh)
  rw [Real.sqrt_sq hp] at he
  norm_num
  linarith only [he]

end SPR.N9.SingleLate
end
