import SPR.N9.CutPrice.Divide

/-!
# A single endpoint comparison for the polynomial part

In the repeated - node second difference the quartic contributes a quadratic
in the earlier pin. Its maximum on the closed gap is at an endpoint.
-/
namespace SPR.N9.CutPrice
noncomputable section
open Polynomial

def bend (Z : ℝ[X]) (u v : ℝ) :=
  Z.coeff 2 + (u + 2 * v) * Z.coeff 3 + (u ^ 2 + 2 * u * v + 3 * v ^ 2) * Z.coeff 4

def slope (Z : ℝ[X]) (v : ℝ) :=
  Z.coeff 1 + 2 * v * Z.coeff 2 + 3 * v ^ 2 * Z.coeff 3 + 4 * v ^ 3 * Z.coeff 4

variable {Z : ℝ[X]} {u v s : ℝ}

theorem expand (hd : Z.natDegree ≤ 4) (t : ℝ) :
    Z.eval t = Z.coeff 0 + Z.coeff 1 * t + Z.coeff 2 * t ^ 2 +
      Z.coeff 3 * t ^ 3 + Z.coeff 4 * t ^ 4 := by
  rw [eval_eq_sum_range' (show Z.natDegree < 5 by omega)]
  simp [Finset.sum_range_succ]

theorem slope_at (hd : Z.natDegree ≤ 4) (v : ℝ) :
    HasDerivAt (fun t => Z.eval t) (slope Z v) v := by
  have h := hasDerivAt_id' v
  have he := ((((h.const_mul (Z.coeff 1)).const_add (Z.coeff 0)).add
    ((h.pow 2).const_mul (Z.coeff 2))).add ((h.pow 3).const_mul (Z.coeff 3))).add
      ((h.pow 4).const_mul (Z.coeff 4))
  convert he using 1
  · funext t
    exact expand hd t
  · unfold slope
    ring

theorem second (hd : Z.natDegree ≤ 4) (u v : ℝ) :
    Z.eval u - Z.eval v - (u - v) * slope Z v = (u - v) ^ 2 * bend Z u v := by
  rw [expand hd, expand hd]
  unfold slope bend
  ring

theorem endpoint (hp : 0 ≤ Z.coeff 4) (hs : s < u) (hu : u < v) :
    bend Z u v ≤ max (bend Z s v) (bend Z v v) := by
  rcases le_total (Z.coeff 3 + (s + u + 2 * v) * Z.coeff 4) 0 with h|h
  · refine le_max_of_le_left ?_
    unfold bend
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.le) h]
  refine le_max_of_le_right ?_
  have ht : 0 ≤ Z.coeff 3 + (u + 3 * v) * Z.coeff 4 := by
    linarith only [h, mul_nonneg (sub_nonneg.mpr (hs.trans hu).le) hp]
  unfold bend
  linarith only [mul_nonneg (sub_nonneg.mpr hu.le) ht]

end
end SPR.N9.CutPrice
