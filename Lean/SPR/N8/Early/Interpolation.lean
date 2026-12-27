import SPR.N7.CubicWidthHermite

/-!
# A cubic interpolation obstruction from the true odd endpoints

Subtract the unique multiple of the two middle factors which agrees
with the width at the second early contact. Successive second differences
of the resulting cubic decrease strictly. Three alternating signs then
preclude a nonnegative value at any later point.
-/

namespace SPR.N8.Early

open Polynomial

private theorem second_difference {H : ℝ[X]} (hH : H.natDegree ≤ 3)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    ((H.eval z - H.eval y)/(z-y) - (H.eval y - H.eval x)/(y-x))/(z-x) =
      H.coeff 2 + H.coeff 3 * (x+y+z) := by
  rw [N7.eval_width_degree_three hH x, N7.eval_width_degree_three hH y,
    N7.eval_width_degree_three hH z]
  have h₁ := sub_pos.mpr hxy
  have h₂ := sub_pos.mpr hyz
  have h₃ := sub_pos.mpr (hxy.trans hyz)
  field_simp
  ring

/-- Ordinary cubic extrapolation by the negative leading coefficient. -/
theorem cubic_negative {H : ℝ[X]} (hH : H.natDegree ≤ 3) (ht : H.coeff 3 < 0)
    {b u v z : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z)
    (hb : H.eval b < 0) (hu : 0 < H.eval u) (hv : H.eval v < 0) : H.eval z < 0 := by
  have hpu := div_pos (sub_pos.mpr (hb.trans hu)) (sub_pos.mpr hbu)
  have hpv := div_neg_of_neg_of_pos (sub_neg.mpr (hv.trans hu)) (sub_pos.mpr huv)
  have hneg := div_neg_of_neg_of_pos (sub_neg.mpr (hpv.trans hpu))
    (sub_pos.mpr (hbu.trans huv))
  rw [second_difference hH hbu huv] at hneg
  by_contra! h
  have hpz := div_pos (sub_pos.mpr (hv.trans_le h)) (sub_pos.mpr hvz)
  have hpos := div_pos (sub_pos.mpr (hpv.trans hpz)) (sub_pos.mpr (huv.trans hvz))
  rw [second_difference hH huv hvz] at hpos
  linarith only [hneg,hpos,mul_neg_of_neg_of_pos ht
    (sub_pos.mpr (hbu.trans (huv.trans hvz)))]

/-- Signs at three contacts and one later lower-odd evaluation reverse
the order of the two width prices. -/
theorem late_price {H D : ℝ[X]} (hH : H.natDegree ≤ 3) (ht : H.coeff 3 < 0)
    {b u v z : ℝ} (hbu : b < u) (huv : u < v) (hvz : v < z)
    (hb : H.eval b < D.eval b) (hu : 0 < H.eval u) (hv : H.eval v < 0)
    (hz : D.eval z ≤ H.eval z) :
    D.eval z / ((z-u)*(z-v)) < D.eval b / ((u-b)*(v-b)) := by
  let k := D.eval b / ((u-b)*(v-b))
  let M : ℝ[X] := C k * ((X - C u) * (X - C v))
  have hd : M.natDegree ≤ 2 := (natDegree_C_mul_le ..).trans
    (natDegree_mul_le.trans (by rw [natDegree_X_sub_C, natDegree_X_sub_C]))
  have he : M.eval b = D.eval b := by
    dsimp only [M, k]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [show (b-u)*(b-v) = (u-b)*(v-b) by ring, div_mul_cancel₀]
    exact (mul_pos (sub_pos.mpr hbu) (sub_pos.mpr (hbu.trans huv))).ne'
  have hu' : M.eval u = 0 := by simp [M]
  have hv' : M.eval v = 0 := by simp [M]
  have ht' : (H - M).coeff 3 < 0 := by
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 2 < 3)), sub_zero]
    exact ht
  have hR := cubic_negative (natDegree_sub_le _ _ |>.trans (max_le hH (hd.trans (by decide))))
    ht' hbu huv hvz (by rw [eval_sub,he]; exact sub_neg.mpr hb)
      (by rw [eval_sub,hu',sub_zero]; exact hu) (by rw [eval_sub,hv',sub_zero]; exact hv)
  rw [eval_sub] at hR
  apply (div_lt_iff₀ (mul_pos (sub_pos.mpr (huv.trans hvz)) (sub_pos.mpr hvz))).mpr
  have hez := hz.trans_lt (sub_neg.mp hR)
  simpa only [M, k, eval_mul, eval_sub, eval_X, eval_C] using hez

end SPR.N8.Early
