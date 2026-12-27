import SPR.N8.Infinity.Moving

/-!
# The corner near zero in both right scale and middle ratio

The moving probe is uniform in k/J. Its maximum loss 27/16 is
certified by a square, including k/J = 1/2.
-/

namespace SPR.N8.Infinity

noncomputable section

namespace Tiny

variable {m v w k j : ℝ}

theorem ratio (hk : 0 < k) (hj : 0 < j) :
    16 * k * (k + j) ^ 3 ≤ 27 * (k + j / 2) ^ 4 := by
  apply sub_nonneg.mp
  rw [show 27*(k+j/2)^4-16*k*(k+j)^3 =
      (j-2*k)^2*(27*j^2+68*j*k+44*k^2)/16 by ring]
  positivity

theorem bound (hm : 1 < m) (hm' : m < 2) (hv : 0 < v) (hv' : v < 1)
    (hk : 0 < k) (hj : 0 < j) (hw : 0 < w) (hw' : w ≤ 1 / 10) (hk' : k ≤ 1 / 20) :
    4 * (m - v) ^ 2 * k * (k + j) ^ 3 * (m * k + w) ^ 2 ≤
      (m * k + 1) * (m * k + j) ^ 4 * (k + w) := by
  have hp := zero_lt_one.trans hm
  have h₁ := sub_pos.mpr (hv'.trans hm)
  have h₂ : m*k+w ≤ m*(k+w) := by nlinarith only [hm,hw]
  have h₃ : 4*m^4*k*(k+j)^3 ≤ 27/4*(m*k+j)^4 := by
    calc
      _ = m^4/4*(16*k*(k+j)^3) := by ring
      _ ≤ m^4/4*(27*(k+j/2)^4) := mul_le_mul_of_nonneg_left (ratio hk hj) (by positivity)
      _ = 27/4*(m*(k+j/2))^4 := by ring
      _ ≤ _ := by
        have ha : m*(k+j/2) ≤ m*k+j := by nlinarith only [hm',hj]
        gcongr
  have h₄ : 27/4*(k+w) ≤ m*k+1 := by nlinarith only [hm,hk,hk',hw']
  calc
    _ ≤ 4*m^2*k*(k+j)^3*(m*(k+w))^2 := by gcongr; linarith
    _ = 4*m^4*k*(k+j)^3*(k+w)^2 := by ring
    _ ≤ 27/4*(m*k+j)^4*(k+w)^2 := mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = 27/4*(k+w)*(m*k+j)^4*(k+w) := by ring
    _ ≤ _ := by gcongr

end Tiny

/-- In the small-scale region the middle ratio is bounded away from zero. -/
theorem Model.away (M : Model) (hw : M.chart.w ≤ 1 / 10) : 1 / 20 < M.chart.k := by
  let c := M.chart
  by_contra! hk
  exact (Tiny.bound (m := 2-c.α) (by linarith only [c.α_lt])
    (by linarith only [c.α_pos]) c.contact_pos c.contact_lt c.k_pos c.J_pos
    c.w_pos hw hk).not_gt M.moving_test

end
end SPR.N8.Infinity
