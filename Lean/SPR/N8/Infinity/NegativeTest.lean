import SPR.N8.Infinity.Moving

/-!
# Sign refinement in the moving left test

For nonpositive n drop the mixed term in the quadratic. The resulting
bound is a weighted average of k and B t², with B < w.
-/

namespace SPR.N8.Infinity.Model

open Set

noncomputable section

variable (M : Model)

theorem negative_quad (hn : M.n ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    let c := M.chart
    c.P ^ 2 + 2 * M.n * c.P * t + M.N * t ^ 2 ≤
      c.Q ^ 2 * ((c.k + c.r) * max c.k (c.w * t ^ 2)) := by
  let c := M.chart
  have hh : c.h^2 ≤ c.r*c.w := by
    rw [mul_comm c.r]
    exact ((div_le_iff₀ c.r_pos).mp (c.B_h.trans c.w_lower).le)
  have hx : c.k^2+c.h^2*t^2 ≤ (c.k+c.r)*max c.k (c.w*t^2) := by
    rw [add_mul,pow_two c.k]
    apply add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) c.k_pos.le)
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg t)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) c.r_pos.le
  have hp := c.pp
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg c.Q))
  rw [mul_add,← mul_assoc,← mul_pow,← mul_pow,mul_comm c.Q c.k,mul_comm c.Q c.h,
    c.PQ,c.HQ]
  have h := mul_nonpos_of_nonpos_of_nonneg hn (mul_nonneg hp.le ht)
  linarith only [h,mul_le_mul_of_nonneg_right M.radius_sq (sq_nonneg t)]

theorem better_price (hn : M.n ≤ 0) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    c.leftCost t < c.leftGain c.contact t * max c.k (c.w * t ^ 2) := by
  let c := M.chart
  apply lt_of_mul_lt_mul_right _ (add_pos c.k_pos c.r_pos).le
  have h := M.norm_left ht (M.negative_quad hn ht.1)
  dsimp only [Chart.leftCost,Chart.leftGain]
  convert h using 1 <;> ac_rfl

private theorem clear_negative {m a v k w j : ℝ} (hm : 1 < m) (ha : a = 2 - m)
    (h : (1 - 1 / m) * (k + 1 / m) * (1 - a) * (k + j * (1 / m)) ^ 4 <
      ((1 - a * (1 / m)) * (1 - v * (1 / m))) ^ 2 * k * (k + j) ^ 3 * max k (w * (1 / m) ^ 2)) :
    (m * k + 1) * (m * k + j) ^ 4 < 4 * (m - v) ^ 2 * k * (k + j) ^ 3 * (k * m ^ 2) ∨
    (m * k + 1) * (m * k + j) ^ 4 < 4 * (m - v) ^ 2 * k * (k + j) ^ 3 * w := by
  have hp := zero_lt_one.trans hm
  have e₁ : 1-1/m = (1-a)/m := by rw [ha]; field_simp; ring
  have e₂ : 1-a*(1/m) = 2*(1-a)/m := by rw [ha]; field_simp; ring
  have e₃ : k+j*(1/m) = (m*k+j)/m := by field_simp
  have e₄ : k+1/m = (m*k+1)/m := by field_simp
  have e₅ : 1-v*(1/m) = (m-v)/m := by field_simp
  rw [e₁,e₂,e₃,e₄,e₅] at h
  have hh : 0 < 1-a := by linarith
  rcases le_total k (w*(1/m)^2) with hl | hl
  · right
    rw [max_eq_right hl] at h
    field_simp at h
    convert h using 1
    ring
  · left
    rw [max_eq_left hl] at h
    field_simp at h
    convert h using 1
    ring

/-- At least one of the two refined tests holds strictly. -/
theorem negative_test (hn : M.n ≤ 0) :
    let c := M.chart
    let m := 2-c.α
    let x := (m*c.k+1)*(m*c.k+c.J)^4
    let y := 4*(m-c.u)^2*c.k*(c.k+c.J)^3
    x < y * (c.k * m ^ 2) ∨ x < y * c.w := by
  let c := M.chart
  let m := 2-c.α
  have hm : 1 < m := by dsimp [m]; linarith only [c.α_lt]
  have hp := zero_lt_one.trans hm
  have ht : 1/m ∈ Ico (0:ℝ) 1 := ⟨(one_div_pos.mpr hp).le,(div_lt_one hp).mpr hm⟩
  have h := clear_negative (a := c.α) hm (by dsimp [m]; ring) (M.better_price hn ht)
  have hv := sub_pos.mpr (c.contact_lt.trans hm)
  have hu := M.u_contact
  have hw := c.w_pos
  have hk := c.k_pos
  have hj := c.J_pos
  rcases h with h | h
  · left
    exact h.trans_le (by gcongr)
  · right
    exact h.trans_le (by gcongr)

end
end SPR.N8.Infinity.Model
