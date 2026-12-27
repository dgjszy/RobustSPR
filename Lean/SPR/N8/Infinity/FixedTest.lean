import SPR.N8.Infinity.RightTest

/-!
# Fixed probes on both sides

The point zero first bounds r. Its use on the right is by multiplication
with a positive factor, including when the resulting lower bound for
1-r is negative. Only the two left tests use the relaxed contact u.
-/

namespace SPR.N8.Infinity.Model

open Set

noncomputable section

variable (M : Model) {t b : ℝ}

/-- Strict cost at zero before replacing the right root. -/
theorem origin :
    let c := M.chart
    (c.k + c.r) * c.k ^ 2 * (1 - c.α) < (c.k + c.J) ^ 3 := by
  let c := M.chart
  have he : c.P^2+2*M.n*c.P*0+M.N*0^2 ≤ c.Q^2*c.k^2 := by
    rw [← mul_pow,mul_comm c.Q,c.PQ]
    simp
  have h := M.norm_left (t := 0) ⟨le_rfl,zero_lt_one⟩ (X := c.k^2) he
  apply lt_of_mul_lt_mul_left _ (pow_pos c.k_pos 3).le
  convert h using 1 <;> ring

theorem right_elim (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    let v := c.k^2*(1-c.α)
    (1 - t) * (1 - c.J) * (1 - c.J * t) * (1 + c.k * t) * (1 + c.α * c.k) * (v * (1 + c.k) -
      (c.k + c.J) ^ 3) <
      v * (1 - c.w * t) ^ 4 := by
  let c := M.chart
  let v := c.k^2*(1-c.α)
  have hv := mul_pos (sq_pos_of_pos c.k_pos) (sub_pos.mpr c.α_lt)
  have hl : v*(1+c.k)-(c.k+c.J)^3 ≤ (1-c.r)*v := by
    dsimp only [v,c]
    linarith only [M.origin]
  have ht' := sub_pos.mpr ht.2
  have hj := sub_pos.mpr M.J_one
  have hj' := sub_pos.mpr ((mul_lt_of_lt_one_right c.J_pos ht.2).trans M.J_one)
  have hk := c.k_pos
  have ha := c.α_pos
  have ht₀ := ht.1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_assoc,mul_comm _ (_^4)]
  exact mul_lt_mul_of_pos_right (M.right_fixed ht) hv

theorem relax (ht : t ∈ Ico (0 : ℝ) 1) (h : M.chart.Price M.chart.contact t b) :
    M.chart.Price M.chart.u t b := by
  let c := M.chart
  have hu := M.u_contact
  have h₁ := sub_pos.mpr ((mul_lt_of_lt_one_right c.contact_pos ht.2).trans c.contact_lt)
  have h₂ := sub_pos.mpr ((mul_lt_of_lt_one_right c.α_pos ht.2).trans c.α_lt)
  have hp := c.k_pos
  have hj := c.J_pos
  have ht₀ := ht.1
  apply LT.lt.trans_le h
  unfold Chart.leftGain
  gcongr

/-- Left test with the parameter displayed as a reciprocal. -/
theorem left_den {m : ℝ} (hm : 1 < m) (h : M.chart.Price M.chart.u (1 / m) b) :
    let c := M.chart
    (m - 1) * (1 - c.α) * (m * c.k + 1) * (c.k + b) * (m * c.k + c.J) ^ 4 <
      (m - c.α) ^ 2 * (m - c.u) ^ 2 * (m * c.k + b) ^ 2 * c.k * (c.k + c.J) ^ 3 := by
  let c := M.chart
  have hp := zero_lt_one.trans hm
  have e₁ (x : ℝ) : 1-x*(1/m) = (m-x)/m := by field_simp
  have e₂ (x : ℝ) : c.k+x*(1/m) = (m*c.k+x)/m := by field_simp
  have e₃ : 1-1/m = (m-1)/m := by field_simp
  have e₄ : c.k+1/m = (m*c.k+1)/m := by field_simp
  dsimp only [Chart.Price,Chart.leftCost,Chart.leftGain] at h
  rw [e₁,e₁,e₂,e₂,e₃,e₄] at h
  field_simp at h
  convert h using 1 <;> ring

theorem right_den {m : ℝ} (hm : 1 < m) :
    let c := M.chart
    let v := c.k^2*(1-c.α)
    m * (m - 1) * (1 - c.J) * (m - c.J) * (m + c.k) * (1 + c.α * c.k) * (v * (1 + c.k) -
      (c.k + c.J) ^ 3) <
      v * (m - c.w) ^ 4 := by
  let c := M.chart
  have hp := zero_lt_one.trans hm
  have ht : 1/m ∈ Ico (0:ℝ) 1 := ⟨(one_div_pos.mpr hp).le,(div_lt_one hp).mpr hm⟩
  have h := M.right_elim ht
  have e₁ (x : ℝ) : 1-x*(1/m) = (m-x)/m := by field_simp
  have e₂ (x : ℝ) : 1+x*(1/m) = (m+x)/m := by field_simp
  have e₃ : 1-1/m = (m-1)/m := by field_simp
  dsimp only at h ⊢
  rw [e₁,e₁,e₂,e₃] at h
  field_simp at h
  convert h using 1
  ring

end
end SPR.N8.Infinity.Model
