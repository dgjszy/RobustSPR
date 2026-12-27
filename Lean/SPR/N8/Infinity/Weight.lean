import SPR.N8.Infinity.Scalars

/-!
# Strict bounds paid for by the common constant

Taking a geometric mean gives the far-factor bound and a lower bound
on the radius in terms of the *same* contact product u. The latter
also bounds the potentially negative term in the linear coefficient.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

variable (M : Model)

theorem radius_pos : 0 < Real.sqrt M.N :=
  Real.sqrt_pos.mpr (zero_lt_one.trans M.N_gt)

theorem radius_le : Real.sqrt M.N ≤ M.chart.H :=
  (Real.sqrt_le_iff.mpr ⟨M.chart.hp.le,M.radius_sq⟩)

theorem n_le : M.n ≤ Real.sqrt M.N := Real.le_sqrt_of_sq_le M.n_sq

/-- Geometric mean estimate with both scale factors kept until the last step. -/
theorem volume_bound :
    M.volume ≤ M.chart.g * M.chart.F * M.chart.H *
      (M.chart.Y * M.chart.Z) * Real.sqrt M.N := by
  let c := M.chart
  have hp := mul_pos (mul_pos (mul_pos c.gp c.fp) c.hp) (mul_pos c.yp c.zpos)
  apply le_of_sq_le_sq _ (mul_pos hp M.radius_pos).le
  rw [mul_pow,Real.sq_sqrt (zero_lt_one.trans M.N_gt).le,mul_pow,mul_assoc,pow_two M.volume]
  apply mul_le_mul _ _ M.volume_pos.le (sq_nonneg _)
  · exact M.volume_low ▸ mul_le_of_le_one_right (sq_nonneg _) M.ub.2
  · have hN := zero_lt_one.trans M.N_gt
    exact M.volume_high ▸ mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hN.le) M.vc.2

/-- Cancelling the two common factors exposes the ratio between windows. -/
theorem far :
    M.chart.Q * M.chart.R * (M.chart.T * M.chart.C) <
      M.chart.contact * M.chart.F * M.chart.H * Real.sqrt M.N := by
  let c := M.chart
  have hp := mul_pos c.ap c.pp
  have h₁ := mul_pos (mul_pos c.qp c.rp) (mul_pos c.tp c.cp)
  apply lt_of_mul_lt_mul_left _ (mul_pos c.gp hp).le
  calc
    _ < c.l * (c.A*c.P) * (c.Q*c.R*(c.T*c.C)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right c.gl hp) h₁
    _ = M.volume := by unfold volume; dsimp only [c]; ring
    _ ≤ _ := M.volume_bound
    _ = _ := by
      rw [← M.chart.product]
      ring

theorem weight_far : M.chart.T * M.chart.C < M.chart.cap * M.chart.Q := by
  let c := M.chart
  apply lt_of_mul_lt_mul_right _ (mul_pos c.qp c.rp).le
  rw [M.chart.weight_eq,mul_comm (M.chart.T * M.chart.C)]
  refine M.far.trans_le ?_
  have hp := mul_pos (mul_pos c.contact_pos c.fp) c.hp
  exact (mul_le_mul_of_nonneg_left M.radius_le hp.le).trans_eq (by ring)

theorem weight_sum : M.chart.T + M.chart.C - 1 < M.chart.cap * M.chart.Q := by
  apply lt_trans _ M.weight_far
  nlinarith only [mul_pos (sub_pos.mpr M.chart.topt) (sub_pos.mpr M.chart.topc)]

theorem weight_one : 1 < M.chart.cap * M.chart.Q :=
  (one_lt_mul_of_lt_of_le M.chart.topt M.chart.topc.le).trans M.weight_far

theorem radius_cost : 1 < M.chart.contact * Real.sqrt M.N := by
  let c := M.chart
  apply lt_of_mul_lt_mul_right _ (mul_pos c.fp c.hp).le
  rw [one_mul]
  have hh := mul_lt_mul c.qf c.rh.le c.hp c.qp.le
  refine (hh.trans (lt_mul_of_one_lt_right (mul_pos c.qp c.rp)
    (one_lt_mul_of_lt_of_le c.topt c.topc.le))).trans ?_
  exact M.far.trans_eq (by dsimp only [c]; ring)

theorem linear_cost : M.n ≤ M.chart.contact * M.N := by
  have h := mul_lt_mul_of_pos_right M.radius_cost M.radius_pos
  rw [one_mul,mul_assoc,← pow_two,Real.sq_sqrt (zero_lt_one.trans M.N_gt).le] at h
  exact M.n_le.trans h.le

end
end SPR.N8.Infinity.Model
