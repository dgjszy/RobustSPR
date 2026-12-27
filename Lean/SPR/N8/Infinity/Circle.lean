import SPR.N8.Infinity.Gap

/-!
# A two-point bound on the remaining quadratic

Divide the upper low sheet by u(1-Ou) on the reversed interval.
It majorizes the transformed width, with equality at u = 1/H.
If the quadratic radius exceeds H, comparison with its reciprocal
contradicts monotonicity of that same width. No derivative is needed.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

variable (M : Model) {u w : ℝ}

/-- First three factors of the normalized contact comparison. -/
def prefactor (u : ℝ) :=
  (1 + M.chart.Y * u) ^ 2 * (1 + M.chart.Z * u) ^ 2 * ((1 - M.γ * u) / (1 - M.chart.O * u))

/-- The divided quadratic, minimized at the reciprocal of its radius. -/
def quad (u : ℝ) := 1/u - 2*M.n + M.N*u

theorem margin (hu : u ≤ 1 / M.chart.H) : 0 < 1 - M.chart.O * u := by
  have ho := zero_lt_one.trans M.chart.oo
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left hu ho.le).trans_lt
    (by rw [← mul_div_assoc,mul_one]; exact (div_lt_one M.chart.hp).mpr M.chart.ho)

theorem below (hu : u ≤ 1 / M.chart.H) : u < 1 :=
  hu.trans_lt ((div_lt_one M.chart.hp).mpr M.chart.oh)

theorem pref_pos (hu : 0 < u) (ht : u ≤ 1 / M.chart.H) : 0 < M.prefactor u := by
  have hc := M.margin ht
  have hb := sub_pos.mpr ((mul_le_of_le_one_left hu.le M.vc.2).trans_lt (M.below ht))
  have hy := M.chart.yp
  have hz := M.chart.zpos
  unfold prefactor
  positivity

theorem pref_mono (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ 1 / M.chart.H) :
    M.prefactor u ≤ M.prefactor w := by
  have hy := M.chart.yp
  have hz := M.chart.zpos
  have hp := M.margin (huw.trans hw)
  have hr := M.margin hw
  have hs := sub_pos.mpr ((mul_le_of_le_one_left hu.le M.vc.2).trans_lt
    (M.below (huw.trans hw)))
  apply mul_le_mul _ _ (div_pos hs hp).le (by positivity)
  · gcongr
  · apply (div_le_div_iff₀ hp hr).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr (M.vc.2.trans M.chart.oo.le))
      (sub_nonneg.mpr huw)]

theorem compare (hu : 0 < u) (ht : u ≤ 1 / M.chart.H) :
    M.scale * M.D₄ 1 (-u) ≤ M.prefactor u * M.quad u ∧
    (u = 1 / M.chart.H → M.scale * M.D₄ 1 (-u) = M.prefactor u * M.quad u) := by
  have hd := M.margin ht
  have he := M.identity (x := 1) (y := -u) (by linarith only [M.below ht])
  have ha : M.L₁ 1 (-u) = (M.prefactor u * M.quad u) * (u * (1-M.chart.O*u)) := by
    have hf : M.quad u * u = 1^2 + 2*M.n*1*(-u) + M.N*(-u)^2 := by
      rw [quad]
      field_simp
      ring
    rw [L₁,prefactor,← mul_assoc _ u, mul_assoc _ (M.quad u) u,hf]
    simp only [mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    conv_rhs =>
      rw [mul_right_comm _ _ (1-M.chart.O*u),mul_assoc _ (_ / _) (1-M.chart.O*u),
        div_mul_cancel₀ _ hd.ne',mul_assoc _ (1-M.γ*u)]
  have hf : M.L₀ 1 (-u) =
      (M.prefactor u*M.quad u - M.scale*M.D₄ 1 (-u)) * (u * (1-M.chart.O*u)) := by
    rw [ha] at he
    linear_combination he
  have h₀ : 0 ≤ M.L₀ 1 (-u) := by
    have hr := sub_pos.mpr ((mul_le_of_le_one_left hu.le M.ub.2).trans_lt (M.below ht))
    rw [L₀,mul_neg M.β,← sub_eq_add_neg]
    positivity
  constructor
  · rw [hf] at h₀
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h₀ (mul_pos hu hd))
  · intro heq
    have hh : 1 + M.chart.H * (-u) = 0 := by
      rw [heq,mul_neg,mul_div_cancel₀ _ M.chart.hp.ne',add_neg_cancel]
    have h : M.L₀ 1 (-u) = 0 := by rw [L₀,hh]; ring
    rw [hf] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_pos hu hd).ne')).symm

/-- This non-strict bound is sufficient for both windows. -/
theorem radius_sq : M.N ≤ M.chart.H ^ 2 := by
  by_contra! h
  let r := Real.sqrt M.N
  have hp : 0 < M.N := zero_lt_one.trans M.N_gt
  have hr : M.chart.H < r := (Real.lt_sqrt M.chart.hp.le).mpr h
  have hrp := M.chart.hp.trans hr
  have hs : r^2 = M.N := Real.sq_sqrt hp.le
  have hu := one_div_pos.mpr hrp
  have hw := one_div_pos.mpr M.chart.hp
  have hlt := one_div_lt_one_div_of_lt M.chart.hp hr
  have he : M.quad (1/r) = 2*(r-M.n) := by
    rw [quad,← hs]
    field_simp
    ring
  have hq : 0 ≤ M.quad (1/r) := by
    rw [he]
    nlinarith only [M.n_sq,hs,hrp]
  have hq' : M.quad (1/r) < M.quad (1/M.chart.H) := by
    rw [he,quad,← hs]
    have hh := M.chart.hp
    field_simp
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne)]
  have hc := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (M.pref_mono hu hlt.le le_rfl) hq' hq (M.pref_pos hw le_rfl)
  have hd := M.D₄_decreasing hlt.le (M.below le_rfl)
  have hk := mul_le_mul_of_nonneg_left hd M.scale_pos.le
  rw [(M.compare hw le_rfl).2 rfl] at hk
  exact hc.not_ge (hk.trans (M.compare hu hlt.le).1)

end
end SPR.N8.Infinity.Model
