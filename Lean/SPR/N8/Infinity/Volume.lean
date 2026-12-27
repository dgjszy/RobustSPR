import SPR.N8.Infinity.Transform

/-!
# The common constant in projective coordinates

The two lower spectra and the product of the weak cubic and the true
lower endpoint agree at i and v. The common constant is positive.
Its two factorizations imply a strict lower bound on the quadratic
and therefore the real analogue of the complex triangle inequality.
-/

namespace SPR.N8.Infinity.Model

open Layout

noncomputable section

variable (M : Model)

/-- Common projective constant. -/
def volume :=
  M.chart.l * M.chart.A * M.chart.P * M.chart.Q * M.chart.R * M.chart.T * M.chart.C

theorem volume_pos : 0 < M.volume :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos M.chart.lp M.chart.ap)
    M.chart.pp) M.chart.qp) M.chart.rp) M.chart.tp) M.chart.cp

theorem volume_eq : M.L₀ 0 1 = M.volume ∧ M.L₁ 0 1 = M.volume := by
  have he : (0:ℝ)+1 ≠ 0 := by norm_num
  have hx : M.atXY 0 1 = M.i := by simp [atXY]
  have hh := M.transform_mid he
  have h₀ := M.transform₀ he
  have h₁ := M.transform₁ he
  rw [hx,← M.common _ (by simp [g] : M.g M.i = 0)] at hh
  rw [hx] at h₀
  rw [hx,M.share_i] at h₁
  have hv : third M.chart 0 1 * fourth M.chart 0 1 = M.volume := by
    simp only [third,fourth,volume]
    ring
  rw [hv] at hh
  exact ⟨mul_left_cancel₀ M.v_pos_lo.ne' (h₀.symm.trans hh),
    mul_left_cancel₀ M.v_pos_lo.ne' (h₁.symm.trans hh)⟩

theorem volume_low : (M.chart.g * M.chart.F * M.chart.H) ^ 2 * M.β = M.volume := by
  rw [← M.volume_eq.1,L₀]
  ring

theorem volume_high : (M.chart.Y * M.chart.Z) ^ 2 * M.N * M.γ = M.volume := by
  rw [← M.volume_eq.2,L₁]
  ring

/-- The geometric mean bound retains strictness even for a drop in degree. -/
theorem volume_strict :
    M.chart.g * M.chart.F * M.chart.H * (M.chart.Y * M.chart.Z) < M.volume := by
  have c := M.chart
  have h₁ := mul_lt_mul M.chart.gl M.chart.qf.le M.chart.fp M.chart.lp.le
  have h₂ := mul_lt_mul (mul_lt_mul h₁ M.chart.rh.le M.chart.hp
    (mul_pos M.chart.lp M.chart.qp).le)
    (mul_lt_mul M.chart.ya M.chart.zp.le M.chart.zpos M.chart.ap.le).le
    (mul_pos M.chart.yp M.chart.zpos)
    (mul_pos (mul_pos M.chart.lp M.chart.qp) M.chart.rp).le
  have h₃ := lt_mul_of_one_lt_right
    (mul_pos (mul_pos (mul_pos M.chart.lp M.chart.qp) M.chart.rp)
      (mul_pos M.chart.ap M.chart.pp)) (one_lt_mul_of_lt_of_le M.chart.topt M.chart.topc.le)
  apply (h₂.trans h₃).trans_eq
  rw [volume]
  ring

theorem N_gt : 1 < M.N := by
  have h₀ := M.volume_low
  have h₁ := M.volume_high
  have a := mul_pos (mul_pos M.chart.gp M.chart.fp) M.chart.hp
  have b := mul_pos M.chart.yp M.chart.zpos
  have h : M.volume ≤ (M.chart.g*M.chart.F*M.chart.H)^2 :=
    h₀ ▸ mul_le_of_le_one_right (sq_nonneg _) M.ub.2
  have hh : M.chart.Y*M.chart.Z < M.chart.g*M.chart.F*M.chart.H := by
    exact lt_of_mul_lt_mul_left (by rw [← pow_two]; exact M.volume_strict.trans_le h) a.le
  have hb : (M.chart.Y*M.chart.Z)^2 < M.volume :=
    (show (M.chart.Y*M.chart.Z)^2 < _ by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right hh b).trans M.volume_strict
  by_contra! hN
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg (M.chart.Y*M.chart.Z)) hN) M.gamma_pos.le
  exact hb.not_ge (h₁ ▸ hu.trans (mul_le_of_le_one_right (sq_nonneg _) M.vc.2))

/-- In particular the transformed quadratic has nonpositive discriminant. -/
theorem n_sq : M.n ^ 2 ≤ M.N := by
  rcases lt_or_ge M.n 0 with hn | hn
  · have h := M.outer (-M.n) (.inr (neg_nonneg.mpr hn.le))
    nlinarith
  rcases lt_or_ge 1 M.n with hn' | hn'
  · have h := M.outer (-M.n) (.inl (neg_lt_neg hn'))
    nlinarith
  · nlinarith only [M.N_gt,mul_nonneg hn (sub_nonneg.mpr hn')]

end
end SPR.N8.Infinity.Model
