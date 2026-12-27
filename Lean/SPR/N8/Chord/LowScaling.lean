import SPR.N8.Chord.Scaling
import SPR.N8.Chord.LowEval

/-!
# Realizing the small-ratio table

Recover the positive square root e by its square. The large-ratio
exclusion also proves the one extra inequality required to discard
the nonpositive correction of the small-ratio table.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem q_scale : 1 / (P.v₀ * P.w₀ * P.f₀) ^ 2 = P.q := by
  have hh := P.Hp
  have hl := P.Lp
  have hx := P.Xp
  have hy := P.Yp
  have hq := P.qp
  rw [mul_pow,mul_pow,P.v₂,P.w₂,P.f₂]
  field_simp

theorem e_scale (hs : P.switched = true) :
    P.Y / (P.u₀ * P.v₀ * P.r₀ * P.f₀ * P.m₀) = P.ell := by
  have hh := P.Hp
  have hl := P.Lp
  have hx := P.Xp
  have hy := P.Yp
  have hq := P.qp
  have hp := P.pp
  have hr := P.Rp
  have ht := P.u₁ hs
  have hv := P.v₁
  have hs' := P.r₁
  have hf := P.f₁ hs
  have hm := P.m₁
  apply (sq_eq_sq₀ (by positivity) P.ell_pos.le).mp
  simp only [div_pow,mul_pow,P.u₂,P.v₂,P.r₂,P.f₂]
  rw [m₀]
  field_simp
  have h := P.mass_sq
  rw [massRoot] at h
  linarith only [h]

theorem s_scale (hs : P.switched = true) :
    P.v₀ * P.f₀ / (P.A * P.m₀ * P.r₀ * P.u₀ * P.c₀ ^ 4 * P.w₀ ^ 2) = P.ratio := by
  have hu := P.u₁ hs
  have hv := P.v₁
  have hr := P.r₁
  have hf := P.f₁ hs
  have hm := P.m₁
  have hw := P.w₁
  have hc := P.c₁
  have ha := P.Ap
  have hl := P.Lp
  have hy := P.Yp
  rw [ratio,massRoot,← P.e_scale hs,P.prod_eq,← P.q_scale]
  rw [show P.c₀^4 = (P.c₀^2)^2 by ring,P.c₂,P.w₂]
  field_simp
  rw [P.w₂,mul_div_cancel₀ _ hy.ne']

theorem small (hs : P.switched = true) : P.ratio ≤ P.L / P.Y := by
  have he : (P.T-P.Y)*P.factor = (P.L-P.Y)/P.Y := mul_div_cancel₀ _ (sub_pos.mpr P.YT).ne'
  have h := mul_lt_mul_of_pos_right (sub_lt_sub_right (P.oneA.trans P.AT) P.Y) P.factorp
  have hs₁ := P.not_high hs
  rw [delta] at hs₁
  rw [he,sub_div,div_self P.Yp.ne'] at h
  linarith only [h,hs₁]

theorem correction (hs : P.switched = true) :
    P.f₀ ≤ P.A * P.m₀ * P.r₀ * P.u₀ * P.c₀ ^ 4 * P.w₀ ^ 4 := by
  have hu := P.u₁ hs
  have hr := P.r₁
  have hm := P.m₁
  have hw := P.w₁
  have hc := P.c₁
  have ha := P.Ap
  have hh := P.small hs
  rw [← P.s_scale hs,← P.w₂,div_le_iff₀ (by positivity)] at hh
  apply (le_mul_of_one_le_left (zero_le_one.trans (P.f₁ hs)) P.v₁).trans
  exact hh.trans_eq (by ring)

/-- The substituted low target is nonnegative at the actual contact. -/
theorem low_nn (hs : P.switched = true) :
    0 ≤ low P.A P.T P.H P.L P.X P.Y P.R P.p P.q P.prod P.ell P.ratio P.dual := by
  have ht := Low.nonneg _ _ _ _ _ _ _ _ P.oneA.le P.w₁ P.c₁ (P.u₁ hs) P.v₁
    P.r₁ P.m₁ (P.f₁ hs) (P.correction hs)
  unfold Low.test at ht
  dsimp only at ht
  rw [P.L_scale,P.Y_scale,P.H_scale,P.X_scale,P.r₂,P.p_scale,P.Ap_eq,P.q_scale,
    P.e_scale hs,P.s_scale hs,← P.prod_eq] at ht
  exact ht

end
end SPR.N8.Back.Expanded
