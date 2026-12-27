import SPR.N9.TwelveSingle.Initial

/-!
# An additive separation without a derivative estimate
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem far (t : ℝ) :
    (C.F true).eval t = C.lead true true *
      ((C.ρ-t)*(C.π-t)*(C.γ-t)*(C.δ-t)) := by
  rw [C.evalF1,← neg_sub t C.ρ,← neg_sub t C.π,← neg_sub t C.γ,← neg_sub t C.δ]
  simp only [neg_mul,mul_neg,neg_neg]

theorem first_gap : C.ρ+C.π < C.i+C.τ := by
  have he := C.first_gain
  rw [C.far C.τ,C.evalF1 C.i,← neg_sub C.γ C.i,
    ← neg_sub C.δ C.i] at he
  simp only [mul_neg,neg_mul,neg_neg] at he
  replace he := (mul_lt_mul_iff_right₀ (C.lp _ _)).mp he
  by_contra! hx
  have hp : (C.i-C.ρ)*(C.i-C.π) ≤ (C.ρ-C.τ)*(C.π-C.τ) := by
    linarith only [mul_nonneg (sub_pos.mpr C.τi).le (sub_nonneg.mpr hx)]
  have hρ := C.ρc.trans (C.cw.trans (C.wξ.trans (C.ξπ.trans C.πi)))
  have hi := sub_pos.mpr (C.iγ.trans C.γδ)
  have hg := sub_pos.mpr C.iγ
  have ha := mul_pos (sub_pos.mpr hρ) (sub_pos.mpr C.πi)
  have hf := mul_le_mul hp (sub_le_sub_left C.τi.le C.γ) hg.le (ha.le.trans hp)
  exact he.not_ge (mul_le_mul hf (sub_le_sub_left C.τi.le C.δ) hi.le
    ((mul_pos ha hg).le.trans hf))

theorem h_far : 2*(C.a-C.τ) < C.h-C.τ := by
  linarith only [C.first_gap,C.aρ,C.ρc,C.cw,C.wξ,C.ξπ,C.iu,C.uv,C.vd,C.dh]

end
end SPR.N9.Pole44.Chart
