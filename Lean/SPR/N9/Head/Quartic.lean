import SPR.N9.Head.Late
import SPR.N9.Envelope.Majorant

/-!
# Extract the same nonnegative quartic on both chords

The scale is read from the original upper product. Positivity of a
reading of the spectrum implies positivity after removing the squares.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open SPR.General.RadiusBound

/-- Dividing the spectrum at the middle pair. -/
structure Residual (p : ℝ[X]) : Prop where
  sheet : Sheet p 4
  factor : L.Q = ((X - C L.u) * (X - C L.v)) ^ 2 * p

theorem extract : ∃ p, L.Residual p := by
  have hm : StrictMono ![L.u,L.v] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.uv
  have hp (i : Fin 2) : 0 < ![L.u,L.v] i := L.m₁.pos.trans_le (hm.monotone (Fin.zero_le i))
  have hz (i : Fin 2) : L.Q.eval (![L.u,L.v] i) = 0 := by
    fin_cases i
    · exact L.m₁.zero false true (by decide) (by decide)
    exact L.m₂.zero false true (by decide) (by decide)
  obtain ⟨p,he,hp⟩ := Sheet.divide (m := 4) (L.valid.sheet false true) hm.injective hp hz
  exact ⟨p,hp,by simpa only [nodeProduct,Fin.prod_univ_two] using! he⟩

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem top : p.coeff 4 = (L.D.P true).coeff 4 * L.F.coeff 4 := by
  let r := ((X - C L.u)*(X - C L.v))^2
  have hm : r.Monic := ((monic_X_sub_C L.u).mul (monic_X_sub_C L.v)).pow _
  have hd : r.natDegree = 4 := by
    rw [show r = _ from rfl,natDegree_pow,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have he := hm.coeff_natDegree
  rw [hd] at he
  have hc := L.valid.lead_eq false true
  change L.Q.coeff 8 = _ at hc
  rw [h.factor,show 8 = 4+4 from rfl,coeff_mul_add_eq_of_natDegree_le hd.le h.sheet.degree,
    he,one_mul] at hc
  exact hc

theorem top_pos : 0 < p.coeff 4 :=
  h.top.symm ▸ mul_pos L.valid.lead (L.valid.top true true)

theorem pos {z : ℝ} (hp : 0 < L.Q.eval z) : 0 < p.eval z := by
  rw [h.factor,eval_mul,eval_pow] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem at_origin : 0 < Envelope.value p L.γ L.j L.a :=
  div_pos (h.pos (L.two_pos L.low))
    (Envelope.poles_pos (L.ab.trans L.bγ) L.γj.le)

theorem late_growth :
    growth L.x L.y p < step L.x L.y L.γ + step L.x L.y L.j := by
  have he := L.late_log
  have h₁ : (X - C L.u).eval L.x ≠ 0 := by
    simpa using sub_ne_zero.mpr (L.uv.trans L.vx).ne'
  have h₂ : (X - C L.u).eval L.y ≠ 0 := by
    simpa using sub_ne_zero.mpr (L.uv.trans (L.vx.trans L.xy)).ne'
  have h₃ : (X - C L.v).eval L.x ≠ 0 := by simpa using sub_ne_zero.mpr L.vx.ne'
  have h₄ : (X - C L.v).eval L.y ≠ 0 := by
    simpa using sub_ne_zero.mpr (L.vx.trans L.xy).ne'
  have hx := pow_ne_zero 2 (mul_ne_zero h₁ h₃)
  have hy := pow_ne_zero 2 (mul_ne_zero h₂ h₄)
  rw [← eval_mul,← eval_pow] at hx hy
  rw [h.factor,growth_mul hx hy (h.pos (L.four_pos L.late)).ne' (h.pos (L.four_pos L.last)).ne',
    growth_sq,growth_mul h₁ h₂ h₃ h₄] at he
  simp only [growth,step,eval_sub,eval_X,eval_C] at he ⊢
  linarith only [he]

theorem falling : Envelope.value p L.γ L.j L.y < Envelope.value p L.γ L.j L.x := by
  have hx := Envelope.poles_pos (L.xy.trans L.yγ) L.γj.le
  have hy := Envelope.poles_pos L.yγ L.γj.le
  have hp := h.pos (L.four_pos L.late)
  have hq := h.pos (L.four_pos L.last)
  rw [Envelope.value,Envelope.value,div_lt_div_iff₀ hy hx,
    ← Real.log_lt_log_iff (mul_pos hq hx) (mul_pos hp hy),Real.log_mul hq.ne' hx.ne',
    Real.log_mul hp.ne' hy.ne',Envelope.eval_poles,Envelope.eval_poles,
    Real.log_mul (sub_pos.mpr (L.xy.trans L.yγ)).ne'
      (sub_pos.mpr (L.xy.trans (L.yγ.trans L.γj))).ne',
    Real.log_mul (sub_pos.mpr L.yγ).ne' (sub_pos.mpr (L.yγ.trans L.γj)).ne']
  have he := h.late_growth
  rw [step,step,← neg_sub L.γ L.x,← neg_sub L.γ L.y,← neg_sub L.j L.x,← neg_sub L.j L.y,
    change_neg,change_neg] at he
  unfold growth changeLog at he
  linarith only [he]

end Residual

end
end SPR.N9.Head.Layout

