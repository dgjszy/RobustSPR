import SPR.N9.Span45.Exact

/-!
# Cancel six factors while preserving the spacing to the earlier contacts
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Probe
variable {L} {t : ℝ} (I : L.Probe t)
include I

theorem lower :
    step L.v t L.b + step L.v t L.m + step L.v t L.p <
    Real.log L.top + step L.v t L.β + step L.v t L.d := by
  have he := I.recover
  rw [factor_growth (L.ok.w_order true).injective (L.ok.deg true) (L.ok.w_zero true)
        (L.early₂.sign true).ne I.teval.ne',
      factor_growth (L.ok.z_order true true).injective (L.ok.edge true true)
        (L.ok.root true true) Inside.upper_v.ne' I.one.ne',
      Fin.sum_univ_four,Fin.sum_univ_four] at he
  let s := step L.v t
  change Real.log L.top + s 0 + (s L.c + s L.d + s L.j + s L.z) +
      (s L.ξ + s L.β + s L.N + s L.O) = _ at he
  unfold s at he
  have ha := L.au.trans L.uv
  have hb := L.bu.trans L.uv
  linarith only [I.rise,he,step_left I.vt (L.cpos.trans L.ca) ha,step_left I.vt L.ca ha,
    step_left I.vt (L.ξπ.trans L.πb) hb,step_right I.vt I.tj L.jm,
    step_right I.vt I.tN (L.Nδ.trans L.δp),step_neg I.vt I.tz,step_neg I.vt I.tO]

/-- A strict lower price whenever the third weak or upper even root is read. -/
theorem read :
    (t-L.b)*(L.m-t)*(L.p-t)*(L.v-L.β)*(L.d-L.v) <
    L.top*(t-L.β)*(t-L.d)*(L.v-L.b)*(L.m-L.v)*(L.p-L.v) := by
  have hb := sub_pos.mpr (L.bu.trans L.uv)
  have h₁ := sub_pos.mpr (L.bu.trans (L.uv.trans I.vt))
  have h₂ := sub_pos.mpr I.tm
  have h₃ := sub_pos.mpr I.tp
  have h₄ := sub_pos.mpr L.βv
  have h₅ := sub_pos.mpr L.vd
  have h₆ := sub_pos.mpr (L.βv.trans I.vt)
  have h₇ := sub_pos.mpr I.dt
  have h₈ := sub_pos.mpr L.vm
  have h₉ := sub_pos.mpr L.vp
  have h₁₀ := L.top_pos
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  have h := I.lower
  rw [step,step,step,step,step,← neg_sub L.m,← neg_sub L.m t,← neg_sub L.p,
    ← neg_sub L.p t,← neg_sub L.d] at h
  simp only [changeLog,Real.log_neg_eq_log] at h
  linarith only [h]
end Probe

end
end SPR.N9.Across45.Layout
