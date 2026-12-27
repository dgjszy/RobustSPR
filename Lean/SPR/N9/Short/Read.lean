import SPR.N9.Short.Late
import SPR.N9.Quintic.Cap

/-!
# Evaluate the two chords on one nonnegative residual quartic
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable {m : ℕ} (L : Layout m)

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
    · exact L.m₁.zero true true (by decide) (by decide)
    exact L.m₂.zero true true (by decide) (by decide)
  obtain ⟨p,he,hp⟩ := Sheet.divide (m := 4) (L.valid.sheet true true) hm.injective hp hz
  exact ⟨p,hp,by simpa only [nodeProduct,Fin.prod_univ_two] using! he⟩

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem pos {z : ℝ} (hp : 0 < L.Q.eval z) : 0 < p.eval z := by
  rw [h.factor,eval_mul,eval_pow] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

open SPR.N8.Head

theorem base {t : ℝ} (hr : L.r < t) (hg : t < L.γ) (hs : 0 < L.Q.eval t) :
    0 < value p L.r L.γ L.j t :=
  div_pos (h.pos hs) (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hg))
    (sub_pos.mpr (hg.trans L.γj)))

theorem log_at {t g j : ℝ} (hr : L.r < t) (hg : t < g) (hz : t < j)
    (hu : t ≠ L.u) (hv : t ≠ L.v) (hs : 0 < L.Q.eval t) :
    Real.log (L.Q.eval t) =
      2 * (Real.log (t-L.u) + Real.log (t-L.v)) + Real.log (value p L.r g j t)
      + Real.log (t-L.r) + Real.log (t-g) + Real.log (t-j) := by
  have hi := sub_ne_zero.mpr hu
  have hj := sub_ne_zero.mpr hv
  have hm := (sub_pos.mpr hr).ne'
  have hn := (sub_pos.mpr hg).ne'
  have ho := (sub_pos.mpr hz).ne'
  have hu' := mul_ne_zero hi hj
  have hr' := mul_ne_zero hm hn
  have hp := (h.pos hs).ne'
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    Real.log_mul (pow_ne_zero 2 hu') hp,Real.log_pow,Real.log_mul hi hj,
    value,Real.log_div hp (mul_ne_zero hr' ho),Real.log_mul hr' ho,Real.log_mul hm hn,
    ← neg_sub t g,← neg_sub t j,Real.log_neg_eq_log,Real.log_neg_eq_log]
  ring

theorem log_value {t : ℝ} (hr : L.r < t) (hg : t < L.γ)
    (hu : t ≠ L.u) (hv : t ≠ L.v) (hs : 0 < L.Q.eval t) :
    Real.log (L.Q.eval t) =
      2 * (Real.log (t-L.u) + Real.log (t-L.v)) + Real.log (value p L.r L.γ L.j t)
      + Real.log (t-L.r) + Real.log (t-L.γ) + Real.log (t-L.j) :=
  h.log_at hr hg (hg.trans L.γj) hu hv hs

theorem rising :
    value p L.r L.γ L.j L.a * (L.c-L.a) < value p L.r L.γ L.j L.b * (L.c-L.b) := by
  have hu := L.one_pos L.low
  have hv := L.one_pos L.high
  have ha := h.base L.ra (L.ac.trans L.cγ) hu
  have hb := h.base (L.ra.trans L.ab) (L.bc.trans L.cγ) hv
  rw [← Real.log_lt_log_iff (mul_pos ha (sub_pos.mpr L.ac)) (mul_pos hb (sub_pos.mpr L.bc)),
    Real.log_mul ha.ne' (sub_pos.mpr L.ac).ne',Real.log_mul hb.ne' (sub_pos.mpr L.bc).ne',
    ← neg_sub L.a L.c,← neg_sub L.b L.c,Real.log_neg_eq_log,Real.log_neg_eq_log]
  have he := L.early_log
  unfold growth step changeLog at he
  rw [h.log_value L.ra (L.ac.trans L.cγ) (L.ab.trans L.bu).ne (L.ab.trans L.bv).ne hu,
    h.log_value (L.ra.trans L.ab) (L.bc.trans L.cγ) L.bu.ne L.bv.ne hv] at he
  linarith only [he]

end Residual

namespace Residual

variable {T : Layout 3} {p : ℝ[X]} (h : T.Residual p)
include h

open SPR.N8.Head

theorem falling :
    value p T.r T.γ T.j T.y < value p T.r T.γ T.j T.x := by
  have hu := T.three_pos T.late
  have hv := T.three_pos T.last
  have ha := T.rc.trans T.cx
  have hb := ha.trans T.xy
  have hx := T.xy.trans T.yγ
  rw [← Real.log_lt_log_iff (h.base hb T.yγ hv) (h.base ha hx hu)]
  have he := T.late_log
  unfold growth step changeLog at he
  rw [h.log_value ha hx (T.uv.trans T.vx).ne' T.vx.ne' hu,
    h.log_value hb T.yγ (T.uv.trans (T.vx.trans T.xy)).ne' (T.vx.trans T.xy).ne' hv] at he
  linarith only [he]

end Residual


end
end SPR.N9.Short.Layout




