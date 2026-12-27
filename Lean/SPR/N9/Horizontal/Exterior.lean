import SPR.N9.Horizontal.TwoRates
import SPR.N9.Horizontal.Square

/-!
# The final weak odd root pays the third-root distance
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


open Tilt

theorem ordered_sum : L.u + L.v < L.b + L.x := by
  have he := L.odd_price
  have hn : 0 ≤ growth L.b L.x L.W :=
    change_nonneg (L.valid.pos true _ L.high.pos)
      (L.valid.width_mono true L.high.pos L.bx.le)
  have hg : 0 < step L.b L.x L.u + step L.b L.x L.v := by
    linarith only [he,hn,step_neg L.bx L.xζ]
  have hp := mul_pos (sub_pos.mpr L.bu) (sub_pos.mpr L.bv)
  have hq := mul_pos (sub_pos.mpr (L.uv.trans L.vx₅)) (sub_pos.mpr L.vx₅)
  have ht : (L.u-L.b)*(L.v-L.b) < (L.x-L.u)*(L.x-L.v) := by
    rw [← Real.log_lt_log_iff hp hq,Real.log_mul (sub_pos.mpr L.bu).ne' (sub_pos.mpr L.bv).ne',
      Real.log_mul (sub_pos.mpr (L.uv.trans L.vx₅)).ne' (sub_pos.mpr L.vx₅).ne']
    rw [step,step,changeLog,changeLog,← neg_sub L.u L.b,← neg_sub L.v L.b,
      Real.log_neg_eq_log,Real.log_neg_eq_log] at hg
    linarith only [hg]
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr L.bx)).mp
  linarith only [ht]

theorem lower_le : L.lower ≤ L.q := by
  have he := L.valid.widths true 4
  rw [Data.W,coeff_sub] at he
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (L.valid.lead true).le

theorem high_order :
    L.q * (L.i + L.k + L.n + L.o) ≤ L.lower * (L.i₀ + L.k₀ + L.n₀ + L.o₀) := by
  have he := L.valid.widths true 3
  rw [Data.W,coeff_sub,(L.valid.edge_terms true true).next,
    (L.valid.edge_terms true false).next] at he
  unfold q lower i k n o i₀ k₀ n₀ o₀ H H₀
  simp only [neg_mul] at he
  rw [mul_assoc,mul_assoc _ ((L.D.A true false).coeff 4)]
  apply mul_le_mul_of_nonneg_left _ (L.valid.lead true).le
  linarith only [he]

theorem at_z : L.Q.eval L.z = L.R.eval L.z := by
  have he := L.valid.weak true 8 (by decide) (by decide) (by decide)
  exact (L.cross true he).trans (L.cross false he).symm

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem big_j (S : Tilt.Split p) (hb : S.B.m < L.y) :
    3 * L.c + (L.y - L.c) < L.j - L.c := by
  have hz := L.yj.trans L.cz₅
  have hl := S.first_center L.low.pos (h.pos (L.one_pos L.low)) h.start_rate
  have hq := S.outer L.low.pos L.ab L.bu L.uv L.vx₅ L.xy₅ hz L.ordered_sum hl hb
  have hk : ((L.z-L.u)*(L.z-L.v))^2*p.eval L.z = L.R.eval L.z := by
    rw [← L.at_z,h.factor]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  have hh := mul_pos (mul_pos (mul_pos (sub_pos.mpr (L.ay₅.trans hz))
    (sub_pos.mpr (L.by₅.trans hz))) (sub_pos.mpr (L.xy₅.trans hz))) (sub_pos.mpr hz)
  rw [hk,L.lower_eval,mul_div_cancel_right₀ _ (sq_pos_of_pos hh).ne',h.coefficients.1] at hq
  have hp : 0 < (L.q-L.lower)*(L.c+L.d+L.j-2*(L.a+L.b+L.x+L.y)) := by
    have he := h.coefficients.2
    unfold intercept delta at hq
    unfold extra at he
    linarith only [he,hq,L.high_order]
  have ht := pos_of_mul_pos_right hp (sub_nonneg.mpr L.lower_le)
  have ha : 0 < L.a := L.low.pos
  linarith only [ht,ha,L.dy₅,L.ordered_sum,L.cu,L.uv]

end Residual


end
end SPR.N9.Crown.Layout


