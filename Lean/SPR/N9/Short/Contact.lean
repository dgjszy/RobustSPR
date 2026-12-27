import SPR.N9.Short.Cross
import SPR.N9.Tilt.LogJet

/-!
# An odd width of degree four and the actual end jets
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable (L : Layout 5)

theorem cx₅ : L.c < L.x := L.cd.trans (L.dh.trans L.hx)
theorem xy₅ : L.x < L.y := L.xγ.trans L.γy
theorem bx : L.b < L.x := L.bc.trans L.cx₅
theorem by₅ : L.b < L.y := L.bx.trans L.xy₅
theorem vx₅ : L.v < L.x := L.vd.trans (L.dh.trans L.hx)
theorem kx : L.k < L.x := L.kh.trans L.hx
theorem xn : L.x < L.n := L.xγ.trans L.γn
theorem xζ : L.x < L.ζ := L.xn.trans L.nζ
theorem x₀ : 0 < L.x := L.late.pos

theorem odd_price :
    growth L.b L.x L.W <
      step L.b L.x L.u + step L.b L.x L.v + step L.b L.x L.ζ := by
  have h₁ : L.H₀.eval L.b < 0 :=
    L.valid.second true false L.i₀b (L.bv.trans (L.vk.trans L.kk₀))
  have h₂ : 0 < L.H₀.eval L.x :=
    L.valid.third true false (L.k₀h.trans L.hx) (L.xγ.trans L.γn₀)
  have h₃ : 0 < L.H.eval L.b := L.valid.first true true (L.bu.trans L.ui)
  have h₄ : 0 < L.H.eval L.x := L.valid.third true true L.kx L.xn
  have ha : 0 < L.W.eval L.b := L.valid.pos true _ L.high.pos
  have hb : 0 < L.W.eval L.x := L.valid.pos true _ L.x₀
  have h₅ : L.H.eval L.b < L.W.eval L.b := by
    rw [W,Data.W,eval_sub]; exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ h₁)
  have h₆ : L.W.eval L.x < L.H.eval L.x := by
    rw [W,Data.W,eval_sub]; exact sub_lt_self _ h₂
  have he : growth L.b L.x L.W < growth L.b L.x L.H :=
    change_lt ha hb h₃ h₄ ((mul_lt_mul_of_pos_right h₆ h₃).trans (mul_lt_mul_of_pos_left h₅ h₄))
  rw [H,factor_growth (L.valid.z_order true true).injective (L.valid.edge true true)
    (L.valid.root true true) h₃.ne' h₄.ne',Fin.sum_univ_four] at he
  have hs := step_middle L.bu L.ui (L.iv.trans L.vx₅)
  have hk := step_middle L.bv L.vk L.kx
  have hn := step_right L.bx L.xn L.nζ
  have ho := step_neg L.bx (L.xζ.trans L.ζo)
  linarith! only [he,hs,hk,hn,ho]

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

theorem cy₅ : L.c < L.y := L.cx₅.trans L.xy₅
theorem dy₅ : L.d < L.y := L.dh.trans (L.hx.trans L.xy₅)
theorem ay₅ : L.a < L.y := L.ac.trans L.cy₅

theorem y_pos : 0 < L.Q.eval L.y := by
  have he := L.last.zero true false (by decide) (by decide)
  change L.R.eval L.y = 0 at he
  rw [← L.R_eq,eval_sub,sub_eq_zero] at he
  rw [he,eval_mul,eval_mul,eval_X]
  exact mul_pos (mul_pos L.last.pos (L.last.sign true)) (L.valid.pos true _ L.last.pos)

open Tilt

variable {m : ℕ} (L : Layout m)

theorem odd_jet {x : ℝ} (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j) :
    Jet (L.D.P true) x (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j)) := by
  have h := (Jet.const x L.neg.ne).mul (((Jet.line hc).mul (Jet.line hd)).mul (Jet.line hj))
  rw [zero_add] at h
  rw [L.valid.cubic]
  exact h

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem log_joint {x : ℝ} (hx : 0 < x) (hz : L.R.eval x = 0) (hp : 0 < L.Q.eval x)
    (hc : x ≠ L.c) (hd : x ≠ L.d) (hj : x ≠ L.j)
    (hu : x ≠ L.u) (hv : x ≠ L.v) :
    2 * (1 / (x - L.u) + 1 / (x - L.v)) + p.derivative.eval x / p.eval x =
    1 / x + (1 / (x - L.c) + 1 / (x - L.d) + 1 / (x - L.j)) +
      L.W.derivative.eval x / L.W.eval x := by
  have hq := ((Jet.line hu).mul (Jet.line hv)).square.mul (Jet.self (h.pos hp).ne')
  rw [← h.factor] at hq
  have hr := ((Jet.at_X hx).mul (L.odd_jet hc hd hj)).mul
    (Jet.self (L.valid.pos true _ hx).ne')
  have hs : Sheet L.R 8 := L.valid.sheet true false
  rw [← L.R_eq] at hs
  exact hq.contact hr hs hx
    (by rw [L.R_eq]; exact hz)

end Residual

end
end SPR.N9.Short.Layout

