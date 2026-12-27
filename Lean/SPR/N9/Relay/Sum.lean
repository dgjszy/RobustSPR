import SPR.N9.Relay.Density

/-!
# A two-point comparison including a coincident first even root
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


theorem αc : T.α < T.c := T.F.αρ.trans T.F.ρc
theorem rξ : T.r < T.ξ := T.F.ra.trans (T.F.aη.trans T.F.ηξ)

private theorem at_zero {x : ℝ} (h : x < T.c) (hz : T.F.X.eval x * T.F.E.eval x = 0) :
    T.line x = x * (T.ξ - x) * T.density x := by
  apply mul_right_cancel₀ (T.scale_pos h).ne'
  rw [← T.Q_eval,← T.density_eq h]
  change (T.F.X*T.F.E + X*T.F.C*T.F.H').eval x = _
  rw [eval_add,eval_mul,hz,zero_add,eval_mul,eval_mul,eval_X]

theorem r_line : T.line T.r = T.r*(T.ξ-T.r)*T.density T.r :=
  T.at_zero T.F.rc (mul_eq_zero_of_left
    (T.ok.weak false 1 (by decide) (by decide) (by decide)) _)

theorem α_line : T.line T.α = T.α*(T.ξ-T.α)*T.density T.α :=
  T.at_zero T.αc (mul_eq_zero_of_right _ (T.ok.root false false 0))

theorem line_le {t : ℝ} (h : t < T.r) (ha : t < T.α) :
    t * (T.ξ - t) * T.density t ≤ T.line t := by
  apply le_of_mul_le_mul_right _ (T.scale_pos (h.trans T.F.rc))
  rw [← T.Q_eval,← T.density_eq (h.trans T.F.rc)]
  have hx : 0 < T.F.X.eval t := by
    have hh := T.ok.weak_eval false t
    change T.F.X.eval t = T.F.X.coeff 4 *
      ((t-T.r)*(t-T.s)*(t-T.h)*(t-T.l)) at hh
    rw [hh,mul_assoc _ (t-T.h)]
    exact mul_pos (T.ok.lead _) (mul_pos
      (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans T.F.rs)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans T.rh)) (sub_neg.mpr (h.trans T.rl))))
  have he : 0 < T.F.E.eval t := T.ok.first false false ha
  change _ ≤ (T.F.X*T.F.E + X*T.F.C*T.F.H').eval t
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X]
  exact le_add_of_nonneg_left (mul_pos hx he).le

private theorem costly {t x : ℝ} (ht : 0 < t) (hx : t < x) (hξ : x < T.ξ)
    (h₁ : t * (T.ξ - t) * T.density t ≤ T.line t)
    (h₂ : T.line x = x * (T.ξ - x) * T.density x)
    (h₃ : T.density x < T.density t) :
    t*x*T.slopeQ < T.Q.eval 0*(T.ξ-t-x) := by
  have hm := (mul_lt_mul_of_pos_left h₃
    (mul_pos ht (sub_pos.mpr (hx.trans hξ)))).trans_le h₁
  have ha := mul_lt_mul_of_pos_left hm (mul_pos (ht.trans hx) (sub_pos.mpr hξ))
  have hb := congrArg (fun y : ℝ ↦ t*(T.ξ-t)*y) h₂
  dsimp only at hb
  unfold line at ha hb
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hx).le
  linarith only [ha,hb]

theorem den_lt {t x : ℝ} (h : t < x) (hx : x < T.c) (hs : T.phi x < T.phi t) :
    T.density x < T.density t :=
  mul_lt_mul_of_pos_left (mul_lt_mul hs (T.off_lt h hx).le (T.off_pos hx)
    (T.phi_pos (h.trans hx)).le) T.mass_pos

theorem early : T.r + T.α < T.ξ := by
  have hr := T.F.αp
  have hn := T.slopeQ_pos
  rcases lt_trichotomy T.r T.α with h|h|h
  · have hh := T.costly T.rp h T.F.αξ T.r_line.ge T.α_line
      (T.den_lt h T.αc (T.right h T.αc))
    have ht := pos_of_mul_pos_right ((mul_pos (mul_pos T.rp hr) hn).trans hh) T.qzero.le
    linarith only [ht]
  · let t := T.r*T.Q.eval 0/T.line T.r
    have hp : 0 < t := div_pos (mul_pos T.rp T.qzero) (T.line_pos T.rp)
    have hl : t < T.r := by
      apply (div_lt_iff₀ (T.line_pos T.rp)).mpr
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos T.rp hn)) T.rp
    have hh := T.costly hp hl T.rξ (T.line_le hl (hl.trans_eq h)) T.r_line
      (T.den_lt hl T.F.rc (T.left hp hl))
    have te : t*T.line T.r = T.r*T.Q.eval 0 := div_mul_cancel₀ _ (T.line_pos T.rp).ne'
    unfold line at te
    apply lt_of_mul_lt_mul_left _ T.qzero.le
    rw [← h]
    linarith only [hh,te]
  · have hh := T.costly hr h T.rξ T.α_line.ge T.r_line (T.den_lt h T.F.rc (T.left hr h))
    have ht := pos_of_mul_pos_right ((mul_pos (mul_pos hr T.rp) hn).trans hh) T.qzero.le
    linarith only [ht]

end Rows

end
end SPR.N9.Relay

