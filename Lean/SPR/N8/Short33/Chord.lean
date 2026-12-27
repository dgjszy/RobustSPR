import SPR.N8.Long33.Short

/-!
# One supporting line through the ninth observation
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def rate (t : ℝ) := (R.χ t - 1) / t
def σ := 1 / R.l - R.rate R.q * (1 - R.q / R.l)
def scale (t : ℝ) := 1 - t / R.l
def amp (t : ℝ) := R.scale t * R.χ t
def F (t : ℝ) := R.scale t * R.line t

/-- The divided excess gain decreases from v to q. The final
comparison also retains the physical distance to zero. -/
structure Low : Prop where
  gain : 1 ≤ R.χ R.q
  above : ∀ t, R.v ≤ t → t ≤ R.q → R.rate R.q ≤ R.rate t
  fall : (R.q + R.τ) * R.rate R.q ≤ (R.p + R.τ) * R.rate R.p

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem vq : R.v < R.q := H.v1.trans H.q1
theorem vp' : R.v < R.p := H.v1.trans H.p1

theorem scale_pos {t : ℝ} (ht : t ≤ R.q) : 0 < R.scale t :=
  sub_pos.mpr ((div_lt_one H.lp).mpr (ht.trans_lt H.ql))

theorem scale_unit {t : ℝ} (ht : 0 < t) : R.scale t < 1 :=
  sub_lt_self _ (div_pos ht H.lp)

variable (h : R.Low)
include h

theorem rate_pos : 0 ≤ R.rate R.q :=
  div_nonneg (sub_nonneg.mpr h.gain) H.qp.le

theorem gain_low {t : ℝ} (hv : R.v ≤ t) (ht : t ≤ R.q) : 1 ≤ R.χ t := by
  have hp := H.vp.trans_le hv
  have he := (le_div_iff₀ hp).mp ((H.rate_pos h).trans (h.above _ hv ht))
  linarith only [he]

theorem steep_low : R.Steep := by
  have hp := one_pos.trans_le (H.gain_low h H.vp'.le H.pq.le)
  have hq := one_pos.trans_le h.gain
  refine ⟨hp, hq, ?_⟩
  have he : R.weight R.q * (R.χ R.q - 1) ≤ R.weight R.p * (R.χ R.p - 1) := by
    simpa only [Frame.weight, Frame.rate, ← mul_div_assoc, div_mul_eq_mul_div] using h.fall
  have h₁ := mul_le_mul_of_nonneg_right he (one_pos.trans (H.f_gt H.Aq)).le
  have h₂ := mul_le_mul_of_nonneg_right H.weights (sub_pos.mpr (H.f_gt H.Aq)).le
  have h₃ := mul_lt_mul_of_pos_left (H.f_antitone H.Apt H.pq) (mul_pos H.weightP hp)
  unfold Frame.tilt
  linarith only [h₁, h₂, h₃]

theorem low_short : R.C < 1 :=
  H.short (H.steep_low h) (H.gain_low h le_rfl H.vq.le)
    (H.gain_low h H.v1.le H.q1.le) (H.gain_low h (H.v1.trans H.y1).le (H.yδ.trans H.dq).le)

theorem chord {t : ℝ} (hv : R.v ≤ t) (ht : t ≤ R.q) :
    1 - R.σ * t ≤ R.amp t := by
  have hp := H.vp.trans_le hv
  have hs := (le_div_iff₀ hp).mp (h.above t hv ht)
  have hl := (div_le_div_of_nonneg_right ht H.lp.le)
  have h₁ := mul_le_mul_of_nonneg_left hs (H.scale_pos ht).le
  have h₂ := mul_nonneg (mul_nonneg (H.rate_pos h) hp.le) (sub_nonneg.mpr hl)
  unfold Frame.amp Frame.σ Frame.scale at *
  simp only [div_eq_mul_inv] at *
  linarith only [h₁, h₂]

end Valid

end
end SPR.N8.Tail33
