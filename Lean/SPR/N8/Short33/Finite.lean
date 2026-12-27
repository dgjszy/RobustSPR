import SPR.N8.Short33.Line
import SPR.N8.Bracket33.Individual

/-!
# The positive - slope case gives a finite second pole
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

def factor (R : Frame) (t : ℝ) := R.amp t / (1 - R.σ * t) / R.f R.q

end Frame

private theorem changePole (c x u f s t : ℝ) (hs : 0 < s) :
    c * (1 / s) / f * x / (u * (1 / s - t)) = c * (x / u) / (1 - s * t) / f := by
  rw [show 1 / s - t = (1 - s * t) / s by field_simp]
  rw [div_mul_eq_div_div, div_div_eq_mul_div]
  field_simp

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem fq : 0 < R.f R.q := one_pos.trans (H.f_gt H.Aq)

variable (h : R.Low)
include h

theorem positive_line {t : ℝ} (hp : 0 < t) (ht : t ≤ R.q) :
    0 < 1 - R.σ * t := by
  have h₁ := mul_le_mul_of_nonneg_right (H.σ_small h) hp.le
  have hs := H.scale_pos ht
  unfold Frame.scale at hs
  rw [one_div, inv_mul_eq_div] at h₁
  exact sub_pos.mpr (h₁.trans_lt (sub_pos.mp hs))

theorem factor_ge {t : ℝ} (hv : R.v ≤ t) (ht : t ≤ R.q) : 1 / R.f R.q ≤ R.factor t :=
  div_le_div_of_nonneg_right
    ((one_le_div (H.positive_line h (H.vp.trans_le hv) ht)).mpr (H.chord h hv ht)) H.fq.le

theorem endFactor {t : ℝ} (ht : R.y ≤ t) (hq : t < R.q) :
    1 ≤ R.factor t * R.f t := by
  have ha := H.Ay.trans_le ht
  have hp := H.f_antitone ha hq
  have hv := (H.v1.trans H.y1).le.trans ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (H.factor_ge h hv hq.le) (H.fq.trans hp).le)
  rw [one_div, inv_mul_eq_div]
  exact (one_lt_div H.fq).mpr hp |>.le

theorem qFactor : R.factor R.q * R.f R.q = 1 := by
  rw [Frame.factor, H.scale_Q, div_self (H.amp_Q h).ne', div_mul_cancel₀ _ H.fq.ne']

variable (hs : 0 < R.σ)
include hs

theorem further : R.q < 1 / R.σ := by
  rw [lt_div_iff₀ hs, mul_comm]
  exact sub_pos.mp (H.positive_line h H.qp le_rfl)

/-- Only the comparison changes pole. The observations are unchanged. -/
def finite : Trial R where
  L := 1 / R.σ
  c := R.h * R.Y * R.O / (R.d * R.j * R.N) * (1 / R.σ) / R.f R.q
  qL := H.further h hs
  cp := div_pos (mul_pos (div_pos (mul_pos (mul_pos H.hp H.Yp) H.Op)
    (mul_pos (mul_pos H.dp H.jpos) H.Np)) (one_div_pos.mpr hs)) H.fq

theorem finite_eq {t : ℝ} (ht : t ≤ R.q) :
    (H.finite h hs).J t = R.F t / (1 - R.σ * t) / R.f R.q := by
  rw [H.F_eq (ht.trans_lt H.ql)]
  exact changePole _ _ _ _ _ _ hs

end Valid

end
end SPR.N8.Tail33
