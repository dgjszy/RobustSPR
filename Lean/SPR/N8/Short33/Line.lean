import SPR.N8.Short33.Chord
import SPR.N8.Bracket33.Sum

/-!
# The constant and finite pole cases use the same five exact readings
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem scale_Q : 1 - R.σ * R.q = R.amp R.q := by
  have hq := H.qp
  have hl := H.lp
  unfold Frame.σ Frame.amp Frame.scale Frame.rate
  field_simp
  ring

theorem amp_Q (h : R.Low) : 0 < R.amp R.q :=
  mul_pos (H.scale_pos le_rfl) (one_pos.trans_le h.gain)

theorem σ_small (h : R.Low) : R.σ ≤ 1 / R.l :=
  sub_le_self _ (mul_nonneg (H.rate_pos h) (H.scale_pos le_rfl).le)

theorem amp_ge (h : R.Low) (hs : R.σ ≤ 0) {t : ℝ}
    (hv : R.v ≤ t) (ht : t ≤ R.q) : 1 ≤ R.amp t := by
  have hh := mul_nonpos_of_nonpos_of_nonneg hs (H.vp.trans_le hv).le
  linarith only [H.chord h hv ht, hh]

theorem F_eq {t : ℝ} (ht : t < R.l) :
    R.F t = R.h * R.Y * R.O / (R.d * R.j * R.N) *
      ((R.d - t) * (R.j - t) / (R.h - t)) := by
  have hl := H.lp
  have hd := sub_pos.mpr ht
  rw [Frame.F, Frame.line, Frame.scale, show 1 - t / R.l =
    (R.l - t) / R.l by rw [sub_div, div_self hl.ne']]
  field_simp

theorem Fv : R.F R.v = R.amp R.v * ((R.v - R.i) / (R.v - R.A)) *
    (R.Y - R.v) * ((R.O - R.v) / (R.N - R.v)) := by
  rw [Frame.F, H.atV, Frame.amp]
  ring

theorem Fx : -R.F 1 = R.amp 1 * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) *
    ((R.O - 1) / R.z) := by
  rw [Frame.F, ← mul_neg, H.atX, Frame.amp]
  ring

theorem Fy : R.F R.y = R.amp R.y * R.f R.y * R.b R.y *
    ((R.y - R.A) / (R.y - R.k)) * ((R.y - R.γ) / (R.y - R.n)) * (R.δ - R.y) := by
  rw [Frame.F, H.atY, Frame.amp]
  ring

theorem Fend {t : ℝ} (ht : t = R.p ∨ t = R.q) :
    R.F t = R.amp t * R.f t * (R.γ - t) * ((R.δ - t) / (R.N - t)) := by
  rw [Frame.F, H.atLast t ht, Frame.amp]
  ring

end Valid

end
end SPR.N8.Tail33
