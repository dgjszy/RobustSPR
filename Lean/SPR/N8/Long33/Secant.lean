import SPR.N8.Long33.Poles

/-!
# The last two readings force the secant intercept
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Frame

variable (R : Frame)

def weight (t : ℝ) := (t + R.τ) / t
def tilt (t : ℝ) := R.weight t * (R.χ t * R.f t - 1)
def ratio := R.γ * R.δ / (R.Y * R.O)
def drift (t : ℝ) := (R.δ - t) * R.N / ((R.N - t) * R.δ)
def height (t : ℝ) := (t + R.τ) / (t - R.γ) * (R.γ * R.M t / R.Y - 1)

/-- Only a comparison at the last two actual contacts is required. -/
structure Steep : Prop where
  posP : 0 < R.χ R.p
  posQ : 0 < R.χ R.q
  angle : R.tilt R.q ≤ R.tilt R.p

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ratio : 1 < R.ratio := (one_lt_div (mul_pos H.Yp H.Op)).mpr H.product

theorem driftP : 1 < R.drift R.p := by
  rw [Frame.drift, one_lt_div (mul_pos (sub_pos.mpr H.pN) H.δp)]
  linarith only [mul_pos H.pp (sub_pos.mpr H.Nd)]

theorem driftQ : R.drift R.q < 1 := by
  rw [Frame.drift, div_lt_iff_of_neg (mul_neg_of_neg_of_pos
    (sub_neg.mpr (H.Nd.trans H.dq)) H.δp)]
  linarith only [mul_pos H.qp (sub_pos.mpr H.Nd)]

theorem weightP : 0 < R.weight R.p :=
  div_pos (add_pos_of_pos_of_nonneg H.pp H.τp) H.pp

theorem weightQ : 0 < R.weight R.q :=
  div_pos (add_pos_of_pos_of_nonneg H.qp H.τp) H.qp

theorem weights : R.weight R.q ≤ R.weight R.p := by
  rw [Frame.weight, Frame.weight, div_le_div_iff₀ H.qp H.pp]
  linarith only [mul_nonneg H.τp (sub_pos.mpr H.pq).le]

theorem height_eq {t : ℝ} (ht : t = R.p ∨ t = R.q) :
    R.height t = R.weight t * (R.ratio * (R.χ t * R.f t) * R.drift t - 1) := by
  have hp : 0 < t := ht.elim (fun h => h.trans_gt H.pp) (fun h => h.trans_gt H.qp)
  have hg : R.γ < t := ht.elim (fun h => h.symm ▸ H.γpt) (fun h => h.symm ▸ H.γq)
  have hh : R.h < t := ht.elim (fun h => h.symm ▸ H.hpt) (fun h => h.symm ▸ H.hq)
  have hl : t < R.l := ht.elim (fun h => h.trans_lt H.pl) (fun h => h.trans_lt H.ql)
  have hz := sub_pos.mpr hg
  have hY := H.Yp
  have ho := H.Op
  have hd := H.δp
  have hm : R.M t = (R.Y - R.N / R.O * R.line t) / t := by
    rw [← H.difference hh.ne hl, sub_sub_cancel, mul_div_cancel_left₀ _ hp.ne']
  rw [Frame.height, hm, H.atLast t ht, Frame.weight, Frame.ratio, Frame.drift, ← neg_sub t R.γ]
  field_simp
  ring

theorem fall (h : R.Steep) : R.height R.q < R.height R.p := by
  rw [H.height_eq (.inl rfl), H.height_eq (.inr rfl)]
  have hr := one_pos.trans H.ratio
  have a := mul_pos h.posP (one_pos.trans (H.f_gt H.Apt))
  have b := mul_pos h.posQ (one_pos.trans (H.f_gt H.Aq))
  have hp := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left H.driftP
    (mul_pos hr a)) H.weightP
  have hq := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left H.driftQ
    (mul_pos hr b)) H.weightQ
  have he := mul_le_mul_of_nonneg_left h.angle hr.le
  have hs := mul_nonneg (sub_pos.mpr H.ratio).le (sub_nonneg.mpr H.weights)
  unfold Frame.tilt at he
  linarith only [hp, hq, he, hs]

end Valid

end
end SPR.N8.Tail33
