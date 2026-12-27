import SPR.N8.High33.Frame

/-!
# The original late comparison with its unmodified final pole
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

/-- Only change the common positive coefficient of the two-pole function. -/
def plain (d : ℝ) (hd : 0 < d) : Trial R where
  L := R.l
  c := R.h * R.l * R.Y * R.O / (R.d * R.j * R.N) / d
  qL := H.ql
  cp := div_pos (div_pos (mul_pos (mul_pos (mul_pos H.hp H.lp) H.Yp) H.Op)
    (mul_pos (mul_pos H.dp H.jpos) H.Np)) hd

theorem plain_eq (d : ℝ) (hd : 0 < d) (t : ℝ) :
    (H.plain d hd).J t = R.line t / d := by
  unfold Trial.J plain Frame.line
  dsimp
  ring

variable (h : R.Angular)
include h

theorem final_pos : 0 < R.χ R.q * R.f R.q :=
  mul_pos (div_pos h.uq H.βp) H.fq

theorem final_dom {t : ℝ} (ht : R.U R.q * R.f R.q ≤ R.U t * R.f t) :
    1 ≤ R.χ t * R.f t / (R.χ R.q * R.f R.q) := by
  rw [one_le_div (H.final_pos h), χ, χ, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ht H.βp.le

def exactTrial : Trial R := H.plain _ (H.final_pos h)

theorem exact_eq (t : ℝ) :
    (H.exactTrial h).J t = R.line t / (R.χ R.q * R.f R.q) := H.plain_eq _ _ _

theorem exact_p : (H.exactTrial h).J R.p < R.γ - R.p := by
  rw [H.exact_eq h, H.atLast _ (.inl rfl)]
  convert H.last_p (H.final_dom h h.pp) using 1
  ring

theorem exact_q : R.γ - R.q < (H.exactTrial h).J R.q := by
  rw [H.exact_eq h, H.atLast _ (.inr rfl)]
  have hp := H.final_pos h
  rw [mul_assoc, mul_div_cancel_left₀ _ hp.ne']
  simpa only [one_mul] using H.last_q

/-- The original two-pole comparison at the penultimate even root. -/
def exactTest := (H.exactTrial h).toTest H R.γ (H.exact_p h) (H.exact_q h)

theorem exact_y : R.priceY * (R.p - R.y) < (H.exactTest h).J R.y := by
  change _ < (H.exactTrial h).J R.y
  rw [H.exact_eq h, H.atY]
  convert H.scaled_y (H.final_dom h h.yy) using 1
  ring

end Valid

end
end SPR.N8.Tail33
