import SPR.N9.Spur.Radius

/-!
# The factor of the lower pole pays for the larger leading gain
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

/-- Only the positive part of the quadratic loss needs to be paid for. -/
def loss (B : Data) := max 0 ((B.v ^ 2 - B.L.p) / (B.v * B.L.val B.v))
def debit (I : Interp B) := max 0 ((B.v ^ 2 - B.L.p) / ((B.v + I.ρ) * B.L.val B.v))
def charged (I : Interp B) := I.gain B.u / I.gain B.v * ell (B := B)

theorem dn (I : Interp B) : 0 ≤ debit I := le_max_left _ _

theorem ratio' :
    charged I * mid (B := B) I.β * R.front * mid (B := B) R.g ≤
      (R.Y + (B.v - B.u)) / R.Y := R.poleRatio

include R
theorem cap (hs : B.L.m * B.v ≤ B.L.p) : loss B * B.v ≤ 1 := by
  rw [← le_div_iff₀ B.vpos]
  refine max_le (div_nonneg zero_le_one B.vpos.le) ?_
  rw [div_le_div_iff₀ (mul_pos B.vpos R.Lpos) B.vpos]
  unfold Twin.Pair.val Twin.quad
  linarith only [mul_le_mul_of_nonneg_right hs B.vpos.le]

theorem plain : 1 - (B.v - B.u) * loss B ≤ ell (B := B) := by
  have hs : (B.u * B.v - B.L.p) / (B.u * B.L.val B.v) ≤ loss B := by
    apply le_trans _ (le_max_right _ _)
    rw [div_le_div_iff₀ (mul_pos B.upos R.Lpos) (mul_pos B.vpos R.Lpos)]
    linarith only [mul_pos (mul_pos (sub_pos.mpr B.uv) B.L.pp) R.Lpos]
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (sub_pos.mpr B.uv).le) 1).trans
  apply le_of_eq
  have := R.Lpos
  have := B.upos
  unfold ell
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

theorem regular (hs : B.L.m * B.v ≤ B.L.p) : B.u / B.v ≤ ell (B := B) := by
  apply le_trans _ (plain R)
  rw [div_le_iff₀ B.vpos]
  linarith only [mul_le_mul_of_nonneg_left (cap R hs) (sub_pos.mpr B.uv).le]


theorem ceiling (hs : B.L.m * B.v ≤ B.L.p) : debit I * B.v ≤ 1 := by
  have hp := add_pos B.vpos I.rp
  have h : debit I * (B.v + I.ρ) ≤ 1 := by
    rw [← le_div_iff₀ hp]
    refine max_le (div_nonneg zero_le_one hp.le) ?_
    rw [div_le_div_iff₀ (mul_pos hp R.Lpos) hp]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_le_mul_of_nonneg_right hs hp.le]
  linarith only [h,mul_nonneg (dn I) I.rp.le]

theorem bottom (hs : B.L.m * B.v ≤ B.L.p) :
    1 - (B.v - B.u) * debit I ≤ charged I := by
  have hh : debit I * (B.v + I.ρ) = loss B * B.v := by
    rw [debit,loss,max_mul_of_nonneg _ _ (add_pos B.vpos I.rp).le,
      max_mul_of_nonneg _ _ B.vpos.le,zero_mul,zero_mul]
    have := B.vpos
    have := I.rp
    have := R.Lpos
    congr 1
    field_simp
  have hu := B.upos
  have hv := B.vpos
  have hx := I.rp
  have hw := I.zp
  have he := regular R hs
  have h₁ := plain R
  rw [div_le_iff₀ hv] at he
  apply le_of_mul_le_mul_right _ (mul_pos hu (add_pos hv hx))
  rw [charged,show I.gain B.u / I.gain B.v =
    (B.u + I.ρ) * B.v / (B.u * (B.v + I.ρ)) by unfold Interp.gain; field_simp]
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (mul_pos hu (add_pos hv hx)).ne']
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos hu hv).le,
    mul_le_mul_of_nonneg_right he hx.le,
    congrArg (fun x => (B.v - B.u) * B.u * x) hh]

theorem base (hs : B.L.m * B.v ≤ B.L.p) : B.u / B.v ≤ charged I := by
  apply le_trans _ (bottom R hs)
  rw [div_le_iff₀ B.vpos]
  linarith only [mul_le_mul_of_nonneg_left (ceiling R hs) (sub_pos.mpr B.uv).le]

end Coordinates

end
end SPR.N9.Spur

