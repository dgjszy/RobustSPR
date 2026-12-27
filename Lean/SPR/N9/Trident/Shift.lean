import SPR.N9.Spur.Debit

/-!
# A common shift in the rate and the value
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)


def scale (I : Interp B) := (B.v + I.ρ) * B.L.val B.v / B.v

def level (I : Interp B) := 2 * B.v - 2 * B.L.m + I.ρ

include R

theorem scale_pos : 0 < scale I := div_pos (mul_pos (add_pos B.vpos I.rp) R.Lpos) B.vpos

/-- The extra pole only increases the transformed first increment. -/
theorem shift (hm : B.L.m < 0) :
    (B.v - B.u) * (scale I - B.v * level I) ≤ (charged I - 1) * B.v * scale I := by
  have hv := B.vpos
  have hu := B.upos
  have hp := I.zp
  have hr := I.rp
  have hl := R.Lpos
  unfold charged Interp.gain ell scale level
  field_simp
  unfold Twin.Pair.val Twin.quad
  have hw := sub_pos.mpr B.uv
  have hq := B.L.pp
  rw [← sub_nonneg]
  generalize B.L.p = q at hq ⊢
  generalize B.L.m = m at hm ⊢
  rw [show B.v = B.u + (B.v - B.u) by ring,show m = -(-m) by ring]
  have h' := neg_pos.mpr hm
  generalize B.v - B.u = w at hw ⊢
  generalize -m = d at h' ⊢
  ring_nf
  positivity

end
end SPR.N9.Trident

