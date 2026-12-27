import SPR.N8.Projection566.Leg

/-!
# A lower bound for the last width from one supporting line
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

/-- The first part of (96) needs only the price of x and an interior
test in the last gap. -/
theorem earlyZ {R a j : ℝ} (hr : P.V ≤ R) (ha : a ≤ P.height R)
    (hj : j ≤ P.length R) (hap : 0 ≤ a) (hjp : 0 ≤ j) :
    a*j*(1-4*P.Z) < 3*P.μ*(1-j) := by
  have h := sub_pos.mpr (hj.trans_lt (P.jone hr))
  have hw := div_nonneg (mul_nonneg hap P.Zp.le) h.le
  have hp := (P.support hr (mul_le_mul_of_nonneg_right ha P.Zp.le) hj hw
    (div_mul_cancel₀ _ h.ne').le).trans_lt P.first_only
  have ht := P.tp
  have hz := P.Zp
  have hu := sub_pos.mpr P.Z1
  field_simp at hp
  have hc : a*j*P.Z*(1-P.t) < P.μ*(1-j)*P.t := by linarith only [hp]
  have hd : 1-4*P.Z < (1-P.t)*(1-P.Z) := by linarith only [P.lastWidth]
  apply lt_of_mul_lt_mul_right _ hz.le
  linarith only [mul_lt_mul_of_pos_right hc hu,
    mul_le_mul_of_nonneg_left hd.le (mul_nonneg (mul_nonneg hap hjp) hz.le),
    mul_lt_mul_of_pos_left P.lastWidth (mul_pos P.μp h)]

/-- A second pass uses the retained upper bound for q. -/
theorem qsharp : P.q < 1/(2+2*(1-P.q)*P.a/P.c) := by
  have h := P.head.ab
  change P.a*P.b < 2*((P.a-P.r)*(P.b-P.r)) at h
  rw [P.r_eq] at h
  have ha := P.ap
  have hc := P.cp
  have hq := sub_pos.mpr P.q1
  have hb : 2*(1-P.q)*P.a*P.q < P.b*(1-2*P.q) := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [h]
  have hh := hb.trans (mul_lt_mul_of_pos_right P.bc (sub_pos.mpr P.half))
  field_simp
  linarith only [hh]

end Profile

end
end SPR.N8.Projection566
