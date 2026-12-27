import SPR.N9.TwelveSingle.Pay

/-!
# A rational uniform bound independent of the sign of the centre
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

private theorem ratio_cut {a b h q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : a + b < h) (hq : 0 < q)
    (he : q * (2 / a + 1 / b - 1 / h) < 1 / a + 1 / h) : q < 5/8 := by
  have hp := add_pos ha hb
  have hs := one_div_lt_one_div_of_lt hp hh
  have hr : q*(2/a+1/b-1/(a+b)) < 1/a+1/(a+b) := by
    linarith only [he,hs,mul_lt_mul_of_pos_left hs hq]
  field_simp at hr
  by_contra! hu
  have hc := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*b^2+2*a*b+a^2 by positivity)
  linarith only [hr,hc,sq_nonneg (2*b-3*a),sq_nonneg a]

/-- The first ratio uses the actual first contact, not the first odd root. -/
theorem five_eighths (hs : C.row = 6) : C.earlyRatio < 5/8 := by
  obtain ⟨L,hv,hu⟩ := C.real_live hs
  have he := C.bill_lt (hs := hs) (L := L) hu hv
  have hb : (C.a-C.τ)+(C.b-C.τ) < C.h-C.τ := by
    linarith only [C.first_gap,C.aρ,C.bc,C.cw,C.wξ,C.ξπ,C.iu,C.uv,C.vd,C.dh]
  exact ratio_cut (sub_pos.mpr C.τa) (sub_pos.mpr C.τb) hb C.earlyPos he

end
end SPR.N9.Pole44.Chart
