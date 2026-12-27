import SPR.N9.SingleTangent.Three
import SPR.N9.TwelveSingle.Quadratic

/-!
# The same first derivative in the upper cubic charge

The radius of the quadratic remainder controls either sign of its slope.
-/
noncomputable section
namespace SPR.N9.SingleTangent
open SingleScale SPR.N8
variable (C : Pole44.Chart) {hs : C.row = 6} {L : Twin.Pair}

theorem initial (hu : C.Upper hs L) :
    1 / C.earlyRatio = 2 + (C.a - C.τ) * C.charge - (C.a - C.τ) * C.initialSlope L + fee C := by
  have ha := sub_pos.mpr C.τa
  have he := C.match_head hu
  have hi : 1 / C.earlyRatio = (C.a - C.τ) * (1 / (C.r - C.τ)) := by
    rw [Pole44.Chart.earlyRatio,one_div_div,mul_one_div]
  rw [hi,he,fee,slope,mul_add,mul_sub,mul_add,mul_div_cancel₀ _ ha.ne']

theorem upper_charge :
    let t := readout C
    (C.a - C.τ) * C.charge < 2 * t.a / t.b - t.a / t.s + t.a * t.X := by
  have ht := sub_pos.mpr C.τw
  have ha := sub_pos.mpr C.τa
  have hb := sub_pos.mpr C.τb
  have hh := sub_pos.mpr C.τh'
  have hx := sub_pos.mpr (C.τs.trans (C.sd.trans C.dx))
  have hs := sub_pos.mpr C.τs
  have hm := one_div_lt_one_div_of_lt hh (sub_lt_sub_right C.hm C.τ)
  have hl := one_div_pos.mpr (sub_pos.mpr C.τl)
  have hk := one_div_lt_one_div_of_lt hx (sub_lt_sub_right C.xh C.τ)
  have hc : C.charge < 2 / (C.b - C.τ) - 1 / (C.s - C.τ) + 1 / (C.x - C.τ) := by
    unfold Pole44.Chart.charge
    rw [← mul_one_div 2 (C.m - C.τ)]
    linarith only [hm,hl,hk]
  refine (mul_lt_mul_of_pos_left hc ha).trans_eq ?_
  change _ = 2 * rel C C.a / rel C C.b - rel C C.a / rel C C.s + rel C C.a * (1 / rel C C.x)
  unfold rel
  field_simp

theorem q_eq : (readout C).q = C.earlyRatio := by
  change rel C C.r / rel C C.a = _
  rw [rel,rel,div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  rfl

theorem lower_charge (hu : C.Upper hs L) :
    let t := readout C
    1 / t.q < 2 + 2 * t.a / t.b - t.a / t.s + t.a * t.X + fee C - (C.a - C.τ) * C.initialSlope L := by
  dsimp only
  rw [q_eq,initial C hu]
  linarith only [upper_charge C]

end SPR.N9.SingleTangent
end
