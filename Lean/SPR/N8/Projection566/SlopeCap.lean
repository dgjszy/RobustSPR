import SPR.N8.Projection566.Far

/-!
# A sharper chord in the part beyond its turning point
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

/-- In the increasing regime of b + gq/b the true odd root can
replace the second contact. -/
theorem rational (h : P.g * P.q ≤ P.e ^ 2) :
    P.q ≤ 1 / (1 + (P.g - P.e) / (P.e * (1 - P.σ))) := by
  have hl := P.chord
  have hh : P.arc * (1 - P.q) * P.e < P.ε * (P.e - P.g * P.q) := by
    apply lt_of_mul_lt_mul_right _ P.bp.le
    have hg := mul_le_mul_of_nonneg_right P.eb.le P.ep.le
    rw [← sq] at hg
    have hf := mul_nonneg (sub_nonneg.mpr P.eb.le) (sub_nonneg.mpr (h.trans hg))
    unfold arc ε at *
    linarith only [hf, mul_lt_mul_of_pos_right hl P.ep]
  have hu := P.ep
  have hv := sub_pos.mpr P.σ1
  have hg := sub_pos.mpr (P.e1.trans P.g1)
  rw [le_div_iff₀ (by positivity), mul_add, mul_one, ← mul_div_assoc, ← le_sub_iff_add_le',
    div_le_iff₀ (mul_pos hu hv)]
  apply le_of_mul_le_mul_left _ P.εp
  unfold arc at hh
  linarith only [hh]

theorem half_c : 1/2 < P.c := by
  have hh : 1 - P.c = (1 - P.a) * P.arc / ((1 - P.a) * (1 + P.u) + P.arc) := by
    rw [P.c_eq, arc, mul_assoc (1 - P.a) P.σ]
  have ha := sub_pos.mpr P.a1
  have hp := P.arc_pos
  have hu := P.up
  rw [eq_div_iff (by positivity)] at hh
  by_contra! he
  have h := mul_le_mul_of_nonneg_right (show P.c ≤ 1/2 from he)
    (show 0 ≤ (1 - P.a) * (1 + P.u) + P.arc by positivity)
  linarith only [h, hh, mul_pos ha hu, mul_pos P.ap hp, mul_pos ha (sub_pos.mpr P.arc_one)]

end Profile

end
end SPR.N8.Projection566
