import SPR.N8.Reverse567.Bounds

/-!
# Two prefix lower bounds with no divisions by root gaps

The first bound is slightly stronger than (263). Both use z i > a π,
which holds because z lies strictly above the first true lower root.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

include H

theorem Data.early : B.a * B.π < B.α * B.i :=
  (mul_lt_mul_of_pos_right B.aρ B.πp).trans H.prefix

theorem Data.sum : B.a - B.z < B.i - B.π := by
  have ha := H.early.trans (mul_lt_mul_of_pos_right B.αz B.ip)
  apply lt_of_mul_lt_mul_left _ B.zp.le
  linarith only [ha,mul_pos (sub_pos.mpr B.za) (sub_pos.mpr B.zπ)]

/-- The sharper first inequality removes CF/B from the denominator. -/
theorem Data.allocate : B.π - B.z < B.μ * (B.i - B.a) := by
  have ha := H.early.trans (mul_lt_mul_of_pos_right B.αz B.ip)
  have hb := mul_pos (mul_pos (sub_pos.mpr B.za) (sub_pos.mpr B.zs))
    (mul_pos B.πp (sub_pos.mpr B.ai))
  have he := mul_pos (mul_pos B.zp (sub_pos.mpr B.πs)) (sub_pos.mpr ha)
  have hm := mul_pos (sub_pos.mpr H.early)
    (add_pos (mul_pos (sub_pos.mpr B.zs) (sub_pos.mpr B.ai))
      (mul_pos B.zp (sub_pos.mpr B.zπ)))
  rw [μ,div_mul_eq_mul_div,lt_div_iff₀ (mul_pos B.zp (sub_pos.mpr B.αs))]
  apply lt_of_mul_lt_mul_left _ B.ip.le
  linarith only [hb,he,hm]

theorem Data.allocate' (hc : B.s - B.π ≤ B.a - B.z) :
    B.s - B.z < B.μ * (B.i - B.a + (B.s - B.π)) := by
  rw [μ,div_mul_eq_mul_div,lt_div_iff₀ (mul_pos B.zp (sub_pos.mpr B.αs))]
  have hr : B.z*(B.s-B.α) < B.α*(B.i-B.a+(B.s-B.π)) := by
    linarith only [H.early,mul_pos (sub_pos.mpr B.za) (sub_pos.mpr B.zπ),
      mul_le_mul_of_nonneg_left hc (sub_pos.mpr B.αz).le]
  linarith only [mul_lt_mul_of_pos_left hr (sub_pos.mpr B.zs)]

end Frame

end
end SPR.N8.Reverse567
