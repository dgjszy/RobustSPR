import SPR.N9.FifthGain.Second

/-!
# Removing the first two abscissae from the rising case

Strict comparison with the fifth price gives two low-root products.
The middle weak root is below their midpoint. The fourth price then
puts the third weak root strictly below a harmonic bound.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem first_product (ht : lifted M) : η M * c M < r M * s M := by
  have h₁ := first_lock M ht
  have hl : η M - r M < s M - c M := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (ar M)).le
    have hp := mul_pos (sub_pos.mpr ((rb M).trans ((bR M).trans (Rη M))))
      (sub_pos.mpr (rc M))
    linarith only [h₁,hp]
  have hn : 0 ≤ a M := M.init
  linarith only [h₁,mul_le_mul_of_nonneg_left hl.le hn]

theorem second_product (ht : lifted M) :
    r M * s M < b M * (s M + r M - c M) := by
  have h₀ := second_lock M ht
  unfold leftB rightB at h₀
  have hb : 0 < b M := tp M 1 (by decide)
  have h₁ := mul_lt_mul_of_pos_left (sub_lt_sub_right (Rη M) (b M))
    (mul_pos hb (sub_pos.mpr (bc M)))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (bR M)).le
  linarith only [h₀,h₁]

theorem midpoint (ht : lifted M) : 2 * c M < s M + r M := by
  have hb : 0 < b M := tp M 1 (by decide)
  have hh := (first_product M ht).trans (second_product M ht)
  have he := mul_lt_mul_of_pos_right ((bR M).trans (Rη M)) (hb.trans (bc M))
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [he,hh]

theorem lock (ht : lifted M) :
    (s M - e M) * (z M - r M) < (z M - s M) * (e M - r M) := by
  have hd := sub_pos.mpr ((eP M).trans (E M).si)
  linarith only [low_lock M (implies_rise M ht),
    mul_lt_mul_of_pos_right (midpoint M ht) hd]

/-- A bound not involving a, b, c, r or the upper odd root. -/
theorem harmonic (ht : lifted M) : (s M - P M) * z M < (z M - s M) * P M := by
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have hz := (eP M).trans (E M).si
  have hv : 0 < z M := (E M).ip
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((rc M).trans ((cP M).trans (E M).si))).le
  have h₁ := mul_lt_mul_of_pos_left (lock M ht) hv
  have h₂ := mul_pos (mul_pos (sub_pos.mpr (sz M)) hr) (sub_pos.mpr hz)
  have h₃ := mul_pos (sub_pos.mpr (eP M)) (mul_pos (sub_pos.mpr ((rc M).trans
    ((cP M).trans (E M).si))) (add_pos hv (sub_pos.mpr (sz M))))
  linarith only [h₁,h₂,h₃]

end SPR.N9.FifthGain
end
