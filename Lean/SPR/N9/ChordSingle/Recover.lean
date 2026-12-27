import SPR.N9.ChordCost.Endpoint
import SPR.N9.TwelveSingle.Physical

/-!
# Recovering the shifted first price from the actual three lower rows
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem shifted_bound {L : Twin.Pair} {hs : C.row = 6} (hv : (C.capture hs L).Live) :
    C.τ+C.x+C.y-C.m < 2*L.m :=
  hv.strong_centre (.inl (C.mγ hs))

/-- The actual signed first price, retaining the positive part in the correct scale. -/
theorem initial_cost {L : Twin.Pair} {hs : C.row = 6} (hv : (C.capture hs L).Live)
    (hu : C.Upper hs L) :
    C.excess * L.val C.τ < C.earlyRatio * (C.τ+C.m-C.x-C.y) := by
  have hh := C.budget_slope hu
  have hp := C.center_pos hu
  have h₁ : C.excess ≤ C.earlyRatio*C.initialSlope L := sub_le_iff_le_add'.mpr hh
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ hp.le) ?_
  rw [mul_assoc,initialSlope,div_mul_cancel₀ _ hp.ne']
  apply mul_lt_mul_of_pos_left _ C.earlyPos
  linarith only [C.shifted_bound hv]

theorem fixed_charge (hs : C.row = 6) :
    C.excess * (C.h-C.τ) * (C.m-C.τ) < max 0 (C.τ+C.m-C.x-C.y) := by
  obtain ⟨L,hv,hu⟩ := C.real_live hs
  have ht := C.initial_cost (hs := hs) (L := L) hv hu
  rcases lt_or_ge C.excess 0 with hn|hn
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (sub_pos.mpr C.τh'))
      (sub_pos.mpr C.τm')) (le_max_left _ _)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_of_mul_lt_mul_left _ C.earlyPos.le
  refine lt_of_le_of_lt ?_ ht
  have he := mul_le_mul_of_nonneg_left (C.radius_cancel (hs := hs) (L := L) hu).le hn
  convert he using 1
  ac_rfl

end
end SPR.N9.Pole44.Chart
