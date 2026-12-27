import SPR.N9.TwoPrices.Band

/-!
# One budget bounds seven simultaneous errors
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

theorem upper :
    left C.s C.v ≤ radius C + 4/5*(A₀ C-Z C) + 3/2*(B₀ C-B C) := by
  have hc := concentrated (source C).good (first C) (last C)
  change left C.s C.v ^ 2 ≤ 2*(A₀ C)^2 + 2*(B₀ C)^2 +
    (P₀ C)^2 + 2*(Q₀ C)^2 + 3*(Z C)^2 at hc
  apply tight (z := Z C) (b := B C) (p := P C) (q := Q C)
    (show 0 ≤ radius C from Real.sqrt_nonneg _) _ (Za C).le (Bb C).le (lt_left (ab C) (bv C)).le
    (show 0 < P₀ C from right_pos (vp C)) (pP C).le
    (show 0 < Q₀ C from right_pos (vq C)) (qQ C).le
    hc
  rw [radius,Real.sq_sqrt (by positivity)]

theorem Ar : left C.r C.v < A₀ C := lt_left C.ra (av C)

def spend :=
  (A₀ C-Z C)/5 + (B₀ C-B C)/2 + (A₀ C-left C.r C.v) +
  (H₀ C-H C) + 2*(P C-P₀ C) + 2*(Q C-Q₀ C) + right C.l C.v

/-- Every listed increment is strictly positive. -/
theorem allowance : spend C ≤ budget C := by
  have h := last C
  change left C.s C.v = 2*A₀ C-left C.r C.v+2*B₀ C+
    H₀ C-2*P₀ C+right C.l C.v-2*Q₀ C-W C at h
  unfold spend budget
  linarith only [h,upper C]

theorem budget_pos : 0 < budget C := by
  have h₁ := sub_pos.mpr (Za C)
  have h₂ := sub_pos.mpr (Bb C)
  have h₃ := sub_pos.mpr (Ar C)
  have h₄ := sub_pos.mpr (Hh C)
  have h₅ := sub_pos.mpr (pP C)
  have h₆ := sub_pos.mpr (qQ C)
  have h₇ := right_pos ((vq C).trans C.ql)
  apply lt_of_lt_of_le _ (allowance C)
  unfold spend
  positivity

end Band

end
end SPR.N9.TwoPrices
