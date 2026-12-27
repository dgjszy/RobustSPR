import SPR.N9.EarlyCharge.Across
import SPR.N9.EarlyCharge.Ratios
import SPR.N9.ResiduePair.Physical

/-!
# One outer share for all five physical readings

The first row supplies a lower bound on r / c. Substitution in the
fourth and fifth readings is joint, including when their saving is zero.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def price :=
  (l M - s M) * ResiduePair.saving (s M) (z M) (l M) (highResidue M) / ResiduePair.S M

def slope₁ := min 1 (bill M) * R M / s M
def slope₂ := bill M * R M / (s M + bill M * R M)
def slope := max (slope₁ M) (slope₂ M)

theorem price_nonneg : 0 ≤ price M :=
  div_nonneg (mul_nonneg (sub_pos.mpr ((sz M).trans (zl M))).le
    (le_max_left _ _)) (ResiduePair.charged M).le

theorem slope_bound : slope M * c M ≤ r M := by
  have hc := (R_pos M).trans (R_c M)
  have hr := RootFee.sp M
  rw [slope,max_mul_of_nonneg _ _ hc.le]
  apply max_le
  · rw [slope₁,div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [capped M]
  · have hp := add_pos hr (mul_pos (bill_pos M) (R_pos M))
    rw [slope₂,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [full M,sq_nonneg (r M)]

theorem slope_lt : slope M < 1 := by
  apply lt_of_mul_lt_mul_right _ ((R_pos M).trans (R_c M)).le
  rw [one_mul]
  exact (slope_bound M).trans_lt (rc M)

def root (w : ℝ) := R M + (P M - R M) * w

theorem major {w : ℝ} (hw : U M ≤ w) : c M ≤ root M w := by
  unfold root
  linarith only [position M,mul_le_mul_of_nonneg_left hw (sub_pos.mpr (E M).rs).le]

theorem less {w : ℝ} (hw : w ≤ 1) : root M w < z M := by
  unfold root
  linarith only [Pz M,mul_le_mul_of_nonneg_left hw (sub_pos.mpr (E M).rs).le]

def limit (w : ℝ) :=
  let p := root M w
  let d := slope M * p
  price M + ((p - d) * price M + (p - d) / (l M - d) * (l M - e M)) / (z M - p)

theorem pair {w : ℝ} (hu : U M ≤ w) (hw : w ≤ 1) :
    (s M - e M) / (z M - s M) < limit M w := by
  have ht := reading (rc M) (RiseData.cs M) (sz M) (zl M) (ResiduePair.charged M)
    (H := ResiduePair.saving (s M) (z M) (l M) (highResidue M)) (ResiduePair.bound M)
  exact ht.trans_le (add_le_add_right (advance_ratio (rc M) (RootFee.ze M) (zl M)
    (major M hu) (less M hw) (price_nonneg M) (slope_lt M) (slope_bound M)
    ((R_pos M).trans (R_c M))) _)

/-- The first five constraints tested at a common upper bound of the root share. -/
theorem both {w : ℝ} (hu : U M ≤ w) (hw : w ≤ 1) :
    0 < residual M w ∧ (s M - e M) / (z M - s M) < limit M w :=
  ⟨test M hu hw,pair M hu hw⟩

end SPR.N9.EarlyCharge
end
