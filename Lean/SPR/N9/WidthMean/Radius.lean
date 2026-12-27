import SPR.N9.RootMean.Pair
import SPR.N9.Width115.Axis

/-!
# The first two true roots bound the geometric mean of the last pair

The product inequality at the early roots factors after using the
arithmetic-geometric mean inequality twice. It is affine in the late mean.
-/
namespace SPR.N9.Width115.Axis
noncomputable section
open RootMean Real
variable (A : Axis)

def unitRoot := pair (A.ρ - A.α) (A.π - A.α)

def lateMean (t : ℝ) := pair (A.γ - t) (A.δ - t)

theorem unit_sq : A.unitRoot ^ 2 = A.prod :=
  pair_sq (sub_pos.mpr A.ar).le (sub_pos.mpr (A.ar.trans A.rp)).le

theorem unit_pos : 0 < A.unitRoot := sqrt_pos.mpr A.prod_pos

theorem late_square {t : ℝ} (ht : t ≤ A.i) :
    A.lateMean t ^ 2 = (A.γ - t) * (A.δ - t) :=
  pair_sq (sub_nonneg.mpr (ht.trans A.ig.le)) (sub_nonneg.mpr (ht.trans A.id'.le))

theorem late_shift {t : ℝ} (ht : t ≤ A.i) :
    A.lateMean A.i + (A.i - t) ≤ A.lateMean t :=
  expand (sub_pos.mpr A.ig).le (sub_pos.mpr A.id').le (sub_nonneg.mpr ht)
    (by rw [sub_add_sub_cancel]) (by rw [sub_add_sub_cancel])

theorem cost_factor :
    2 * A.prod ≤ A.gap * (A.lateMean A.i - A.unitRoot) := by
  have hw := sub_nonneg.mpr (A.width.mono A.ap.le A.ai.le)
  rw [A.first_diff] at hw
  have he := sub_nonneg.mp (nonneg_of_mul_nonneg_right hw (mul_pos A.gp (sub_pos.mpr A.ai)))
  have hh : 2 * A.lateMean A.i ≤ A.γ - A.i + (A.δ - A.i) :=
    pair_bound (sub_pos.mpr A.ig).le (sub_pos.mpr A.id').le
  have hl : 2 * A.unitRoot ≤ A.ρ - A.α + (A.π - A.α) :=
    pair_bound (sub_pos.mpr A.ar).le (sub_pos.mpr (A.ar.trans A.rp)).le
  have hb : 2 * A.lateMean A.i + 2 * A.unitRoot + A.gap ≤ A.γ + A.δ - A.α - A.i := by
    unfold gap
    linarith only [hh,hl]
  have hx := (mul_le_mul_of_nonneg_left hb A.prod_pos.le).trans he
  rw [mul_assoc,← A.late_square le_rfl] at hx
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos
    (show 0 ≤ A.lateMean A.i from pair_nn _ _) A.unit_pos)
  linarith only [hx,congrArg (fun t => A.gap * t) A.unit_sq]

/-- A sharper version retains the actual i and the actual width gap. -/
theorem measured_mean {t : ℝ} (ht : t ≤ A.i) :
    A.i - t + A.unitRoot + 2 * A.prod / A.gap ≤ A.lateMean t := by
  have he := (div_le_iff₀ A.gap_pos).mpr
    (A.cost_factor.trans_eq (mul_comm A.gap _))
  linarith only [he,A.late_shift ht]

theorem fixed_mean {t : ℝ} (ht : t ≤ A.i) :
    A.ρ + A.π - A.α - t + (1 + 2 * √2) * A.unitRoot ≤ A.lateMean t := by
  have hs := sq_nonneg (A.gap - √2 * A.unitRoot)
  rw [sub_sq,mul_pow,A.unit_sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hs
  have hh : 2 * √2 * A.unitRoot ≤ A.gap + 2 * A.prod / A.gap := by
    rw [← sub_le_iff_le_add',le_div_iff₀ A.gap_pos]
    linarith only [hs]
  have hu := A.measured_mean ht
  unfold gap at hh hu
  linarith only [hh,hu]

end
end SPR.N9.Width115.Axis
