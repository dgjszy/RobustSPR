import SPR.N9.Bend.FirstPair

/-!
# The full first-pair cost in descending distances
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


def gap (x : ℝ) := |L.Y L.b - L.Y x|
theorem bp : 0 < L.b := L.right.pos
theorem yb : 0 < L.Y L.b := div_pos (sub_pos.mpr L.aA) (sub_pos.mpr L.ab)

theorem gap_eq {x : ℝ} (ha : L.a ≠ x) (hb : L.b ≠ x) :
    L.gap x = L.Y L.b * Real.exp (L.earlyRate x) := by
  have h : L.Y L.b - L.Y x = L.Y L.b * ((L.b - x) / (L.a - x)) := by
    have ha' := sub_ne_zero.mpr ha
    have hx := sub_ne_zero.mpr ha.symm
    have hp := sub_pos.mpr L.ab
    unfold Y
    field_simp
    ring
  rw [gap,h,abs_mul,abs_of_pos L.yb,abs_div,earlyRate,step,changeLog,
    Real.exp_sub,← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hb)),
    ← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr ha))]

/-- Cross multiplication avoids any cancellation if two unrelated roots coincide. -/
def firstTest : Prop :=
  L.Y L.b * L.gap L.r * L.gap L.s * L.gap L.h ^ 2 * L.gap L.ρ * L.gap L.π <
  L.gap 0 * L.gap L.c * L.gap L.d * L.gap L.Z ^ 2 * L.gap L.η * L.gap L.B

theorem full_cost : L.firstTest := by
  have h := Real.exp_lt_exp.mpr L.early_bill
  simp only [two_mul,Real.exp_add] at h
  have he := mul_lt_mul_of_pos_left h (pow_pos L.yb 7)
  rw [firstTest,L.gap_eq L.ra.ne' (L.ra.trans L.ab).ne',
    L.gap_eq (L.ab.trans L.bs).ne L.bs.ne,L.gap_eq (L.ab.trans L.bh).ne L.bh.ne,
    L.gap_eq L.aρ.ne L.ρb.ne',L.gap_eq (L.ab.trans L.bπ).ne L.bπ.ne,
    L.gap_eq L.ap.ne' L.bp.ne',L.gap_eq L.ac.ne L.bc.ne,
    L.gap_eq (L.ab.trans L.bd).ne L.bd.ne,L.gap_eq (L.ab.trans L.bZ).ne L.bZ.ne,
    L.gap_eq L.aη.ne L.ηb.ne',L.gap_eq (L.ab.trans L.bB).ne L.bB.ne]
  linarith only [he]

theorem cheap_cost :
    L.Y L.b * L.gap L.s * L.gap L.h ^ 2 * L.gap L.π <
    L.gap L.c * L.gap L.d * L.gap L.Z ^ 2 * L.gap L.B := by
  have h := Real.exp_lt_exp.mpr L.cheap_bill
  simp only [two_mul,Real.exp_add] at h
  have he := mul_lt_mul_of_pos_left h (pow_pos L.yb 5)
  rw [L.gap_eq (L.ab.trans L.bs).ne L.bs.ne,L.gap_eq (L.ab.trans L.bh).ne L.bh.ne,
    L.gap_eq (L.ab.trans L.bπ).ne L.bπ.ne,L.gap_eq L.ac.ne L.bc.ne,
    L.gap_eq (L.ab.trans L.bd).ne L.bd.ne,L.gap_eq (L.ab.trans L.bZ).ne L.bZ.ne,
    L.gap_eq (L.ab.trans L.bB).ne L.bB.ne]
  linarith only [he]

end Fan

end
end SPR.N9.Bend

