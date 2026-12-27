import SPR.N9.FifthGain.First

/-!
# An obstruction using the distance between the first two true odd roots

The increasing comparison is tested at the actual first and fifth rows.
A rise there forces a rise from the fourth to the fifth. In that case
the first and fourth prices lie on opposite sides of the weak pole.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

/-- Equivalent to ψ(a) ≤ ψ(f), allowing a = 0 and equality of the prices. -/
def lifted := (l M - a M) * (l M - f M) ≤ highResidue M

theorem av : a M < v M := (ar M).trans ((rc M).trans (cv M))
theorem al : a M < l M := (av M).trans ((vf M).trans (fl M))

theorem lifted_iff : lifted M ↔ ψ M (a M) ≤ ψ M (f M) := by
  have hv := sub_pos.mpr (al M)
  have hf := sub_pos.mpr (fl M)
  have hx := (av M).trans (vf M)
  have ha : ψ M (f M) - ψ M (a M) =
      (f M - a M) * (highResidue M / ((l M - a M) * (l M - f M)) - 1) := by
    rw [ψ_eval M (al M),ψ_eval M (fl M)]
    field_simp
    ring
  rw [← sub_nonneg (a := ψ M (f M)),ha,mul_nonneg_iff_of_pos_left (sub_pos.mpr hx),
    sub_nonneg,one_le_div (mul_pos hv hf)]
  rfl

theorem implies_rise (h : lifted M) : rise M :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left (av M).le _)
    (sub_pos.mpr (fl M)).le).trans h

theorem first_lock (h : lifted M) :
    (c M - a M) * (η M - a M) < (r M - a M) * (s M - a M) := by
  have ht := (rising M (implies_rise M h)).1
  have hp := (lifted_iff M).mp h
  have hq : ψ M (a M) < signal M (f M) :=
    hp.trans_lt (lt_mul_of_one_lt_left (ψ_pos M (fl M)) ht)
  have hd := mul_pos (sub_pos.mpr ((ab M).trans (bc M)))
    (sub_pos.mpr ((ab M).trans ((bR M).trans (Rη M))))
  apply lt_of_mul_lt_mul_right _ (ψ_pos M (al M)).le
  rw [mul_comm _ (ψ M (a M))]
  exact (mul_lt_mul_of_pos_right hq hd).trans (first_fifth M)

theorem fourth_lock (ht : rise M) :
    (v M - c M) * (v M - e M) < (v M - r M) * (v M - s M) := by
  have h₁ := (rising M ht).1.trans (rising M ht).2
  rwa [G,one_lt_div (mul_pos (sub_pos.mpr (cv M)) (sub_pos.mpr (ev M)))] at h₁

/-- The same residue appears on the two sides of the weak pole. -/
theorem odd_gap (h : lifted M) :
    lowResidue M * (v M - a M) <
      (e M - η M) * (c M - a M) * (v M - c M) := by
  have hc := sub_pos.mpr ((ab M).trans (bc M))
  unfold lowResidue
  linarith only [mul_lt_mul_of_pos_right (first_lock M h) (sub_pos.mpr (cv M)),
    mul_lt_mul_of_pos_right (fourth_lock M (implies_rise M h)) hc]

end SPR.N9.FifthGain
end
