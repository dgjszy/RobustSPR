import SPR.N9.SixValues.Minors

/-!
# Actual amplitude ratios on either chart

Keep the two true endpoints at their original scales. The one ratio of weak
leading coefficients is common to every selected row. Coordinates here are
those of Shift.Data before translating by any true root.
-/
namespace SPR.N9.SixValues
noncomputable section
open Polynomial Shift

variable {D : Data} {r : ℕ} {up : Bool}

/-- Only three late weak roots occur in this observable. -/
def read (a : Pin D r up) : Point :=
  ⟨a.t, -((a.t-D.w 7)*(D.A false (choice false r)).eval a.t) /
    (((a.t-D.w 6)*(a.t-D.w 8))*(D.A true (choice true r)).eval a.t)⟩

theorem off (a : Pin D r up) {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 8) :
    a.t - D.w k ≠ 0 := by
  rcases lt_or_ge r k with h | h
  · exact (sub_neg.mpr (a.right k h hi)).ne
  · exact (sub_pos.mpr (a.left k lo h)).ne'

theorem denominator (h : D.Valid) (a : Pin D r up) :
    (a.t-D.w 6)*(a.t-D.w 8)*(D.A true (choice true r)).eval a.t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (off a (by decide) (by decide)) (off a (by decide) (by decide)))
    (a.ne h true _ rfl)

def frame (h : D.Valid) : Core :=
  ⟨D.w 2,D.w 3,D.w 4,D.w 5,
    h.mono 2 3 (by decide) (by decide) (by decide),
    h.mono 3 4 (by decide) (by decide) (by decide),
    h.mono 4 5 (by decide) (by decide) (by decide)⟩

def gain (D : Data) := (D.P true).coeff 4 / (D.P false).coeff 3

theorem gain_pos (h : D.Valid) (hp : 0 < (D.P false).coeff 3) :
    0 < gain D := div_pos h.lead hp

/-- No amplitude is fitted after selecting the rows. -/
theorem original (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (a : Pin D r up) : (frame h).Reads (gain D) (read a) := by
  constructor
  · exact mul_ne_zero (off a (k := 3) (by decide) (by decide))
      (off a (k := 5) (by decide) (by decide))
  have he := a.zero _ _ rfl rfl
  rw [Data.Q,eval_add,eval_mul,eval_mul,h.hi_eval] at he
  have hl : (D.P false).eval a.t = (D.P false).coeff 3 *
      ((a.t-D.w 3)*(a.t-D.w 5)*(a.t-D.w 7)) := by
    conv => lhs; rw [h.lo_factor]
    simp only [eval_mul,eval_C,eval_sub,eval_X]
  rw [hl] at he
  simp only [Core.P,Core.Q,read,frame,gain]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff (denominator h a) hp.ne']
  linear_combination -he

theorem prior (a : Pin D r up) {s : ℕ} {v : Bool} (b : Pin D s v)
    (hr : 1 ≤ r) (hs : s ≤ 7) (hlt : r < s) : (read a).t < (read b).t :=
  (a.right s hlt (by omega)).trans (b.left s (by omega) le_rfl)

theorem beforePole (h : D.Valid) (a : Pin D r up) (hr : r < 3) :
    0 < (frame h).Q (read a).t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr (a.right 3 hr (by decide)))
    (sub_neg.mpr (a.right 5 (by omega) (by decide)))

theorem betweenPoles (h : D.Valid) (a : Pin D r up) (hr : 3 ≤ r) (hs : r < 5) :
    (frame h).Q (read a).t < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr (a.left 3 (by decide) hr))
    (sub_neg.mpr (a.right 5 hs (by decide)))

theorem afterPole (h : D.Valid) (a : Pin D r up) (hr : 5 ≤ r) :
    0 < (frame h).Q (read a).t :=
  mul_pos (sub_pos.mpr (a.left 3 (by decide) (by omega)))
    (sub_pos.mpr (a.left 5 (by decide) hr))

end
end SPR.N9.SixValues
