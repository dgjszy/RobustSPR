import SPR.N9.Pencil.Close

/-!
# The common high factors at the two lower-even contacts of 0123355678

All roots and positions are in the original chart. The two middle poles
change sign between the fourth and fifth rows. The other three ratios and
two linear factors decrease together on the entire interval.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split Bands Polynomial

variable (M : Face)

abbrev v := M.t 3
abbrev f := M.t 4

theorem vf : v M < f M := M.strict (by decide : (3 : Fin 10) < 4)
theorem vi : v M < (E M).i := (middle M).2.2
theorem ig : (E M).i < (H M).π := (tracks M).rise
theorem gf : (H M).π < f M := M.after 4 (tp M 4 (by decide)) true 1 (by decide)
theorem fl : f M < w M 4 := M.right 4 4 (by decide) (by decide)
theorem lk : w M 4 < (E M).k := (M.cBetween false 1).2 2 (by decide)
theorem gn : (H M).γ < (E M).n := M.bands true true false false 2 3 (by decide)
theorem lg : w M 4 < (H M).γ :=
  (lk M).trans ((E M).kg.trans ((tracks M).last.trans (H M).kg))
theorem sv : w M 3 < v M := M.left 3 3 (by decide) (by decide)
theorem cv : w M 2 < v M := M.left 3 2 (by decide) (by decide)
theorem ev : (H M).ρ < v M := ((tracks M).low.trans (middle M).1).trans (middle M).2.1

/-- The three decreasing ratios, with the two unpaired factors. -/
def tail (t : ℝ) :=
  ((w M 4 - t) / ((E M).k - t)) *
    (((H M).γ-t) / ((E M).n - t)) *
    ((w M 6 - t) / (w M 7 - t)) *
    ((H M).δ-t) * (w M 8 - t)

theorem ratio_step {u z a b : ℝ} (h : u < z) (ha : z < a) (hb : a < b) :
    0 < (a - z) / (b - z) ∧ (a - z) / (b - z) < (a - u) / (b - u) := by
  have hd := sub_pos.mpr (ha.trans hb)
  refine ⟨div_pos (sub_pos.mpr ha) hd,?_⟩
  rw [div_lt_div_iff₀ hd (sub_pos.mpr (h.trans (ha.trans hb)))]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hb)]

theorem chain {a b c d : ℝ} (h : 0 < a ∧ a < b) (g : 0 < c ∧ c < d) :
    0 < a * c ∧ a * c < b * d :=
  ⟨mul_pos h.1 g.1,mul_lt_mul h.2 g.2.le g.1 (h.1.trans h.2).le⟩

theorem decreasing : 0 < tail M (f M) ∧ tail M (f M) < tail M (v M) := by
  have h := vf M
  have h₁ := ratio_step h (fl M) (lk M)
  have h₂ := ratio_step h ((fl M).trans (lg M)) (gn M)
  have h₃ := ratio_step h (M.right 4 6 (by decide) (by decide))
    (M.wm 6 7 (by decide) (by decide) (by decide))
  have h₄ : 0 < (H M).δ-f M ∧ (H M).δ-f M < (H M).δ-v M :=
    ⟨sub_pos.mpr ((fl M).trans ((lg M).trans (H M).gd)),sub_lt_sub_left h _⟩
  have h₅ : 0 < w M 8 - f M ∧ w M 8 - f M < w M 8 - v M :=
    ⟨sub_pos.mpr (M.right 4 8 (by decide) (by decide)),sub_lt_sub_left h _⟩
  exact chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅

/-- The low rational factor times the uncancelled fifth weak factor. -/
def value (t : ℝ) :=
  (t - w M 1) * (t - w M 3) * (w M 5 - t) / ((t - w M 2) * (t - (H M).ρ))

/-- The multiplier does not depend on the row. -/
def scale := po M / (pe M * (E M).κ)

theorem scale_pos : 0 < scale M :=
  div_pos (M.lead true) (mul_pos (M.lead false) (E M).κp)

end SPR.N9.Chord9.Free
end
