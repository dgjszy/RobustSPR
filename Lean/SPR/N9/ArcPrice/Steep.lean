import SPR.N9.ArcPrice.Cost

/-!
# Keep the two early roots separate in the terminal derivative
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section
open ArcPrice
variable (R : Roots) {q A W r U : ℝ}

theorem precise (hj : R.j < q) (hv : W ≤ 4 / q) (hg : R.Station q A W) (ha : 0 ≤ A) :
    ((q - R.j) - (R.j - R.m)) / ((q - R.j) + (R.j - R.m)) - 2 * (q - R.j) / q <
      (q - R.j) * (1 / (q - R.c) - 1 / (q - R.b)) +
        (q - R.j) * (1 / (q - R.d) - 1 / (q - R.b)) := by
  have hm := R.mj.trans hj
  have hb := R.bc.trans (R.cs.trans (R.sm.trans hm))
  have h₁ := left R.pa (R.ab.trans hb)
  have hl : 2 / (q - R.m) - 1 / (q - R.j) - 2 / q <
      1 / (q - R.c) - 1 / (q - R.b) + (1 / (q - R.d) - 1 / (q - R.b)) := by
    unfold Station invAt at hg
    unfold invAt at h₁
    simp only [sub_zero, div_eq_mul_inv] at h₁ hg hv ⊢
    linarith only [h₁, hg, hv, ha]
  have he := mul_lt_mul_of_pos_left hl (sub_pos.mpr hj)
  rw [mul_add] at he
  refine lt_of_eq_of_lt ?_ he
  rw [sub_add_sub_cancel]
  have h₂ := sub_pos.mpr hj
  have h₃ := sub_pos.mpr hm
  have h₀ := R.ps.trans (R.sm.trans hm)
  field_simp
  ring

def short (r U : ℝ) : Prop :=
  fee (R.j - R.b) (R.j - R.c) + fee (R.j - R.b) (R.j - R.d) ≤
    (r - (R.j - R.m)) / (r + (R.j - R.m)) - 2 * U / (U + R.j)

/-- An increasing last slope would violate the prescribed interval. -/
theorem down (hj : R.j < q) (hv : W ≤ 4 / q) (hg : R.Station q A W)
    (hr : 0 < r) (hy : r < q - R.j) (hu : q - R.j < U) (he : R.short r U) :
    A < 0 := by
  by_contra! hn
  have h₁ := R.precise hj hv hg hn
  have h₂ := later hr (sub_pos.mpr R.mj) (R.ps.trans (R.sm.trans R.mj)) hy hu
  rw [sub_add_cancel] at h₂
  have hc := early (sub_pos.mpr (R.cs.trans (R.sm.trans R.mj)))
    (sub_lt_sub_left R.bc R.j) (sub_pos.mpr hj)
  have hd := early (sub_pos.mpr (R.dm.trans R.mj))
    (sub_lt_sub_left (R.bc.trans (R.cs.trans R.sd)) R.j) (sub_pos.mpr hj)
  simp only [sub_add_sub_cancel] at hc hd
  exact (h₂.trans h₁).not_ge ((add_le_add hc hd).trans he)

end
end SPR.N9.TerminalGap.Roots
