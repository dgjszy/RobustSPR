import SPR.N9.Bend.FirstCost

/-!
# The weak first gap measured in the same descending chart
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem first_steps : L.earlyRate L.s + L.earlyRate L.π < L.earlyRate L.c := by
  have h := step_right L.ab L.bd (L.df.trans (L.fg.trans L.gh))
  have k := step_right L.ab L.bB (L.Bg.trans L.gh)
  linarith only [h,k,L.cheap_bill,step_neg L.ab L.bZ]

theorem rising_Y {x : ℝ} (h : L.a < x) : 0 < L.Y x :=
  div_pos (sub_pos.mpr L.aA) (sub_pos.mpr h)

theorem upper_gap {x : ℝ} (h : L.b < x) : L.gap x = L.Y L.b - L.Y x :=
  abs_of_pos (sub_pos.mpr (L.descending L.ab h))

theorem short_product :
    (L.Y L.b - L.Y L.s) * (L.Y L.b - L.Y L.π) < L.Y L.b * (L.Y L.b - L.Y L.c) := by
  have h := Real.exp_lt_exp.mpr L.first_steps
  rw [Real.exp_add] at h
  rw [← L.upper_gap L.bs,← L.upper_gap L.bπ,← L.upper_gap L.bc,
    L.gap_eq (L.ab.trans L.bs).ne L.bs.ne,L.gap_eq (L.ab.trans L.bπ).ne L.bπ.ne,
    L.gap_eq L.ac.ne L.bc.ne]
  linarith only [mul_lt_mul_of_pos_left h (pow_pos L.yb 2)]

/-- Second inequality of (1536), in product form. -/
theorem first_root :
    (L.cut.C - L.cut.X) * L.cut.E < L.Y L.s * (L.cut.E - L.cut.X) := by
  have he := L.descending L.aη L.ηb
  have hx := L.rising_Y L.aξ
  have hs := L.rising_Y (L.ab.trans L.bs)
  have hu := mul_pos (sub_pos.mpr (L.descending L.ab L.bs))
    (sub_pos.mpr (L.descending L.aξ L.ξπ))
  have hp : (L.Y L.c - L.Y L.ξ) * L.Y L.b < L.Y L.s * (L.Y L.b - L.Y L.ξ) := by
    linarith only [L.short_product,hu]
  change (L.Y L.c - L.Y L.ξ) * L.Y L.η < L.Y L.s * (L.Y L.η - L.Y L.ξ)
  apply lt_of_mul_lt_mul_right _ L.yb.le
  linarith only [mul_lt_mul_of_pos_right hp (L.rising_Y L.aη),
    mul_pos (mul_pos hs hx) (sub_pos.mpr he)]

end Fan

end
end SPR.N9.Bend

