import SPR.N9.TerminalGap.Restricted

/-!
# Terminal decline from the exact price, curvature and position tests
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section

variable (R : Roots) {q A V : ℝ}

/-- No unknown trial location other than the actual final pin remains. -/
theorem decline (hj : R.j < q) (hv : V ≤ 4 / q) (hg : R.Station q A V)
    (ha : 0 ≤ A)
    (hw : 5 * (R.j - R.b) ≤ 8 * (R.j - R.d)) (hl : 9 * (R.j - R.m) ≤ R.j - R.d)
    (hu : 4 * (R.j - R.d) ≤ R.j) (hn : (q - R.j) ^ 2 ≤ R.j * (R.j - R.d))
    (hr : charge q q R.j < 2 * charge q q R.m + 5 * charge q q R.a + charge q q R.s) :
    False := by
  have hd := sub_pos.mpr (R.dm.trans R.mj)
  have hb := sub_pos.mpr (R.bc.trans (R.cs.trans (R.sm.trans R.mj)))
  have hy := sub_pos.mpr hj
  have ht := lower_radius hy
    (sub_le_sub_left (R.ab.trans (R.bc.trans (R.cs.trans R.sd))).le R.j)
    (sub_le_sub_left R.sd.le R.j) hl
  simp only [sub_add_sub_cancel] at ht
  have he := shape hd hy (sub_pos.mpr R.mj) hb hw hu hn hl (ht hr)
  simp only [sub_add_sub_cancel,sub_add_cancel] at he
  have hc := R.steep hj hv hg ha
  rw [sub_add_sub_cancel] at hc
  exact (not_lt.mpr he) hc

end
end SPR.N9.TerminalGap.Roots
