import SPR.N9.TerminalGap.Fine

/-!
# Eliminate the earlier terminal point in the nonnegative-rate branch
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {p q j a m s : ℝ}

theorem scale (hp : j < p) (hpq : p < q) (ha : a < j) :
    (p-j) / (q-j) * charge p q a ≤ charge q q a := by
  have h₁ := sub_pos.mpr (ha.trans hp)
  have h₂ := sub_pos.mpr (ha.trans (hp.trans hpq))
  have h₃ := sub_pos.mpr (hp.trans hpq)
  unfold charge
  field_simp
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hpq)]

theorem at_last (hp : j < p) (hpq : p < q) (ha : a < j) (hm : m < j) (hs : s < j)
    (h : charge p q j < 2 * charge p q m + 5 * charge p q a + charge p q s) :
    charge q q j < 2 * charge q q m + 5 * charge q q a + charge q q s := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr (hp.trans hpq)
  have e : (p-j)/(q-j)*charge p q j = charge q q j := by
    unfold charge
    field_simp
  have g := mul_lt_mul_of_pos_left h (div_pos h₁ h₂)
  rw [e] at g
  linarith only [g,scale hp hpq ha,scale hp hpq hm,scale hp hpq hs]

end
end SPR.N9.TerminalGap
