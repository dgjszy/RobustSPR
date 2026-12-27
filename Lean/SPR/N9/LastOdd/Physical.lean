import SPR.N9.LastOdd.Measure

/-!
# Comparing width readings on opposite sides of the sixth weak root
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift Terminal Terminal.Frame FourValues
variable (M : Layout)

/-- The last lower odd root is beyond the penultimate mark. Test the
upper value against the very same width read at the fifth pin. -/
theorem late_odd {rev : Bool} (hm : MonicChart M.D rev) {t : ℝ}
    (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    LastOdd.late M.low.t M.five.t (M.D.w 6) M.six.t t * M.oddReading <
      M.highFee rev t := by
  obtain ⟨_, _, ha, he, hv, hx, hk, hn, h₁, h₂, _⟩ := M.last_data
  have hh := M.ok.mono 6 7 (by decide) (by decide) (by decide)
  have hv' := hv.trans (hx.trans hk)
  have hw := M.ok.after false true 0 6 (by decide) (by decide) (by decide) (by decide)
  have hw' := LastOdd.after_h (M.ok.top false true) (M.ok.zpos false true 0) hw ha
    (he.trans hv') hx hk hn h₁ (h₂.trans_le ht)
  have h₀ := (hv'.trans hh).trans_le ht
  have hl := M.negative_lower h₀.le hp
  rw [M.ok.edge_eval false true] at hl
  rw [odd_reading, mul_left_comm, M.ok.edge_eval false true (M.D.w 6)]
  exact (mul_lt_mul_of_pos_left (hw'.trans hl) M.lop).trans_le
    (M.upper_fee hm (M.fourH.pos.trans h₀).le)

/-- The fifth pin gives the other compulsory width reading. Any upper
bound on the second root strictly to the left of this pin is sufficient. -/
theorem early_odd {b : ℝ} (hb : M.D.z false true 1 ≤ b) (hv : b < M.fourH.t) :
    LastOdd.early M.first.t b M.five.t (M.D.w 6) M.six.t M.fourH.t *
      M.oddReading < M.paid := by
  obtain ⟨ho, hz, _, _, hw, hx, hk, hn, h₁, h₂, h₃⟩ := M.last_data
  have hu := LastOdd.before_h (M.ok.top false true) ho hz hb hv hw hx hk hn h₁
  have hl := M.negative_lower le_rfl (hw.trans (hx.trans (hk.trans
    (hn.trans (h₁.trans (h₂.trans h₃)))))).le
  rw [M.ok.edge_eval false true] at hl
  rw [paid_identity, odd_reading, mul_left_comm, M.ok.edge_eval false true (M.D.w 6)]
  exact mul_lt_mul_of_pos_left (hu.trans hl) M.lop

theorem early_weak {q₀ : ℝ} (hx : M.x - M.z < q₀) (hq : q₀ ≤ M.q - M.z) :
    LastOdd.early M.first.t (M.weakCap q₀ + M.zero) M.five.t (M.D.w 6)
      M.six.t M.fourH.t * M.oddReading < M.paid := by
  have hh := (M.weak_bounds hx hq).2.2.2.1
  have hb : M.weakCap q₀ ≤ M.b := min_le_left ..
  have hv := M.bc.trans (M.strictCS.trans (M.su.trans (M.ui.trans (M.iK.trans M.Kv))))
  apply M.early_odd
  · unfold η at hh
    linarith only [hh]
  · have he := hb.trans_lt hv
    unfold v at he
    linarith only [he]

end
end SPR.N9.FreePin.Layout
