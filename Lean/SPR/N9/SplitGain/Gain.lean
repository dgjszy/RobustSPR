import SPR.N9.Normal.Chords
import SPR.N9.Normal.Reverse
import SPR.N9.Units.Pin

/-!
# Choosing one real orientation from the two central readings
-/

namespace SPR.N9.SplitGain

noncomputable section

open Bands Ratio Normal

/-- Logarithm of the low-root gain between the two 4's. -/
def gain (D : Data) (f g : ℝ) :=
  step f g (D.w 1) + step f g (D.w 3) + step f g (D.z false false 0) +
    step f g (D.z false false 1) -
    (step f g 0 + step f g (D.w 2) + step f g (D.w 4) + step f g (D.z true false 0))

variable {D : Data} {f g x : ℝ}

theorem reverse_step (hf : 0 < f) (hg : 0 < g) (hfg : f < g) {x : ℝ} (hx : g < x) :
    step g⁻¹ f⁻¹ x⁻¹ = step f g 0 - step f g x := by
  have he (t y : ℝ) (ht : 0 < t) (hy : t < y) :
      Real.log (t⁻¹ - y⁻¹) = Real.log (t - y) - Real.log t - Real.log y := by
    have hp := ht.trans hy
    rw [show t⁻¹ - y⁻¹ = -(t - y) / t / y by field_simp; ring,
      Real.log_div (div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hy.ne)) ht.ne') hp.ne',
      Real.log_div (neg_ne_zero.mpr (sub_ne_zero.mpr hy.ne)) ht.ne',Real.log_neg_eq_log]
  simp only [step,changeLog,sub_zero]
  rw [he f x hf (lt_trans hfg hx),he g x hg hx]
  ring

theorem reverse_gain (a : Pin D 4 false) (b : Pin D 4 true) :
    gain D.flip b.t⁻¹ a.t⁻¹ =
      step a.t b.t (D.w 7) + step a.t b.t (D.w 5) + step a.t b.t (D.z false false 3) -
      (step a.t b.t (D.w 8) + step a.t b.t (D.w 6) + step a.t b.t (D.z true false 3) +
        step a.t b.t (D.z true false 2)) := by
  have h₁ := a.before true false 1 (by decide) (by decide)
  have h₂ := b.after true false 1 (by decide) (by decide)
  have hr {x : ℝ} (hx : b.t < x) := reverse_step a.pos b.pos (h₁.trans h₂) hx
  have hz : step b.t⁻¹ a.t⁻¹ 0 = step a.t b.t 0 := by
    simp only [step,changeLog,sub_zero,Real.log_inv]
    ring
  change step b.t⁻¹ a.t⁻¹ (D.w 8)⁻¹ + step b.t⁻¹ a.t⁻¹ (D.w 6)⁻¹ + 
    step b.t⁻¹ a.t⁻¹ (D.z true false 3)⁻¹ + step b.t⁻¹ a.t⁻¹ (D.z true false 2)⁻¹ - 
    (step b.t⁻¹ a.t⁻¹ 0 + step b.t⁻¹ a.t⁻¹ (D.w 7)⁻¹ + step b.t⁻¹ a.t⁻¹ (D.w 5)⁻¹ + 
      step b.t⁻¹ a.t⁻¹ (D.z false false 3)⁻¹) = _
  rw [hz,hr (b.right 8 (by decide) (by decide)),hr (b.right 6 (by decide) (by decide)),
    hr (b.before true false 3 (by decide) (by decide)),
    hr (b.before true false 2 (by decide) (by decide)),hr (b.right 7 (by decide) (by decide)),
    hr (b.right 5 (by decide) (by decide)),hr (b.before false false 3 (by decide) (by decide))]
  ring

/-- Both gains refer to the same lower corner at the same two marks. -/
theorem allocate (h : D.Valid) (a : Pin D 4 false) (b : Pin D 4 true) :
    0 < gain D a.t b.t + gain D.flip b.t⁻¹ a.t⁻¹ := by
  have he := a.balance b h false false (by decide) (by decide)
  rw [a.weak_growth b h false,a.weak_growth b h true,
    a.edge_growth b h false false (by decide),a.edge_growth b h true false (by decide)] at he
  rw [reverse_gain a b,gain]
  have h₁ := a.before true false 1 (by decide) (by decide)
  have h₂ := h.bands true false false false 1 2 (by decide)
  have h₃ := b.after false false 2 (by decide) (by decide)
  linarith! only [he,step_middle h₁ h₂ h₃]
end
end SPR.N9.SplitGain

