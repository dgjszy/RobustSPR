import SPR.N9.NewtonBound.Class
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Growth of bounded Newton expressions on the positive interval
-/
namespace SPR.N9.NewtonBound.Form
noncomputable section
open Set
variable {p x : ℝ} {r f : ℝ → ℝ} {n : ℕ}

theorem rate (h : Form p n r f) (hx : x ∈ Ioo 0 p) :
    ∃ d, HasDerivAt f d x ∧ d ≤ (n / x + r x) * f x := by
  have hp := hx.1
  induction h with
  | const c _ => exact ⟨_, hasDerivAt_const x c, by simp⟩
  | add _ _ i j =>
    obtain ⟨u, hu, h₁⟩ := i
    obtain ⟨v, hv, h₂⟩ := j
    exact ⟨_, hu.add hv, by rw [mul_add]; exact add_le_add h₁ h₂⟩
  | scale a ha _ i =>
    obtain ⟨u, hu, h₁⟩ := i
    exact ⟨_, hu.const_mul a, by linarith only [mul_le_mul_of_nonneg_left h₁ ha]⟩
  | @times n r f _ i =>
    obtain ⟨u, hu, h₁⟩ := i
    refine ⟨_, (hasDerivAt_id' x).mul hu, ?_⟩
    push_cast
    calc
      _ ≤ 1 * f x + x * ((n / x + r x) * f x) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hp.le)
      _ = _ := by field_simp; ring
  | @pole n r f b hb _ i =>
    obtain ⟨u, hu, h₁⟩ := i
    have hh := sub_pos.mpr (hx.2.trans_le hb)
    refine ⟨_, hu.div ((hasDerivAt_id' x).const_sub b) hh.ne', ?_⟩
    rw [div_le_iff₀ (pow_pos hh 2)]
    calc
      _ ≤ (n / x + r x) * f x * (b - x) - f x * -1 :=
        sub_le_sub (mul_le_mul_of_nonneg_right h₁ hh.le) le_rfl
      _ = _ := by field_simp; ring
  | relax h hs hf i =>
    obtain ⟨u, hu, h₁⟩ := i
    exact ⟨u, hu, h₁.trans (mul_le_mul_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hp.le) (hs x hx)) (hf.nn hx))⟩

theorem continuous (h : Form p n r f) : ContinuousOn f (Ioo 0 p) := by
  intro x hx
  obtain ⟨d, hd, _⟩ := h.rate hx
  exact hd.continuousAt.continuousWithinAt

end
end SPR.N9.NewtonBound.Form
