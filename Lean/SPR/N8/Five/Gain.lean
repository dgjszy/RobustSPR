import SPR.N8.Five.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A two-point inequality closed under multiplication
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- Compare two positive readings and their derivatives. Only the right
derivative needs a sign, so products do not require a maximum operator. -/
def Gain (m p χ k : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < f m ∧ f m ≤ f p ∧ ∃ a b, HasDerivAt f a m ∧ HasDerivAt f b p ∧ 0 ≤ b ∧
    k * χ ^ 2 * a ≤ 2 * (f p - f m) + k * b

/-- Positive value and nonnegative derivative at the last position. -/
def Up (p : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < f p ∧ ∃ b, HasDerivAt f b p ∧ 0 ≤ b

variable {m p χ k : ℝ} {f g : ℝ → ℝ}

theorem Up.mul (h : Up p f) (i : Up p g) : Up p (fun t => f t * g t) := by
  obtain ⟨hf,a,ha,h₁⟩ := h
  obtain ⟨hg,b,hb,h₂⟩ := i
  exact ⟨mul_pos hf hg,_,ha.mul hb,by positivity⟩

theorem Gain.up (h : Gain m p χ k f) : Up p f := by
  obtain ⟨hf,hg,_,_,_,hb,h₁,_⟩ := h
  exact ⟨hf.trans_le hg,_,hb,h₁⟩

theorem Gain.mul (h : Gain m p χ k f) (i : Gain m p χ k g) (hk : 0 < k) :
    Gain m p χ k (fun t => f t * g t) := by
  obtain ⟨hf,hg,a,b,ha,hb,h₁,he⟩ := h
  obtain ⟨hu,hv,c,d,hc,hd,h₂,hi⟩ := i
  have hf' := hf.trans_le hg
  have hu' := hu.trans_le hv
  refine ⟨mul_pos hf hu,mul_le_mul hg hv hu.le hf'.le,_,_,ha.mul hc,hb.mul hd,
    by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right he hu.le,mul_le_mul_of_nonneg_right hi hf.le,
    mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg hk.le h₁) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg hk.le h₂) (sub_nonneg.mpr hg)]

theorem Gain.sq (h : Gain m p χ k f) (hk : 0 < k) :
    Gain m p χ k (fun t => f t ^ 2) := by
  simpa only [pow_two] using h.mul h hk

theorem Up.sq (h : Up p f) : Up p (fun t => f t ^ 2) := by
  simpa only [pow_two] using h.mul h

end
end SPR.N8.Five
