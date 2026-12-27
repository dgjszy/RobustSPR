import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-!
# Distances from a point on the circle with diameter [c,d]

The only complex test uses the point with homogeneous coordinate ib.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

structure Round (c d s b : ℝ) (t : ℂ) : Prop where
  law : ∀ x : ℝ, (b^2+s^2)*‖(x:ℂ)-t‖^2 = (x-d)^2*b^2+(x-c)^2*s^2

theorem round_exists (c d s b : ℝ) (hs : 0 < s) : ∃ t, Round c d s b t := by
  let z : ℂ := s + b*Complex.I
  have hz : z ≠ 0 := by
    intro he
    have hx := congrArg Complex.re he
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.zero_re] at hx
    exact hs.ne' hx
  let t : ℂ := (s*c + b*d*Complex.I)/z
  refine ⟨t,⟨?_⟩⟩
  intro x
  have he : z*((x:ℂ)-t) = (x-c)*s+(x-d)*b*Complex.I := by
    unfold t
    rw [mul_sub,mul_div_cancel₀ _ hz]
    unfold z
    ring
  have hv (u v : ℝ) : ‖(u:ℂ)+v*Complex.I‖^2 = u^2+v^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  rw [add_comm (b^2) (s^2),← hv s b,← mul_pow,← norm_mul]
  change ‖z*((x:ℂ)-t)‖^2 = _
  rw [he,← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,hv]
  ring

end
end SPR.N8.Vertical
