import SPR.N9.Roof.Cover
import SPR.N9.Roof.Budget

/-!
# Cancellation of the common slope factor
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem early : P.G * F.tangent (C.N * P.e) ≤ F.mass * F.debit := by
  have hs := F.sp
  have hh := F.hp
  have hf := F.fp
  have he := lt_min zero_lt_one P.ep
  have hg := P.gp
  have h₁ := mul_le_mul_of_nonneg_left p.cover
    (show 0 ≤ 2 * (F.s ^ 2 * F.A * F.B * F.f * F.h) ^ 2 * P.G by positivity)
  rw [p.last] at h₁
  have h₂ := p.charge le_rfl zero_le_one (show 0 < 0+F.s*1 by simpa using F.sp)
  simp only [mul_one,zero_add] at h₂
  have ht := mul_le_mul p.loss p.zbound.le (zero_lt_one.trans P.zp).le
    ((mul_pos F.OP (P.wp F)).le.trans p.loss)
  have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ F.h*F.s^6 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*F.s^4*min 1 P.e*(F.f*F.h)^2 by positivity)
  unfold Frame.debit Frame.tangent
  rw [← mul_assoc _ F.mass, mul_right_comm _ ((F.f*F.h)^2) F.mass,
      mul_assoc _ ((F.f*F.h)^2) (_/_),
      mul_div_cancel₀ _ (by positivity)]
  linarith only [h₁,h₂,h₃]
end View
end
end SPR.N9.Roof

