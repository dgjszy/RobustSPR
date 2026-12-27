import SPR.N8.Head11.Pole
import SPR.N8.Head11.Increment
import SPR.N8.Head11.Cubic
import SPR.N8.Head11.Early
import SPR.N8.Slope.Comparison

/-!
# Contradiction at the second central double zero
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open Five Slope Slope.Axis

variable {B : Data} (F : Axis B)

include F

theorem conflict (hp : B.τ * B.y < B.c ^ 2) (hm : B.L.m < 0)
    (hd : B.d < B.u + B.v) (he : B.L.val B.v * (B.y - B.v) < B.L.val B.u * (B.y - B.u)) :
    False := by
  have hv := changeL F he
  obtain ⟨hl,hs⟩ := riseL F hm hv
  have hh := tangent (mul_pos F.tp F.hp) (by linarith only [F.th]) F.Ch (pole F hp)
    (mul_pos F.kp F.hp) (mul_lt_mul_of_pos_right F.kx F.hp)
    (mul_lt_mul_of_pos_right F.xn F.hp) hv hl hs
  have h₁ : F.K-F.ν = 2*F.n+2*F.x-F.k-F.s+(F.t+F.C-2*F.A) := by
    have h := F.sum
    unfold M i b at h
    linarith only [h,F.delta_eq]
  have hc := mul_le_mul_of_nonneg_left (cubic F hd)
    (mul_pos (mul_pos F.th (sub_pos.mpr F.Ch)) (add_pos zero_lt_one (mul_pos F.kp F.hp))).le
  rw [h₁] at hc
  have hj := F.leftDiff
  unfold diff V R₀ T at hj
  unfold value at hh
  linarith only [hh,hc,hj]

end
end SPR.N8.Head11
