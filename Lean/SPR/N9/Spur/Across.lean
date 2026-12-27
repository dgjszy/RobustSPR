import SPR.N9.Spur.Radius
import SPR.N8.Tail56.Across

/-!
# An inequality from the same lower cubic at the first and penultimate readings
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

variable (I) in
theorem across (hm : 0 < B.H.eval B.m) :
    (B.m - B.y) / (B.m - B.v) <
      (B.y - B.τ) * ((I.β - B.τ) / ((B.u - B.τ) * (B.v - B.τ))) := by
  let f := fun t => B.H.eval t + I.ω * (t - I.β) * B.V t
  have hg : I.ω * (B.m - I.β) * B.V B.m < f B.m := lt_add_of_pos_left _ hm
  have ht : -f B.τ < I.ω * (I.β - B.τ) * B.V B.τ := by
    unfold f
    linarith only [B.hτ]
  have h₁ := sub_pos.mpr B.τu
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr B.τx
  have h₄ := sub_pos.mpr (B.uv.trans B.vm)
  have h₅ := sub_pos.mpr B.vm
  have h₆ := sub_pos.mpr B.xm
  have hl := mul_lt_mul_of_pos_right hg (mul_pos (mul_pos h₁ h₂) h₃)
  have hr := mul_lt_mul_of_pos_right ht (mul_pos (mul_pos h₄ h₅) h₆)
  have hv := (hl.trans (Tail56.cross I.rise B.τu B.ym)).trans hr
  have he : (B.m - I.β) * (B.m - B.y) * ((B.u - B.τ) * (B.v - B.τ)) <
      (I.β - B.τ) * (B.y - B.τ) * ((B.m - B.u) * (B.m - B.v)) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos I.wp h₆) h₃).le
    unfold Layout.V at hv
    linear_combination hv
  rw [← mul_div_assoc,div_lt_div_iff₀ h₅ (mul_pos h₁ h₂)]
  apply lt_of_mul_lt_mul_left _ h₄.le
  linarith only [he,mul_pos (mul_pos (sub_pos.mpr I.bu) (sub_pos.mpr B.ym))
    (mul_pos h₁ h₂)]

theorem length : B.l - B.v < R.Y := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr I.vo).le
  rw [R.yEq]
  have h := mul_lt_mul_of_pos_right (sub_lt_sub_right R.ln B.v) (sub_pos.mpr I.vo)
  exact h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right R.ok _) (sub_pos.mpr R.vn).le
    |>.trans_eq (mul_comm _ _))

theorem length' (hm : B.m < B.j) :
    (B.m - B.v) * (B.l - B.v) < R.Y * (I.Ω - B.v) := by
  rw [R.yEq]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right (hm.trans R.jk) B.v)
    (sub_pos.mpr B.vl)).trans (mul_lt_mul_of_pos_left
      (sub_lt_sub_right R.ln B.v) (sub_pos.mpr R.vk))


end Coordinates
end
end SPR.N9.Spur

