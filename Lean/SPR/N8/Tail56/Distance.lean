import SPR.N8.Tail56.Across

/-!
# The unscaled first-to-fifth contact bound
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem across (hm : 0 < B.H.eval B.m) :
    (B.m - B.y) / (B.m - B.v) <
      (B.y - B.τ) * ((I.β - B.τ) / ((B.u - B.τ) * (B.v - B.τ))) := by
  let f := fun t => B.H.eval t+I.ω*(t-I.β)*B.V t
  have hg : I.ω*(B.m-I.β)*B.V B.m < f B.m := lt_add_of_pos_left _ hm
  have ht : -f B.τ < I.ω*(I.β-B.τ)*B.V B.τ := by
    unfold f
    linarith only [B.hτ]
  have h₁ := sub_pos.mpr B.τu
  have h₂ := sub_pos.mpr B.τv
  have h₃ := sub_pos.mpr B.τx
  have h₄ := sub_pos.mpr (um (B := B))
  have h₅ := sub_pos.mpr B.vm
  have h₆ := sub_pos.mpr B.xm
  have hl := mul_lt_mul_of_pos_right hg (mul_pos (mul_pos h₁ h₂) h₃)
  have hr := mul_lt_mul_of_pos_right ht (mul_pos (mul_pos h₄ h₅) h₆)
  have hv := (hl.trans (cross I.rise B.τu B.ym)).trans hr
  have he : (B.m-I.β)*(B.m-B.y)*((B.u-B.τ)*(B.v-B.τ)) <
      (I.β-B.τ)*(B.y-B.τ)*((B.m-B.u)*(B.m-B.v)) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos I.wp h₆) h₃).le
    unfold Layout.V at hv
    linear_combination hv
  rw [← mul_div_assoc,div_lt_div_iff₀ h₅ (mul_pos h₁ h₂)]
  apply lt_of_mul_lt_mul_left _ h₄.le
  linarith only [he,mul_pos (mul_pos (sub_pos.mpr I.bu) (sub_pos.mpr B.ym))
    (mul_pos h₁ h₂)]

end
end SPR.N8.Tail56
