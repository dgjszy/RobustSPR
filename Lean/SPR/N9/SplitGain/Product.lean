import SPR.N9.SplitGain.Combined
import SPR.N9.SplitGain.Rise

/-!
# The low-root product comparison without logarithmic integration
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


theorem J_rise : L.J L.u < L.J L.v :=
  ratio_rise L.su L.uv L.vd (cross_rise L.rc L.cs L.sv L.vd L.dk L.kh L.sp L.tilted)

def G (t : ℝ) := (t - L.c) * (t - L.ξ) / ((t - L.r) * (t - L.s))

theorem product_id {t : ℝ} (hp : 0 < t) (ht : t < L.d) :
    L.Y * L.G t = L.Y * L.Z t * (t - L.ξ) * (L.J t / t) := by
  have h₁ := sub_pos.mpr (ht.trans L.dk)
  have h₂ := sub_pos.mpr (ht.trans L.dh)
  have h₃ := sub_pos.mpr ht
  rw [G,Z,J,fraction,ψ]
  field_simp

theorem grow : L.G L.u < L.G L.v := by
  have hm : (L.u - L.α) / L.u < (L.v - L.α) / L.v := by
    rw [div_lt_div_iff₀ L.up L.vp]
    linarith only [mul_pos L.αp (sub_pos.mpr L.uv)]
  have hu := L.J_pos (L.uv.trans L.vd)
  have hv := L.J_pos L.vd
  apply lt_of_mul_lt_mul_left _ L.Y_pos.le
  rw [L.product_id L.up (L.uv.trans L.vd),L.product_id L.vp L.vd]
  apply lt_trans (mul_lt_mul_of_pos_right L.above (div_pos hu L.up))
  apply lt_trans _ (mul_lt_mul_of_pos_right L.below (div_pos hv L.vp))
  rw [← mul_div_assoc,← mul_div_assoc,mul_comm _ (L.J L.u),mul_comm _ (L.J L.v),
    mul_div_assoc,mul_div_assoc]
  exact mul_lt_mul L.J_rise hm.le (div_pos (sub_pos.mpr L.αu) L.up) hv.le

theorem root_product :
    (L.s - L.c) * (L.s - L.ξ) * (L.u - L.r) * (L.v - L.r) <
      (L.c - L.r) * (L.ξ - L.r) * (L.u - L.s) * (L.v - L.s) := by
  have he := L.grow
  rw [G,G,div_lt_div_iff₀ (mul_pos (sub_pos.mpr L.ru) (sub_pos.mpr L.su))
    (mul_pos (sub_pos.mpr L.rv) (sub_pos.mpr L.sv))] at he
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.uv).le
  linarith only [mul_lt_mul_of_pos_right he (sub_pos.mpr L.rs)]

end Frame

end
end SPR.N9.SplitGain

