import SPR.N9.BothValues.Third

/-!
# Translate the two coefficient tests to prices at the same contact
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem debit :
    rise C C.π * right C.γ C.v * drop C C.δ <
      fraction C * left C.i C.v * right C.Y C.v * drop C C.O := by
  have hv := C.zero_v
  have hp := sub_pos.mpr (vπ C)
  have hg := sub_pos.mpr C.vγ
  have hy := sub_pos.mpr (vY C)
  have hi := sub_pos.mpr (iv C)
  have hd := sub_pos.mpr (vδ C)
  have ho := sub_pos.mpr (vO C)
  have ha := sub_pos.mpr (ρv C)
  have hh := C.lead_pos true true
  have hf := C.lead_pos true false
  have hO := C.zero_v.trans (vO C)
  have hs := mul_lt_mul_of_pos_of_nonneg' (even_scale C)
    (sub_lt_sub_left C.αρ C.v).le ha (by positivity)
  rw [rise_eq C (vπ C),drop_eq C (vδ C),drop_eq C (vO C),fraction,C.Fminus,C.Fplus,
    ← neg_sub C.Y C.v,← neg_sub C.O C.v,← neg_sub C.γ C.v,← neg_sub C.δ C.v]
  unfold TwoPrices.left TwoPrices.right
  field_simp
  linarith only [hs]

theorem vn : C.v < C.n := C.vγ.trans C.γn
theorem ωv : C.ω < C.v := C.ωα.trans ((αu C).trans C.uv)
theorem ξv : C.ξ < C.v := (ξu C).trans C.uv
theorem nN : C.n < C.N := C.ny.trans (C.yj.trans (C.jp.trans C.pN))

theorem up : 0 < (C.H true).eval C.v := by
  rw [C.Hminus]
  exact mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (ωv C)) (sub_pos.mpr C.ηv))
      (sub_neg.mpr (vk C))) (sub_neg.mpr (vn C)))

def ratio := -(C.H false).eval C.v / (C.H true).eval C.v

theorem ratio_pos : 0 < ratio C := div_pos (Hv C) (up C)

theorem odd_scale :
    C.lead false true*C.η*(C.n-C.v)*(C.v-C.ω) <
      C.lead false false*C.ξ*(C.N-C.v)*C.v := by
  have hn := C.zero_v.trans (vn C)
  have hk := C.zero_u.trans (C.ui.trans C.iK)
  have hp := C.zero_η.trans C.ηξ
  have h₁ : C.K*C.N*(C.n-C.v) < C.k*C.n*(C.N-C.v) := by
    have h₂ : C.N*(C.n-C.v) < C.n*(C.N-C.v) := by
      linarith only [mul_lt_mul_of_pos_right (nN C) C.zero_v]
    rw [mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_of_nonneg' (C.Kv.trans (vk C)) h₂.le
      (mul_pos (hn.trans (nN C)) (sub_pos.mpr (vn C))) (C.zero_v.trans (vk C)).le
  have h₃ : C.lead false true*C.η*(C.n-C.v) < C.lead false false*C.ξ*(C.N-C.v) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (C.zero_v.trans (vk C)) hn).le
    linarith only [mul_lt_mul_of_pos_right (first C) (sub_pos.mpr (vn C)),
      mul_lt_mul_of_pos_left h₁ (mul_pos (C.lead_pos false false) hp)]
  exact mul_lt_mul_of_pos_of_nonneg' h₃ (sub_lt_self _ C.origin).le (sub_pos.mpr (ωv C))
    (mul_pos (mul_pos (C.lead_pos _ _) hp) (sub_pos.mpr (vN C))).le

theorem credit :
    right C.k C.v * rise C C.η < ratio C * left C.K C.v * rise C C.π := by
  have hv := C.zero_v
  have hp := sub_pos.mpr (ξv C)
  have he := sub_pos.mpr C.ηv
  have ho := sub_pos.mpr (ωv C)
  have hk := sub_pos.mpr (vk C)
  have hK := sub_pos.mpr C.Kv
  have hn := sub_pos.mpr (vn C)
  have ht := C.lead_pos false true
  apply lt_trans (b := ratio C * left C.K C.v * rise C C.ξ)
  · rw [rise_eq C C.ηv,rise_eq C (ξv C),ratio,C.Hplus,C.Hminus,
      ← neg_sub C.N C.v,← neg_sub C.k C.v,← neg_sub C.n C.v]
    unfold TwoPrices.left TwoPrices.right
    field_simp
    linarith only [odd_scale C]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (lt_left C.ξπ (πv C)) _)
    (mul_pos (ratio_pos C) (left_pos C.Kv))

end
end SPR.N9.BothValues
