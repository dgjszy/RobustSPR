import SPR.N9.SplitGain.Second

/-!
# Two original readings force a short gap past c
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


variable (b : Pin L.D 2 true)

theorem payment :
    L.Y * (L.u - b.t) * (L.π - L.c) < L.fee b * (L.π - L.a) := by
  have h₁ := sub_pos.mpr (L.cb b)
  have h₂ := sub_pos.mpr (L.ξb b)
  have h₃ := sub_pos.mpr L.cπ
  have ht : (b.t - L.ρ) * (L.π - L.c) < (b.t - L.c) * (L.π - L.a) := by
    linarith only [mul_pos h₃ (sub_pos.mpr L.aρ),
      mul_pos (sub_pos.mpr (L.πb b)) (sub_pos.mpr L.ac)]
  have hm := mul_lt_mul ht (sub_lt_sub_left L.ξπ b.t).le (sub_pos.mpr (L.πb b))
    (mul_pos h₁ (sub_pos.mpr L.aπ)).le
  apply lt_of_mul_lt_mul_right _ (mul_pos h₁ h₂).le
  have he := mul_lt_mul_of_pos_right (L.second_fee b) h₃
  have hu := mul_lt_mul_of_pos_right (sub_lt_sub_right (L.ui.trans L.iA) b.t)
    (mul_pos (mul_pos (mul_pos L.Y_pos h₃) h₁) h₂)
  linarith only [he,hu,mul_lt_mul_of_pos_left hm (L.fee_pos b)]

theorem decay :
    L.price b.t * L.Λ b.t < L.price L.r * L.Λ L.a := by
  have h₁ := sub_pos.mpr (L.bk b)
  have h₂ := sub_pos.mpr L.ak
  have h₃ := sub_pos.mpr ((L.bh b).trans (L.hN.trans L.Nδ))
  have h₄ := sub_pos.mpr ((L.bh b).trans (L.hN.trans L.Nn))
  have h₅ := sub_pos.mpr L.an
  have h₆ := sub_pos.mpr ((L.bk b).trans L.kγ)
  have h₇ := sub_pos.mpr (L.ak.trans L.kγ)
  have hm : (L.k - b.t) * L.Λ b.t < (L.k - L.a) * L.Λ L.a := by
    have hh := mul_lt_mul (sub_lt_sub_left (L.ab b) L.γ)
      (ratio_drop (L.ab b) ((L.bh b).trans (L.hN.trans L.Nδ)) L.δn).le
      (div_pos h₃ h₄) h₇.le
    have hp := L.μp
    have hq := L.κp
    rw [Λ,Λ]
    field_simp at hh ⊢
    exact hh
  have ha := hm.trans (mul_lt_mul_of_pos_right (sub_lt_sub_left L.ra L.k)
    (L.Λ_pos L.ak))
  have hv := div_pos (sub_pos.mpr L.rv) (sub_pos.mpr (L.rv.trans L.vd))
  have hg := mul_lt_mul (ratio_drop (L.rb b) (L.bv b) L.vd) (sub_lt_sub_left (L.rb b) L.h).le
    (sub_pos.mpr (L.bh b)) hv.le
  have he := mul_lt_mul hg ha.le (mul_pos h₁ (L.Λ_pos (L.bk b)))
    (mul_pos hv (sub_pos.mpr (L.rv.trans L.vh))).le
  rw [price,price,J,J]
  convert he using 1 <;> ring

end Frame

end
end SPR.N9.SplitGain

