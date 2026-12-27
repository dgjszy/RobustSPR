import SPR.N9.Quartet.Separation

/-!
# The same early cubic pays the whole positive contribution of A
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


theorem Wpos : 0 < I.W := L.pp.trans I.pW

theorem budget :
    I.Zed L.m < (L.m - L.v) * L.m * I.W * I.g₀ := by
  have h₁ := mul_lt_mul_of_pos_right (sub_lt_sub_left L.vx L.m) (sub_pos.mpr L.τy)
  have h₂ := mul_lt_mul_of_pos_left ((sub_lt_self _ L.τp).trans L.ym) (sub_pos.mpr L.vm)
  have h₃ := mul_lt_mul_of_pos_right (h₁.trans h₂) (sub_pos.mpr (L.τv.trans (L.vp.trans I.pW)))
  have h₄ := mul_lt_mul_of_pos_left (sub_lt_self I.W L.τp)
    (mul_pos (sub_pos.mpr L.vm) L.mpos)
  exact I.amplitude.trans (mul_lt_mul_of_pos_right (h₃.trans h₄) I.gpos)

theorem initial_A : I.A L.m < L.m ^ 2 * (L.m - L.v) ^ 2 * I.W * I.g₀ := by
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr L.vm) L.mpos) I.Wpos) I.gpos
  have hh := mul_lt_mul_of_pos_left I.budget (L.late L.vm)
  rw [Zed,mul_div_cancel₀ _ (L.late L.vm).ne'] at hh
  linarith only [hh,mul_lt_mul_of_pos_right (early_U L) hp]

theorem square_pay :
    I.q * I.j * I.total * (L.m - L.v) ^ 2 * I.W <
      L.m ^ 2 * (1 + (L.p - L.v) * I.j) ^ 2 * (1 + (L.p - L.v) * I.q) ^ 2 := by
  have hs := sub_pos.mpr L.vm
  have hm := L.mpos
  have hv := sub_pos.mpr L.vp
  have hj := I.jp
  have hi := mul_lt_mul_of_pos_right I.distance (mul_pos hs (add_pos zero_lt_one
    (mul_pos L.pp hj)))
  have hk := mul_lt_mul_of_pos_left I.far_step
    (show 0 < L.m * (1 + (L.p - L.v) * I.q) ^ 2 by have := I.qp; positivity)
  have hx := mul_pos (mul_pos (mul_pos hv hj) (add_pos zero_lt_one (mul_pos hv hj)))
    (show 0 < L.m ^ 2 * (1 + (L.p - L.v) * I.q) ^ 2 by have := I.qp; positivity)
  rw [show I.q * I.j * I.total * (L.m - L.v) ^ 2 * I.W =
    (L.m - L.v) * I.q * I.total * ((L.m - L.v) * (I.j * I.W)) by ring,I.total_shift]
  linarith only [hi,hk,hx]

theorem paid_A : I.charge * I.A L.m < I.load * L.m ^ 4 := by
  have he := (mul_lt_mul_of_pos_left I.initial_A I.charge_pos).trans_le
    (mul_le_mul_of_nonneg_right I.charge_le
      (mul_pos (mul_pos (mul_pos (sq_pos_of_pos L.mpos)
        (sq_pos_of_pos (sub_pos.mpr L.vm))) I.Wpos) I.gpos).le)
  unfold load
  linarith only [he,mul_lt_mul_of_pos_right I.square_pay
    (mul_pos (sq_pos_of_pos L.mpos) I.gpos)]

end Plot

end
end SPR.N9.Quartet

