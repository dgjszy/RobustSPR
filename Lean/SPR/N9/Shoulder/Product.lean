import Mathlib.Tactic

/-!
# Recovering the mass paid at two distinct terminal distances
-/

namespace SPR.N9.Shoulder

noncomputable section


variable {X Y H J U W d a : ℝ}

/-- Preserve the linear factor as well as the two terminal distances. -/
theorem product (h₁ : X < Y) (h₂ : Y < H) (h₃ : H < J) (hu : J < U)
    (hw : J < W) (ha : 0 ≤ a)
    (he : (J - Y) / (J - X) * (1 + a * (Y - X)) < (U - Y) / (U - X) * ((W - Y) / (W - X))) :
    (J - X) * (J - H) + a * (J - H) * (U - X) * (W - X) < (U - J) * (W - J) := by
  have hx := (h₁.trans h₂).trans h₃
  have hj := sub_pos.mpr hx
  have hi := sub_pos.mpr (hx.trans hu)
  have hn := sub_pos.mpr (hx.trans hw)
  rw [div_mul_eq_mul_div,div_mul_div_comm,div_lt_div_iff₀ hj (mul_pos hi hn)] at he
  have hh : (J - X) * (J - Y) + a * (J - Y) * (U - X) * (W - X) < (U - J) * (W - J) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr h₁).le
    linarith only [he]
  exact lt_of_le_of_lt (by gcongr) hh

/-- Cancel the distance to the remote true root with a strict mass allowance. -/
theorem fund (hx : 0 < X) (hh : X < H) (hj : H < J) (hu : J < U) (hw : J < W)
    (hd : 0 < d) (ht : d < 1) (ha : 0 ≤ a)
    (hl : W * d < J) (hm : d * (U * W) < J ^ 2)
    (he : (J - X) * (J - H) + a * (J - H) * (U - X) * (W - X) < (U - J) * (W - J)) :
    d * W * (1 + a * (J - H) * ((J - X) / J)) <
      H + (J - H) * (1 - d / (1 - d) * ((J - X) / J)) := by
  let T := (J - X) * (J - H)
  have hi := hh.trans hj
  have hp := hx.trans hi
  have hT : 0 < T := mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)
  have hb := sub_pos.mpr ht
  have hs := sub_pos.mpr hj
  have hc : a * (J - H) * (J - X) * (W - J) ≤ a * (J - H) * (U - X) * (W - X) := by
    have hux := sub_pos.mpr (hi.trans hu)
    have hjw := sub_pos.mpr hw
    have hhx := sub_pos.mpr hi
    gcongr
  have h₀ : T < (U - J - a * T) * (W - J) := by
    unfold T
    linarith only [he,hc]
  have h₁ := pos_of_mul_pos_left (hT.trans h₀) (sub_pos.mpr hw).le
  have h₂ : W - J < (1 - d) * W := by linarith only [hl]
  have h₃ := mul_lt_mul_of_pos_left (h₀.trans (mul_lt_mul_of_pos_left h₂ h₁)) hd
  have h₄ := mul_lt_mul_of_pos_left hm hb
  unfold T at h₃
  field_simp
  linarith only [h₃,h₄]
end
end SPR.N9.Shoulder

