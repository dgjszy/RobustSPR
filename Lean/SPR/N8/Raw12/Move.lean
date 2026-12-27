import SPR.N8.Join12.Price

/-!
# Moving the same price from η to the two earlier contacts
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)

/-- Ratio of the last two even factors. -/
def far (t : ℝ) := (B.γ - t) * (B.δ - t) / ((B.Y - t) * (B.O - t))
def unitᵢ := B.i - B.η
def charge (t : ℝ) := B.price B.η * ((B.k - t) / (B.k - B.η)) * ((B.h - B.η) / (B.h - t))

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem unitᵢ_pos : 0 < B.unitᵢ := sub_pos.mpr H.ηi
theorem ai : B.a < B.i := H.aη.trans H.ηi
theorem bi : B.b < B.i := H.bs.trans H.si
theorem dY : B.d < B.Y := H.dx.trans H.xY

theorem far_pos {t : ℝ} (ht : t < B.i) : 0 < B.far t :=
  div_pos (mul_pos (sub_pos.mpr (ht.trans H.iγ)) (sub_pos.mpr (ht.trans H.iδ)))
    (mul_pos (sub_pos.mpr (ht.trans H.iY)) (sub_pos.mpr (ht.trans H.iO)))

theorem price_part {t : ℝ} (ht : t < B.i) :
    B.price t * (B.i - t) * ((B.h - t) / (B.k - t)) =
      B.g * ((B.d - t) / (B.Y - t)) * ((B.j - t) / (B.l - t)) * ((B.n - t) / (B.O - t)) := by
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (ht.trans H.ih)
  have h₃ := sub_pos.mpr (ht.trans H.ik)
  unfold Frame.price
  field_simp

omit H in
theorem drop_pair {a b s t : ℝ} (hst : s < t) (hta : t < a) (hab : a < b) :
    (a - t) / (b - t) < (a - s) / (b - s) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hta.trans hab)) (sub_pos.mpr (hst.trans (hta.trans hab)))]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hst)]

theorem price_step {t : ℝ} (ht : t < B.η) :
    B.price B.η * B.unitᵢ * ((B.h - B.η) / (B.k - B.η)) <
      B.price t * (B.i - t) * ((B.h - t) / (B.k - t)) := by
  have hi := ht.trans H.ηi
  rw [Frame.unitᵢ, H.price_part H.ηi, H.price_part hi]
  have h₀ := div_pos (sub_pos.mpr (H.ηi.trans H.id')) (sub_pos.mpr (H.ηi.trans H.iY))
  have h₁ := div_pos (sub_pos.mpr (H.ηi.trans H.ij)) (sub_pos.mpr (H.ηi.trans H.il))
  have h₂ := mul_lt_mul_of_pos_left (drop_pair ht (H.ηi.trans H.id') H.dY) H.gp
  have h₃ := mul_lt_mul_of_pos h₂ (drop_pair ht (H.ηi.trans H.ij) H.jl) (mul_pos H.gp h₀)
    (div_pos (sub_pos.mpr (hi.trans H.ij)) (sub_pos.mpr (hi.trans H.il)))
  exact mul_lt_mul_of_pos h₃ (drop_pair ht (H.ηi.trans H.in') H.nO)
    (mul_pos (mul_pos H.gp h₀) h₁)
    (div_pos (sub_pos.mpr (hi.trans H.in')) (sub_pos.mpr (hi.trans H.iO)))

theorem charge_step {t : ℝ} (ht : t < B.η) :
    B.charge t * B.unitᵢ < B.price t * (B.i - t) := by
  have hk := sub_pos.mpr (ht.trans (H.ηi.trans H.ik))
  have hh := sub_pos.mpr (ht.trans (H.ηi.trans H.ih))
  have h := H.price_step ht
  rw [← mul_div_assoc _ (B.h - t), lt_div_iff₀ hk] at h
  rw [Frame.charge, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hh]
  exact lt_of_eq_of_lt (by ring) h

end Valid

end
end SPR.N8.Data33
