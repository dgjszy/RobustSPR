import SPR.N8.Head12.Two

/-!
# Lower comparisons for the same ratio at the third point
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem ell_factor :
    R.ell * R.g * (1 - R.r / R.S) = (R.π - R.c) / (R.π - R.ρ) := by
  have hg := H.gp
  have hs := H.Sp
  have hr := sub_pos.mpr H.rS
  unfold Frame.ell
  field_simp

theorem ell_first : (R.t - R.c) / (R.t - R.q) ≤ R.ell * R.g * (1 - R.r / R.S) := by
  rw [H.ell_factor]
  apply le_trans (b := (R.π - R.c) / (R.π - R.q))
  · rw [div_le_div_iff₀ (sub_pos.mpr H.qt) (sub_pos.mpr H.qπ)]
    linarith only [mul_pos (sub_pos.mpr H.tπ) (sub_pos.mpr H.qc)]
  · exact (div_lt_div_of_pos_left (sub_pos.mpr H.cπ) (sub_pos.mpr H.ρπ)
      (sub_lt_sub_left H.qρ _)).le

theorem ell_second :
    1 - (1 - R.u) * (R.S - R.q) * R.ω / (R.p * R.f) ≤ R.ell * R.g * (1 - R.r / R.S) := by
  rw [H.ell_factor]
  have h₀ := mul_lt_mul_of_pos_left H.Rq_lt
    (mul_pos (mul_pos H.u1' (sub_pos.mpr H.qS)) (sub_pos.mpr H.qπ))
  have h₁ : (R.c - R.q) / (R.π - R.q) < (1 - R.u) * (R.S - R.q) * R.ω / (R.p * R.f) := by
    have h : R.p * (R.c - R.q) < (1 - R.u) * (R.S - R.q) * (R.π - R.q) * (R.ω / R.f) :=
      H.second_raw.trans (by rw [← mul_assoc];exact h₀)
    rw [← mul_div_assoc, lt_div_iff₀ H.fp] at h
    rw [div_lt_div_iff₀ (sub_pos.mpr H.qπ) (mul_pos H.pp H.fp)]
    linarith only [h]
  refine (sub_le_sub_left h₁.le 1).trans ?_
  have ha := sub_pos.mpr H.qπ
  have hb := sub_pos.mpr H.ρπ
  field_simp
  linarith only [mul_pos (sub_pos.mpr H.qρ) (sub_pos.mpr H.cπ)]

end Valid

end
end SPR.N8.Head12
