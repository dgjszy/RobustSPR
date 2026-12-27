import SPR.N8.Head12.Half

/-!
# Keeping both far - root bounds at the third contact
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem third :
    1 < (R.b - R.r) / R.b * ((R.s - R.b) / (R.i - R.b)) * ((R.b - R.ρ) / (R.b - R.c)) * R.Rb := by
  have hb := H.bp
  have hc := sub_pos.mpr H.cb
  have hi := sub_pos.mpr H.bi
  field_simp
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.tb).le
  have hk := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr H.rb) (sub_pos.mpr H.bs))
    (sub_pos.mpr H.ρb)) H.Rbp) (sub_pos.mpr H.tπ)
  linarith only [H.atB, hk]

theorem third_bound :
    1 < (R.S - R.r) / R.S * ((R.S - R.b) / (R.i - R.b)) * ((R.π - R.ρ) / (R.π - R.c)) * R.Rb := by
  have h₁ : (R.b - R.r) / R.b < (R.S - R.r) / R.S := by
    rw [div_lt_div_iff₀ H.bp H.Sp]
    linarith only [mul_pos H.rp (sub_pos.mpr H.bS)]
  have h₂ := div_lt_div_of_pos_right (sub_lt_sub_right H.sS R.b) (sub_pos.mpr H.bi)
  have h₃ : (R.b - R.ρ) / (R.b - R.c) < (R.π - R.ρ) / (R.π - R.c) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.cb) (sub_pos.mpr H.cπ)]
    linarith only [mul_pos (sub_pos.mpr H.πb) (sub_pos.mpr H.ρc)]
  have hp := div_pos (sub_pos.mpr H.rb) H.bp
  have hq := div_pos (sub_pos.mpr H.bs) (sub_pos.mpr H.bi)
  exact H.third.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos (mul_lt_mul_of_pos h₁ h₂ hp (hq.trans h₂)) h₃ (mul_pos hp hq)
      (div_pos (sub_pos.mpr H.ρπ) (sub_pos.mpr H.cπ))) H.Rbp)

theorem third_ell : R.ell < (R.S - R.b) / ((R.i - R.b) * R.g) * R.Rb := by
  have h := H.third_bound
  have hi := sub_pos.mpr H.bi
  have hr := sub_pos.mpr H.rS
  have hs := H.Sp
  have hp := sub_pos.mpr H.cπ
  have ha := sub_pos.mpr H.ρπ
  have hg := H.gp
  unfold Frame.ell
  field_simp at h ⊢
  linarith only [h]

theorem ibY : R.i - R.b < R.Y - R.e := by
  have ht := H.tb
  unfold Frame.t at ht
  unfold Frame.i
  linarith only [H.ek, H.kY, ht, H.ep]

theorem ell_bound : R.ell * (R.Y - R.e) < R.Rb * (R.Y + R.d - R.b) := by
  refine (mul_lt_mul_of_pos_right H.third_ell (sub_pos.mpr H.eY)).trans ?_
  rw [mul_right_comm, mul_comm R.Rb]
  apply mul_lt_mul_of_pos_right _ H.Rbp
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (sub_pos.mpr H.bi) H.gp)]
  have h : 0 < R.Y - R.e - R.g * (R.i - R.b + (R.Y - R.e)) := by
    linarith only [mul_pos (sub_pos.mpr H.g_half) (sub_pos.mpr H.eY),
      mul_lt_mul_of_pos_left H.ibY H.gp]
  have hb := mul_pos (sub_pos.mpr H.tb) h
  unfold Frame.S Frame.t Frame.i
  unfold Frame.t Frame.i at hb
  linarith only [hb]

end Valid

end
end SPR.N8.Head12
