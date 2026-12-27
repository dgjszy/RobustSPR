import SPR.N8.Short33.EvenBound

/-!
# Eliminating the penultimate upper even root
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem B_bound' :
    R.B * (R.C * (R.n + R.C + R.H) + R.n * (R.z + R.H)) <
      R.z * R.C * (R.n + R.C + R.H) := by
  have h := H.B_bound
  rw [Frame.debt, show R.n - R.i = R.z + R.H by unfold Frame.z Frame.H; ring,
    show R.δ - R.i = R.C + R.H by unfold Frame.C Frame.H; ring, ← add_assoc] at h
  have ha := add_pos (add_pos H.np H.Cp) H.Hp
  field_simp at h
  linarith only [h]

theorem B_max : R.B ≤ R.B₀ := by
  have hn := H.np
  have hc := H.Cp
  have hz := H.zp
  rw [Frame.B₀, le_div_iff₀ (by positivity)]
  have he : R.n * R.z / (R.n + R.C) < R.debt R.n := by
    rw [Frame.debt, div_lt_div_iff₀ (add_pos hn hc) (add_pos hn (sub_pos.mpr H.iδ))]
    unfold Frame.z Frame.C
    linarith only [mul_pos (mul_pos hn H.δp) (sub_pos.mpr H.i1)]
  have h := (mul_lt_mul_of_pos_left (add_lt_add_right he R.C) H.Bp).trans H.B_bound
  field_simp at h
  linarith only [h]

theorem T_max : R.T ≤ (R.H + R.B) * R.κ := by
  apply H.due_n.trans
  have hm := add_pos H.np H.Cp
  rw [Frame.due, Frame.κ, ← mul_div_assoc, show R.n - R.i = R.z + R.H by
    unfold Frame.z Frame.H; ring, show R.δ - R.i = R.C + R.H by unfold Frame.C Frame.H; ring,
    ← add_assoc R.n R.C, div_le_div_iff₀ (add_pos hm H.Hp) hm]
  linarith only [mul_lt_mul_of_pos_left H.B_bound' H.Hp]

end Valid

end
end SPR.N8.Tail33
