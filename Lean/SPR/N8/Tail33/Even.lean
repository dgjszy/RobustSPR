import SPR.N8.Tail33.Order

/-!
# The upper last root and the shifted early product
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem debit_pos : 0 < R.debit :=
  pos_of_mul_pos_left ((mul_pos H.Tp (add_pos_of_pos_of_nonneg H.γp H.τp)).trans_le
    H.debit) (sub_pos.mpr H.iδ).le

theorem free_pos : 0 < R.free := by
  have a := add_pos_of_pos_of_nonneg (add_pos H.Yp H.ip)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) H.τp)
  exact pos_of_mul_pos_left
    ((add_pos_of_nonneg_of_pos (mul_nonneg a.le H.slack) H.debit_pos).trans_le H.paid)
    (sub_pos.mpr H.Yδ).le

theorem product : R.Y * R.O < R.γ * R.δ := by
  have h := H.paid
  have h' := mul_nonneg (add_pos_of_pos_of_nonneg H.ip
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) H.τp)).le H.slack
  unfold Frame.slack Frame.free at h h'
  linarith only [h, h', mul_pos H.Bp H.δp, H.debit_pos]

theorem capO :
    R.O * (1 + 2 * R.τ) < R.n * R.δ + 2 * R.τ * (R.δ + R.z) := by
  have h := H.paid
  have he := mul_nonneg (add_nonneg (sub_pos.mpr H.Y1).le H.ip.le) H.slack
  have h₁ : R.free < R.z := by
    unfold Frame.free Frame.z
    linarith only [H.gn, H.Y1, H.Bp]
  have h₂ := mul_lt_mul_of_pos_right h₁
    (add_pos_of_pos_of_nonneg H.δp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) H.τp))
  have h₃ := mul_pos H.free_pos (sub_pos.mpr H.Y1)
  have e : R.n = 1 + R.z := by unfold Frame.z; ring
  unfold Frame.slack at h he
  rw [e]
  linarith only [h, he, h₂, h₃, H.debit_pos]

theorem f_gt {t : ℝ} (h : R.A < t) : 1 < R.f t :=
  lt_add_of_pos_right _ (div_pos
    (add_pos (add_pos (sub_pos.mpr H.iA) H.Bp)
      (div_pos H.Tp (add_pos_of_pos_of_nonneg (H.Ap.trans h) H.τp))) (sub_pos.mpr h))

theorem f_antitone {s t : ℝ} (h : R.A < s) (ht : s < t) : R.f t < R.f s := by
  have hp := add_pos_of_pos_of_nonneg (H.Ap.trans h) H.τp
  have hs := sub_pos.mpr h
  have hb := add_pos (sub_pos.mpr H.iA) H.Bp
  have hx := H.Tp
  unfold Frame.f
  have hp' := add_pos_of_pos_of_nonneg (H.Ap.trans (h.trans ht)) H.τp
  gcongr

end Valid

end
end SPR.N8.Tail33
