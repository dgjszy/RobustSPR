import SPR.N8.Head12.Third

/-!
# Two upper bounds for the third reading
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem R₀_lt : R.R₀ < R.ω := by
  rw [Frame.ω, lt_div_iff₀ (add_pos H.tp H.qp)]
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_right (add_lt_add H.tπ H.qρ) H.Rp).trans H.far₀

theorem yd : 1 + R.t < R.Y + R.d := by
  unfold Frame.t
  linarith only [H.ek, H.kY]

theorem yb : 0 < R.Y + R.d - R.b := by
  have h := H.bi
  unfold Frame.i at h
  linarith only [h, H.k1, H.kY]

theorem nd : 0 < R.n + R.d := add_pos H.np H.dp
theorem yd_pos : 0 < R.Y + R.d := add_pos H.Yp H.dp

theorem Rq_lt : R.Rq < R.ω / R.f := by
  have h : R.f * (R.Y + R.d) < R.Y + R.d - R.q := by
    have ht := add_pos one_pos H.tp
    unfold Frame.f
    field_simp
    linarith only [mul_pos H.qp (sub_pos.mpr H.yd)]
  rw [lt_div_iff₀ H.fp]
  apply lt_of_mul_lt_mul_right _ H.yd_pos.le
  rw [mul_assoc]
  exact (mul_lt_mul_of_pos_left h H.Rqp).trans
    (H.dropq.trans (mul_lt_mul_of_pos_right H.R₀_lt H.yd_pos))

theorem ell_n : R.ell < (R.n - R.e) / (R.Y - R.e) := by
  rw [lt_div_iff₀ (sub_pos.mpr H.eY)]
  have ht := H.tb
  unfold Frame.t at ht
  linarith only [H.ell_bound, H.simple, ht]

theorem ell_ω :
    R.ell < R.ω * ((R.Y + R.d) / (R.Y - R.e)) * ((R.n - R.e) / (R.n + R.d)) := by
  have h := H.dropb.trans (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right H.R₀_lt H.yd_pos) H.nd)
  have hb : 0 < R.n + R.d - R.b :=
    H.yb.trans (sub_lt_sub_right (add_lt_add_left H.Yn _) _)
  have he : R.n + R.d - R.b < R.n - R.e := by
    have ht := H.tb
    unfold Frame.t at ht
    linarith only [ht]
  have hw := div_pos (mul_pos H.ωp H.yd_pos) H.nd
  have hh := H.ell_bound.trans (((div_lt_iff₀ hb).mp h).trans (mul_lt_mul_of_pos_left he hw))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.eY).le
  refine hh.trans_eq ?_
  have hy := sub_pos.mpr H.eY
  field_simp

theorem ell_large : R.ell < R.ω * (1 + R.t) := by
  have h : (R.Y + R.d) / (R.Y - R.e) < 1 + R.t := by
    rw [div_lt_iff₀ (sub_pos.mpr H.eY)]
    have ha := mul_pos H.tp (sub_pos.mpr (H.ek.trans H.kY))
    unfold Frame.t at ha ⊢
    linarith only [ha]
  have h₁ : (R.n - R.e) / (R.n + R.d) < 1 := by
    rw [div_lt_one H.nd]
    linarith only [H.ep, H.dp]
  exact H.ell_ω.trans ((mul_lt_of_lt_one_right (mul_pos H.ωp (div_pos H.yd_pos
    (sub_pos.mpr H.eY))) h₁).trans (mul_lt_mul_of_pos_left h H.ωp))

theorem ell_small (h : R.p ≤ 3 / 2) : R.ell < 1 + 2 * (R.p - 1) / R.e := by
  have h₁ := (min_lt_iff.mp H.rate).resolve_left h.not_gt
  have h₂ : (R.n - R.k) / (R.k - R.e) < 2 * (R.p - 1) / R.e := by
    rw [lt_div_iff₀ H.ep]
    linarith only [h₁]
  refine H.ell_n.trans ((div_lt_div_of_pos_left (sub_pos.mpr H.en)
    (sub_pos.mpr H.ek') (sub_lt_sub_right H.kY _)).trans ?_)
  rw [show (R.n - R.e) / (R.k - R.e) = 1 + (R.n - R.k) / (R.k - R.e) by
    have := sub_pos.mpr H.ek'
    field_simp
    ring]
  exact add_lt_add_right h₂ _

end Valid

end
end SPR.N8.Head12
