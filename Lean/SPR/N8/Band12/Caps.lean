import SPR.N8.Band12.Weights

/-!
# The common cap and the caps supplied by a single price
-/

namespace SPR.N8.Head12

noncomputable section

namespace Frame

variable (R : Frame)
def numerator := R.B * ((1 + R.V) * R.t - R.V * R.q * (1 - R.q))
def denominator (a : ℝ) := a * R.V * R.X - R.B * (1 + R.V) * (1 - R.e)
def H₀ := R.u * (R.i * R.t - R.d)
def D₀ := R.V * R.X - R.u * R.i * (1 - R.e)
def H₁ := (1 - R.u) * ((1 - R.q) * (R.t - R.q) + R.q)
def D₁ := R.X - (1 - R.u) * (1 - R.q) * (1 - R.e)

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)
include H

theorem denominator_pos {a : ℝ} (ha : 1 ≤ a) : 0 < R.denominator a := by
  have h := mul_le_mul_of_nonneg_left ha H.Vp.le
  have h₁ : R.V ≤ a * R.V := by linarith only [h]
  have h₂ := h₁.trans_lt (lt_mul_of_one_lt_right (H.Vp.trans_le h₁) H.X1)
  have hb := mul_le_mul_of_nonneg_right (B4 (R := R)) (add_pos one_pos H.Vp).le
  have hc := mul_lt_of_lt_one_right (mul_pos H.Bp (add_pos one_pos H.Vp)) (sub_lt_self _ H.ep)
  unfold Frame.denominator
  linarith only [h₂, hb, hc, H.V1]

theorem cap_both {a : ℝ} (ha : 1 ≤ a) (hp : a ≤ R.p) :
    R.g < R.numerator / R.denominator a := by
  rw [lt_div_iff₀ (H.denominator_pos ha)]
  have h := H.combined hp
  have hv := H.Vp
  field_simp at h
  unfold Frame.S at h
  unfold Frame.numerator Frame.denominator
  linarith only [h]

theorem D₀_pos (h : 3 * R.u ≤ 2 - R.q) : 0 < R.D₀ := by
  have hi : 2 * R.q < R.i := by unfold Frame.i;linarith only [H.q1, H.qd]
  have hu : 3 * R.u < 2 := h.trans_lt (sub_lt_self _ H.qp)
  have hx : R.u * R.i < R.X := by
    unfold Frame.X
    linarith only [mul_lt_mul_of_pos_right hu H.ip, mul_lt_mul_of_pos_left hi H.up, H.u_eq]
  exact sub_pos.mpr ((mul_lt_of_lt_one_right (mul_pos H.up H.ip) (sub_lt_self _ H.ep)).trans
    (hx.trans (lt_mul_of_one_lt_left H.Xp H.V1)))

theorem D₁_pos : 0 < R.D₁ := by
  have h := (mul_lt_of_lt_one_right H.u1' (sub_lt_self _ H.qp)).trans (sub_lt_self _ H.up)
  exact sub_pos.mpr ((mul_lt_of_lt_one_right (mul_pos H.u1' H.q1')
    (sub_lt_self _ H.ep)).trans (h.trans H.X1))

theorem cap_left (h : 3 * R.u ≤ 2 - R.q) : R.g < R.H₀ / R.D₀ := by
  rw [lt_div_iff₀ (H.D₀_pos h)]
  have h₁ := lt_mul_of_one_lt_left H.cp (H.p1.trans H.pPs)
  rw [H.ps_eval, ← mul_div_assoc, lt_div_iff₀ H.Vp, ← H.capC_g, Frame.capC, Frame.S] at h₁
  have h₂ : R.r * R.V = R.u * R.d := by rw [← H.u_eq, ← H.Vq];ring
  unfold Frame.D₀ Frame.H₀
  linarith only [h₁, h₂]

theorem cap_right : R.g < R.H₁ / R.D₁ := by
  rw [lt_div_iff₀ H.D₁_pos]
  have h := lt_mul_of_one_lt_left (sub_pos.mpr H.qc) (H.p1.trans H.pPa)
  rw [H.pa_eval, ← H.capC_g, Frame.capC, Frame.S] at h
  unfold Frame.D₁ Frame.H₁
  linarith only [h, H.u_eq]

end Valid

end
end SPR.N8.Head12
