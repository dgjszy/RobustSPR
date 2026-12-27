import SPR.N8.Head12.Conversion
import SPR.N8.BandTables12.Apply

/-!
# Shared quantities in the final three price ranges
-/

namespace SPR.N8.Head12

noncomputable section

namespace Frame

variable (R : Frame)
def V := R.d / R.q
def B := R.u * (1 - R.u)
def X := R.i - R.r
def capS (G : ℝ) := R.t + (1 - R.e) * G
def capC (G : ℝ) := R.r + R.X * G
def scale (G : ℝ) := G * (1 - R.r / R.capS G)
def R₀' (G : ℝ) := (R.t - R.capC G) / (R.t - R.q)
def R₁ (a G : ℝ) := 1 - (1 - R.u) * (R.capS G - R.q) * R.ω / (a * R.f)
def slope (a : ℝ) := 1 + 2 * (a - 1) / R.e
def Φ (G : ℝ) :=
  R.ω * R.M * R.B / R.X*
    (R.i * R.capS G / R.V + (1 - R.q) * (R.capS G - R.q) / R.f) * (1 - R.r / R.capS G)

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)
include H

theorem V1 : 1 < R.V := (one_lt_div H.qp).mpr H.qd
theorem Vp : 0 < R.V := one_pos.trans H.V1
theorem Vq : R.V * R.q = R.d := div_mul_cancel₀ _ H.qp.ne'
theorem Bp : 0 < R.B := mul_pos H.up H.u1'
omit H in
theorem B4 : 4 * R.B ≤ 1 := by
  unfold Frame.B
  linarith only [sq_nonneg (2 * R.u - 1)]
theorem Xp : 0 < R.X := sub_pos.mpr H.ri
theorem X1 : 1 < R.X := by
  unfold Frame.X Frame.i
  linarith only [H.rq, H.qd]
theorem capC_g : R.capC R.g = R.c := by
  rw [Frame.capC, Frame.X, mul_comm _ R.g, H.g_eq, add_sub_cancel]
theorem capS_lt {G : ℝ} (h : R.g < G) : R.S < R.capS G :=
  add_lt_add_right (mul_lt_mul_of_pos_left h H.e1') _

theorem scale_lt {G : ℝ} (h : R.g < G) : R.scale R.g < R.scale G := by
  have hp := sub_pos.mpr ((div_lt_one H.Sp).mpr H.rS)
  have hk := sub_lt_sub_left (div_lt_div_of_pos_left H.rp H.Sp (H.capS_lt h)) 1
  exact mul_lt_mul_of_pos h hk H.gp (hp.trans hk)

theorem scale_pos {G : ℝ} (h : R.g < G) : 0 < R.scale G :=
  (mul_pos H.gp (sub_pos.mpr ((div_lt_one H.Sp).mpr H.rS))).trans (H.scale_lt h)

theorem r₀_le {G : ℝ} (h : R.g < G) : R.R₀' G ≤ R.ell * R.scale R.g := by
  rw [Frame.scale, ← mul_assoc]
  refine le_trans ?_ H.ell_first
  have hc : R.c < R.capC G := H.capC_g.symm.trans_lt
    (add_lt_add_right (mul_lt_mul_of_pos_left h H.Xp) R.r)
  exact (div_lt_div_of_pos_right (sub_lt_sub_left hc _) (sub_pos.mpr H.qt)).le

theorem r₁_le {a G : ℝ} (h : R.g < G) (ha : 0 < a) (hp : a ≤ R.p) :
    R.R₁ a G ≤ R.ell * R.scale R.g := by
  rw [Frame.scale, ← mul_assoc]
  refine le_trans ?_ H.ell_second
  apply sub_le_sub_left
  refine le_trans (b := (1 - R.u) * (R.capS G - R.q) * R.ω / (R.p * R.f))
    (div_le_div_of_nonneg_right ?_ (mul_pos H.pp H.fp).le) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_lt_sub_right (H.capS_lt h) _).le H.u1'.le) H.ωp.le
  · exact div_le_div_of_nonneg_left
      (mul_pos (mul_pos H.u1' (sub_pos.mpr (H.qS.trans (H.capS_lt h)))) H.ωp).le
      (mul_pos ha H.fp) (mul_le_mul_of_nonneg_right hp H.fp.le)

end Valid

end
end SPR.N8.Head12
