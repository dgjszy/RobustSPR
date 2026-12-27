import SPR.N5.FixedFirst.Costs
import SPR.N5.FixedFirst.Weights

/-!
# Positive leading surplus and scaled last - contact coefficients

All terminal inequalities are stated after multiplication by D=z - p.
This removes a denominator from the final quadratic.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def a := (K.A * K.u + K.D) / K.L
def R₀ := K.z * (K.A - K.τ * K.a) / K.D
def R := K.R₀ + K.τ * K.d
def T := K.R - K.e
def f := K.A * K.C * (K.h - K.p)
def Δ := K.r - K.e * K.p^2 + K.τ * ((K.p * K.z - K.x) * K.a + K.C * K.d * K.D)

theorem a_eq : K.a * K.L = K.A * K.u + K.D :=
  div_mul_cancel₀ _ K.hL.ne'

theorem a_pos : 0 < K.a :=
  div_pos (add_pos (mul_pos K.Ap K.hu) K.hD) K.hL

theorem a_lt : K.a < 2 := by
  rw [a, div_lt_iff₀ K.hL, K.D_eq]
  linarith only [K.L_big]

theorem small : K.τ * K.a < 1 := by
  linarith only [K.half, mul_lt_mul_of_pos_left K.a_lt K.wt]

theorem R₀_eq : K.R₀ * K.D = K.z * (K.A - K.τ * K.a) := div_mul_cancel₀ _ K.hD.ne'

theorem T_eq : K.D * K.T = K.z * (1 - K.τ * K.a) + K.e * K.p + K.τ * K.d * K.D := by
  have h := K.R₀_eq
  unfold T R e D
  unfold D at h
  linarith only [h]

theorem T_pos : 0 < K.T := by
  apply pos_of_mul_pos_right _ K.hD.le
  rw [K.T_eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos K.zp (sub_pos.mpr K.small)) (mul_nonneg K.he K.hp.le))
    (mul_nonneg (mul_nonneg K.wt.le K.hd) K.hD.le)

theorem R_pos : 0 < K.R := lt_of_le_of_lt K.he (sub_pos.mp K.T_pos)
theorem f_pos : 0 < K.f :=
  mul_pos (mul_pos K.Ap K.hC) (sub_pos.mpr (K.pl.trans K.middle.1))

theorem f_eq : K.f = K.A * K.C * K.w + K.τ * K.A * K.C * K.u := by
  unfold f h w
  ring

/-- The unscaled polynomial has the prescribed tangent at z. -/
theorem R_eq : K.R * K.L * K.D = K.z * (K.A * (K.z - K.h) - K.τ * K.D) + K.δ * K.D := by
  have ht := K.R₀_eq
  have ha := K.a_eq
  unfold R h δ
  unfold L at ha ⊢
  linear_combination (K.z - 1) * ht - K.z * K.τ * ha

theorem delta_eq : K.z * K.Δ =
    K.D * (K.x * (K.R + K.δ) - K.z * K.p * K.T) := by
  have h := K.R₀_eq
  have ht := K.T_eq
  unfold Δ R δ r e L D C
  unfold D at h
  unfold D e at ht
  linear_combination -K.x * h + K.z * K.p * ht

theorem base : 0 ≤ K.A * K.C * K.w - (K.r - K.e * K.p^2) := by
  linarith only [K.residual, mul_nonneg K.he (sq_nonneg K.p), mul_pos K.hp K.hg]

theorem delta_min : 0 ≤ K.f + K.Δ := by
  have h₁ := mul_nonneg (sub_pos.mpr K.small).le K.hr
  have h₂ := mul_nonneg (mul_pos K.wt K.a_pos).le (mul_nonneg K.he K.xp.le)
  have h₃ := mul_nonneg (mul_pos (mul_pos K.wt K.hC) K.hD).le K.hd
  have h₄ := mul_pos (mul_pos K.wt K.Ap) (mul_pos K.hC K.hu)
  rw [K.f_eq, K.residual]
  unfold Δ
  have h₅ := K.hr
  unfold r at h₁ h₅ ⊢
  unfold e at h₂ ⊢
  linarith only [h₁, h₂, h₃, h₄, mul_pos K.hp K.hg, h₅]

end
end SPR.N5.FixedFirst.Frame
