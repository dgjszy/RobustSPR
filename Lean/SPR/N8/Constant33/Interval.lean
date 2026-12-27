import SPR.N8.Constant33.First
import SPR.N8.Constant33.Later

/-!
# A strict upper bound and two strict lower bounds on one residue
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem multiplier :
    R.step * ((R.p - R.y) / (R.y - R.h)) < (R.p - R.n) / (R.n - R.h) := by
  have hy := H.yj.trans H.jp
  have hn := H.hn
  have hh := hn.trans H.ny
  have h₁ : (R.δ - R.n) / (R.δ - R.y) < (R.p - R.n) / (R.p - R.y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.yδ) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr (H.pδ))]
  have h₂ : (R.y - R.k) / (R.n - R.k) < (R.y - R.h) / (R.n - R.h) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.kn) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr H.ny) (sub_pos.mpr H.kh)]
  have h₃ : R.step * ((R.p - R.y) / (R.y - R.h)) < (R.p - R.n) / (R.n - R.h) := by
    have h₄ := mul_lt_mul_of_pos h₁ h₂ (div_pos (sub_pos.mpr H.nδ) (sub_pos.mpr H.yδ))
      (div_pos (sub_pos.mpr hh) (sub_pos.mpr hn))
    refine (mul_lt_mul_of_pos_right h₄ (div_pos (sub_pos.mpr hy) (sub_pos.mpr hh))).trans_eq ?_
    have h₅ := sub_pos.mpr hy
    have h₆ := sub_pos.mpr hh
    field_simp
  exact h₃

theorem lower_bound (h : R.Level) :
    R.D * R.I < R.residue * R.P / ((R.P + R.g) * R.g) := by
  apply (H.flat_y_price h).trans
  rw [single_sub (R := R) H.hy.ne H.hpt.ne]
  have he := mul_lt_mul_of_pos_left H.multiplier
    (div_pos H.residue_pos (sub_pos.mpr H.hpt))
  rw [show R.P + R.g = R.p - R.h by unfold Frame.P Frame.g; ring]
  unfold Frame.P Frame.g
  rw [← neg_sub R.p R.h, ← neg_sub R.y R.h, neg_mul_neg]
  convert he using 1 <;> rw [div_mul_eq_div_div] <;> ring

theorem slope_bound (h : R.Level) :
    R.Ξ * ((R.z - R.g) * (R.E - R.g)) < R.residue := by
  have h₀ := sub_lt_sub (H.single_x h) (H.single_v h)
  rw [single_sub (R := R) H.vh.ne' H.h1.ne'] at h₀
  rw [show R.z - R.g = R.h - 1 by unfold Frame.z Frame.g; ring,
    show R.E - R.g = R.h - R.v by unfold Frame.E Frame.g; ring]
  rw [lt_div_iff₀ (mul_pos (sub_pos.mpr H.h1) (sub_pos.mpr H.vh))] at h₀
  apply lt_of_mul_lt_mul_left _ H.mp.le
  unfold Frame.m at *
  linarith only [h₀]

theorem upper_bound (h : R.Level) :
    R.residue * (R.P + R.E) / ((R.E - R.g) * (R.P + R.g)) < R.V := by
  have h₀ := div_lt_div_of_pos_left H.Op H.γp H.gn
  have h₁ : R.O / R.n < R.O * R.Y / R.γ :=
    h₀.trans (div_lt_div_of_pos_right (lt_mul_of_one_lt_right H.Op H.Y1) H.γp)
  have h₂ := sub_lt_sub (H.single_v h) (h₁.trans (H.p_below h))
  rw [single_sub (R := R) H.hpt.ne H.vh.ne', ← neg_sub R.p R.h,
    ← neg_sub R.p R.v, mul_neg, mul_neg, neg_div_neg_eq] at h₂
  rw [show R.P + R.E = R.p - R.v by unfold Frame.P Frame.E; ring,
    show R.P + R.g = R.p - R.h by unfold Frame.P Frame.g; ring,
    show R.E - R.g = R.h - R.v by unfold Frame.E Frame.g; ring]
  apply h₂.trans_eq
  have hn := H.np
  unfold Frame.V Frame.z
  field_simp

end Valid

end
end SPR.N8.Tail33
