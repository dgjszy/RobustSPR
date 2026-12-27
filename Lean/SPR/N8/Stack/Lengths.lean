import SPR.N8.Stack.Frame

/-!
# The late mass bound from the two fixed quadratic factors
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem payment : (B.k * B.Λ) ^ 2 < B.rad ^ 2 := by
  rw [mul_pow,B.ks,B.sqla,B.sqrad,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos B.fp B.vp)]
  have he : B.H*B.K*B.U*B.W < B.F*B.V*B.R.val A.d := B.gain B.hm
  linarith only [he,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left B.xk B.Hp) (mul_pos B.up B.Wp)]

theorem paid' : B.k * B.Λ < B.J := by
  have h : B.k*B.Λ < B.rad := by nlinarith only [B.payment,B.rp]
  exact h.trans_le B.rj

theorem length : B.W * B.k ^ 2 < B.J := by
  have h := pow_lt_pow_left₀ B.paid' (mul_pos B.kp B.lap).le (by decide : 2 ≠ 0)
  rw [mul_pow,B.sqla] at h
  apply lt_of_mul_lt_mul_left _ B.jp.le
  linarith only [h,mul_lt_mul_of_pos_right B.upper (mul_pos B.Wp (sq_pos_of_pos B.kp))]

theorem lam : B.W * B.H * B.X < B.V * B.J * B.F := by
  have hh := B.length
  rw [B.ks,← mul_div_assoc,div_lt_iff₀ (mul_pos B.fp B.vp)] at hh
  linarith only [hh]

theorem lag : B.X / (B.J - B.X) * B.t = (B.Y - B.X) / (B.J - B.X) := by
  rw [div_mul_eq_mul_div,B.xt]
  unfold Y X
  ring_nf

theorem key :
    B.k * B.X / (B.J - B.k * B.X) < B.X / (B.Λ - B.X) := by
  have hv := (mul_lt_of_lt_one_left B.Xp B.kt).trans B.xj'
  rw [div_lt_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr B.xl)]
  linarith only [mul_lt_mul_of_pos_right B.paid' B.Xp]

end Model

end
end SPR.N8.Stack
