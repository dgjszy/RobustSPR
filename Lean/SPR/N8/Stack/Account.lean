import SPR.N8.Stack.Lengths

/-!
# The middle anchor retains the actual second even root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem ii : 0 < B.I := B.vp.trans B.vi

theorem deposit_bound : B.I * B.H * B.X * B.Λ ^ 2 < 4 * B.V ^ 2 * B.F * B.rad ^ 2 := by
  have hx := B.Xp
  have hc := B.Cp
  have he : B.C ≤ A.d-A.e := sub_le_sub_left A.ec.le _
  have hp : B.C ≤ A.d-A.p := sub_le_sub_left (A.pe.trans_lt A.ec).le _
  have hf : B.F ≤ A.d-A.s := sub_le_sub_left A.su.le _
  have hv := B.vp
  have hu := B.fp
  have hi := B.ii
  have hh := B.Hp
  have hl := B.up
  have hw := B.Wp
  have hk := B.xk
  have hr := B.rp
  have h₁ : B.C*B.C*B.F*B.I*(B.H*B.X)*B.U*B.W ≤
      (A.d-A.e)*(A.d-A.p)*(A.d-A.s)*B.I*(B.H*B.K)*B.U*B.W := by
    have h₂ := hc.trans_le he
    have h₃ := hc.trans_le hp
    have h₄ := hu.trans_le hf
    gcongr
  have h₂ : B.L.val A.d*B.rad^2*(B.V^2*B.F^2) ≥
      (A.d-A.e)*(A.d-A.p)*(A.d-A.s)*B.I*(B.H*B.K)*B.U*B.W := by
    rw [B.sqrad]
    exact B.center
  have h₃ : B.L.val A.d < 4*B.C^2 := B.near B.hm
  have h₄ := h₁.trans_lt (h₂.le.trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hr))
      (mul_pos (sq_pos_of_pos hv) (sq_pos_of_pos hu))))
  rw [B.sqla]
  apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos hc) hu).le
  linarith only [h₄]

theorem gap : B.J - B.H < B.Λ - B.J := by
  have he := sub_pos.mpr B.hj'
  have h : (B.J-B.H)^2 < (B.Λ-B.J)^2 := by
    refine lt_of_le_of_lt ?_ B.far
    rw [sq]
    exact mul_le_mul (sub_le_sub_left B.xH.le _) (sub_le_sub_left B.yh.le _) he.le
      (sub_pos.mpr B.xj').le
  nlinarith only [h,B.jl']

end Model

end
end SPR.N8.Stack
