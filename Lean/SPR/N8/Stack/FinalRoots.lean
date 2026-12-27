import SPR.N8.Stack.FrameBasic
import SPR.N8.Stack.Account

/-!
# Both remaining root estimates in the tested coordinates
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem reach_mean (bound : B.area < (B.J - B.H) * B.D₀) :
    B.rad * (1 + (1 - B.frame.y) / 2) ≤ B.Λ := by
  have hp := sub_pos.mpr B.frame.yt
  refine (mul_le_mul_of_nonneg_right B.rj (show 0 ≤ 1+(1-B.frame.y)/2 by positivity)).trans ?_
  rw [B.fy]
  have hx := sub_pos.mpr B.xj'
  field_simp
  linarith only [mul_lt_mul_of_pos_right B.gap hx,mul_pos (sub_pos.mpr B.hj')
    (show 0 < B.J-2*B.X by linarith only [B.farJ bound,B.xH])]

theorem extra (bound : B.area < (B.J - B.H) * B.D₀) :
    B.frame.I ≤ 4 * B.frame.s * (B.frame.V / (1 + (1 - B.frame.y) / 2)) ^ 2 := by
  have hh := B.Hp
  have hx := B.Xp
  have hf := B.fp
  have hi := B.ii
  have hr := B.rp
  have he := sub_pos.mpr B.frame.yt
  let q := 1+(1-B.frame.y)/2
  have hp : 0 < q := by unfold q; positivity
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hr hp).le (B.reach_mean bound) 2) (mul_pos (mul_pos hi hh) hx).le
  have hu : B.I*B.H*B.X*q^2 < 4*B.V^2*B.F := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg B.rad)
    rw [mul_pow] at ht
    linarith only [ht,B.deposit_bound]
  rw [B.fv]
  change B.I/B.F ≤ 4*(B.X/B.H)*(B.V/B.X/q)^2
  field_simp
  linarith only [hu]

theorem mass : B.frame.W ≤ B.frame.V * (B.frame.s + 1 / B.frame.d) := by
  rw [B.fv]
  change B.W/B.F ≤ B.V/B.X*(B.X/B.H+1/(B.H/(B.J-B.X)))
  have hx := B.Xp
  have hh := B.Hp
  have hf := B.fp
  have hu := sub_pos.mpr B.xj'
  field_simp
  linarith only [B.lam]

theorem high : B.frame.R < B.frame.W := by
  rw [B.fr]
  exact div_lt_div_of_pos_right B.hw' B.fp

theorem edge : B.frame.q < B.frame.G := by
  rw [B.fq]
  exact div_lt_div_of_pos_right (sub_lt_sub_right B.xγ A.d) B.fp

theorem remote : B.frame.G < B.frame.W :=
  div_lt_div_of_pos_right (sub_lt_sub_right
    (B.γG.trans (B.GN.trans A.Nn)) A.d) B.fp

end Model

end
end SPR.N8.Stack
