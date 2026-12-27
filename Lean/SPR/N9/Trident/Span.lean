import SPR.N9.Trident.Pole

/-!
# A global slope bound from the two inner coefficients of one width
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)

open Spaced


def slack := B.y + (1 - I.ζ) * B.v - I.ζ * I.Ω

theorem balance :
    B.D.coeff 2 + (B.y + B.v) * B.D.coeff 3 + I.ω * ((B.x - B.v) * (B.v - I.β)) =
      I.ω * (I.ρ * B.u - (1 - I.ζ) * ((B.y + B.v) * (B.u - I.ρ) + I.ρ * B.u + B.v ^ 2)-
        slack I * (B.y + I.ρ - B.u)) := by
  rw [quadratic,cubic,slack,Interp.fee]
  ring

/-- The span inequality holds without a restriction on y/v or on the sign of the
linear coefficient of the residual quadratic. -/
theorem span : B.y - B.v + 2 * B.v * (1 - I.ζ) < I.ζ * (I.Ω - B.v) := by
  by_contra! hn
  have hs : 0 ≤ slack I := by unfold slack; linarith only [hn]
  have hp : B.y - B.v < I.ζ * I.Ω := by
    linarith only [I.second,I.bp,B.vx,mul_pos I.zp I.rp,mul_lt_mul_of_pos_left B.uv I.zp,
      mul_le_of_le_one_left B.vpos.le I.z1]
  have hh : (B.x - B.v) * (B.v - I.β) ≤ I.ρ * B.u := by
    have hc := mul_nonneg (sub_nonneg.mpr I.z1)
      (add_nonneg (add_nonneg (mul_nonneg (add_pos B.ypos B.vpos).le
        (sub_nonneg.mpr (small I).le)) (mul_pos I.rp B.upos).le) (sq_nonneg B.v))
    have hd := mul_nonneg hs (show 0 ≤ B.y + I.ρ - B.u by linarith only [B.uy,I.rp])
    apply le_of_mul_le_mul_left _ I.wp
    linarith only [balance I,B.dw.coeff 2,mul_nonneg (add_pos B.ypos B.vpos).le
      (B.dw.coeff 3),mul_nonneg I.wp.le hc,mul_nonneg I.wp.le hd]
  have hc := I.charge
  unfold Interp.fee at hc
  linarith only [hc,mul_lt_mul_of_pos_right hp (mul_pos I.rp B.upos),
    mul_le_mul_of_nonneg_left hh (sub_pos.mpr B.vy).le]

end
end SPR.N9.Trident

