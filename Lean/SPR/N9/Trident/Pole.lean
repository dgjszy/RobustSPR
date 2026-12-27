import SPR.N9.Spaced.Joint

/-!
# The linear coefficient controls the relative pole
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)

open Spaced


theorem harmonic : I.ρ * (B.u + B.v) < B.u * B.v := by
  have h := B.dw.coeff 1
  rw [linear] at h
  have hh := nonneg_of_mul_nonneg_right h I.wp
  unfold Interp.fee at hh
  apply lt_of_mul_lt_mul_left _ (mul_pos I.zp I.po).le
  linarith only [hh,mul_pos (mul_pos I.bp B.xpos) B.ypos,
    mul_pos (mul_pos (mul_pos I.zp I.rp) B.upos) B.vpos]

theorem half : 2 * I.ρ < B.v := by
  apply lt_of_mul_lt_mul_right _ B.upos.le
  linarith only [harmonic I,mul_lt_mul_of_pos_left B.uv I.rp]

theorem small : I.ρ < B.u := by
  apply lt_of_mul_lt_mul_right _ B.vpos.le
  linarith only [harmonic I,mul_pos I.rp B.upos]

theorem cubic :
    B.D.coeff 3 = I.ω * (I.ζ * (I.Ω + B.u + B.v - I.ρ) - (I.β + B.x + B.y)) := by
  have e (t : ℝ) := (eval_eq_sum_range' (x := t) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)).symm.trans (I.gap t)
  norm_num [Finset.sum_range_succ,Layout.U,Layout.V] at e
  linarith only [e 1,e (-1),e 2,e (-2)]

theorem quadratic : B.D.coeff 2 =
    I.ω * (B.x * B.y + I.β * (B.x + B.y) - I.ζ * B.u * B.v-
      I.ζ * (I.Ω - I.ρ) * (B.u + B.v) + I.fee) := by
  have e (t : ℝ) := (eval_eq_sum_range' (x := t) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)).symm.trans (I.gap t)
  norm_num [Finset.sum_range_succ,Layout.U,Layout.V] at e
  unfold Interp.fee
  linarith only [e 0,e 1,e (-1),e 2,e (-2)]

end
end SPR.N9.Trident

