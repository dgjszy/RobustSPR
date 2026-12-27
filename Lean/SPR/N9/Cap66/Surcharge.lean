import SPR.N9.Cap66.Large

/-!
# A one-sided fee from the physical quartic and the original coefficient bound
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

include S

theorem fee_limit : G.a*G.ℓ ≤ min G.R (21/25) := by
  have h : k G*G.ℓ ≤ 1 := by
    unfold k
    linarith only [G.l1,sq_nonneg (1-G.ℓ)]
  refine le_min ?_ ((mul_le_of_le_one_left G.lp.le (a1 S.toCoeffs).le).trans
    (Power66.ell S).le)
  linarith only [mul_lt_mul_of_pos_right (coefficient S) G.lp,mul_le_mul_of_nonneg_right h G.Rp.le]

theorem reduced_fee :
    4*G.V^2*G.B*(G.a*G.ℓ*G.V-1) ≤ G.V*toll G.R G.V := by
  have hh : 3*G.V^2*G.B ≤ G.R := by
    linarith only [third_paid S.toCoeffs,mul_nonneg G.vp.le S.h₃,
      ex S.toCoeffs,G.yp]
  let m := max 0 (excess G.R G.V)
  have ht : 0 ≤ m := le_max_left ..
  have hf : G.a*G.ℓ*G.V-1 ≤ G.V*m := by
    have hu : G.a*G.ℓ-1/G.V ≤ m :=
      (sub_le_sub (fee_limit S) (le_refl (1/G.V))).trans (le_max_right ..)
    have hz := mul_le_mul_of_nonneg_left hu G.vp.le
    rw [mul_sub,mul_one_div,div_self G.vp.ne'] at hz
    linarith only [hz]
  change _ ≤ G.V*(4*G.R/3*m)
  linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg (sq_nonneg G.V) G.Bp),
    mul_le_mul_of_nonneg_right hh (mul_nonneg G.vp.le ht)]

end
end SPR.N9.Cap66
