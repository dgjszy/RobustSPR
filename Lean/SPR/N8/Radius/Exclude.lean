import SPR.N8.Radius.Normalize
import SPR.N8.Radius.Final

/-!
# Sharp harmonic radius at the two late contacts
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

theorem exclude {g n : ℝ} (D : Payments P.toFrame g n) (hl : P.j * P.t < P.h * P.l) :
    False := by
  have B := budgetOf P D.small hl
  obtain ⟨ha,hℓ,_⟩ := needed P D.small B
  have hu := amplitude B D ha hℓ
  have hs := finalBound P B ha hℓ
  unfold cost at hs
  have hx := mul_le_mul_of_nonneg_right hu
    (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr P.Ap)) (zero_lt_one.trans P.Ap)) B.positive).le
  linarith only [hx,hs,normalized P D B]

theorem noPayments {F : Frame} {g n : ℝ} (D : Payments F g n) (hl : F.m * F.p < F.h * F.l) :
    False := by
  obtain ⟨P,hp⟩ := F.obtain_point
  subst F
  exact exclude P D ((mul_lt_mul P.jm P.tp.le P.pos P.pm'.le).trans hl)

end
end SPR.N8.Radius
