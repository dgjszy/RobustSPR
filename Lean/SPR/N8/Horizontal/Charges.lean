import SPR.N8.Horizontal.WeightBound
import SPR.N8.Horizontal.Derivatives
import SPR.N8.Horizontal.EarlyBound

/-!
# The interior test and first-order charge for the physical spectrum
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Infinity Projection

namespace Mapped

variable {S Q : ℝ[X]} {P : Data S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem paid {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < y + F.s * z) :
    P.weight F y z ≤ 2 * (F.f + F.h + F.k * (1 + F.u * F.v)) * (y + F.h * z) *
        (y + F.s * z) ^ 5 := by
  have hp := F.hp
  exact (p.weight_bound hy hz he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p.lead (by positivity)) (pow_nonneg he.le _))

theorem early : F.tangent C.N ≤ F.debit := by
  apply C.boundary
  have hh : 0 < 0+F.s*1 := by simpa using F.sp
  have hg := p.paid le_rfl zero_le_one hh
  simp only [mul_one,zero_add] at hg
  exact p.last.trans_le hg

theorem middle : F.square (F.k + F.s) 1 ≤
    F.ceiling (F.k + F.s) 1 + F.bill (F.k + F.s) 1 := by
  have hs := F.sp
  have hk := F.kp
  have h := add_pos hk hs
  have ht : 0 < F.k+F.s+F.s*1 := by positivity
  rw [p.identity ht.ne']
  apply add_le_add (C.ceiling h.le zero_le_one)
  have he := mul_le_mul_of_nonneg_left (p.paid h.le zero_le_one ht) (mul_nonneg h.le zero_le_one)
  exact he.trans_eq (by unfold Frame.bill; ac_rfl)

end Mapped

end
end SPR.N8.Horizontal
