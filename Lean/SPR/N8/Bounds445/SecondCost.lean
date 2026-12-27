import SPR.N8.Bounds445.SecondValue
import SPR.N8.Bounds445.Roof

/-!
# Terminal multiplier bounds from cancellation of the second price
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

def fullPrice (P : Profile) := (1-P.G.b+P.r)*P.g P.G.b*P.G.l₀/P.G.i
def secondFee (P : Profile) := (1-P.G.i)/(P.G.i*P.G.z)
def charged (P : Profile) := P.g P.G.b*Shape.correction P.G^2
def totalPaid (P : Profile) := charged P*P.G.l₀^2

theorem chargedN (P : Profile) : 0 ≤ charged P := mul_nonneg (P.gp _) (sq_nonneg _)
theorem paidN (P : Profile) : 0 ≤ totalPaid P := mul_nonneg (chargedN P) (sq_nonneg _)

theorem price₂ (P : Profile) : secondFee P * totalPaid P ≤ P.G.H * P.roof := by
  unfold secondFee totalPaid charged
  linarith only [P.price_b]

theorem cleared (P : Profile) :
    (1-P.G.i) * totalPaid P ≤ P.G.i * P.G.z * (P.G.H*P.roof) := by
  rw [mul_comm (P.G.i * P.G.z),← div_le_iff₀ (mul_pos P.G.ip P.G.zp),← div_mul_eq_mul_div]
  exact price₂ _

theorem paid₂ (P : Profile) :
    fullPrice P * Shape.correction P.G^2 ≤ P.lam₀*(P.G.m*P.roof) := by
  rw [fullPrice,div_mul_eq_mul_div,div_le_iff₀ P.G.ip]
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr P.G.i1) P.G.lp')
  have he := mul_le_mul_of_nonneg_right (cleared P)
    (add_pos (sub_pos.mpr P.G.b1) P.rpos).le
  unfold totalPaid charged at he
  linear_combination he + P.G.i*P.G.z*P.roof*Early445.ht P +
    P.G.i*P.roof*P.G.m*P.G.l₀*(χz P) - P.G.i*P.roof*P.G.m*P.G.l₀*(lam P)

theorem paid₁ (P : Profile) :
    fullPrice P * ratioX P.G^2 ≤ P.lam₀*(P.G.b*(P.G.u*P.roof)) := by
  have hh := mul_le_mul_of_nonneg_right (paid₂ P) (sq_nonneg P.G.u)
  rw [Shape.correction_eq,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (sq_pos_of_pos P.G.up).ne']
    at hh
  apply hh.trans
  rw [← mu₀ P.G]
  exact le_of_eq (by ring)

include h

theorem full (hp : b.pos = true) : Lo b.full (fullPrice P) :=
  ((((h.B.comp P.G.b1.le).add h.r).mul (h.valueB hp)).mul h.el).div h.I P.G.ip

theorem fromB₁ (hp : b.pos = true) (R : Ready b) : Lo b.fromB₁ P.lam₀ :=
  lower ((h.full hp).mul h.gainB.square) (h.B.mul (h.money R)) P.lamp.le (paid₁ P)

theorem fromB₂ (hp : b.pos = true) (R : Ready b) : Lo b.fromB₂ P.lam₀ :=
  lower ((h.full hp).mul h.correction.square) (h.mh.mul (h.roof R)) P.lamp.le (paid₂ P)

end Fits

end
end SPR.N8.Bounds445
