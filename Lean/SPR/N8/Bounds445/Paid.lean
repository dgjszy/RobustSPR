import SPR.N8.Bounds445.SecondCost

/-!
# Four consequences of the second payment, including the ratio at J
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem lOne (G : Geometry) : G.l₀ ≤ 1 := by
  unfold Geometry.l₀
  linarith only [mul_nonneg (sub_nonneg.mpr G.b1.le) (sub_nonneg.mpr G.J1.le)]

theorem fee₀ (P : Profile) : 1/P.G.i ≤ secondFee P := by
  rw [secondFee,div_le_div_iff₀ P.G.ip (mul_pos P.G.ip P.G.zp)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (zi P.G) P.G.ip.le

theorem paid₀ (P : Profile) :
    totalPaid P ≤ P.G.i * (P.G.H*P.roof) := by
  have hh := (mul_le_mul_of_nonneg_right (fee₀ P) (paidN P)).trans (price₂ P)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ P.G.ip,mul_comm] at hh
  exact hh

include h

theorem per (hp : b.pos = true) : Lo b.per (charged P) :=
  (h.valueB hp).mul h.correction.square

theorem paid (hp : b.pos = true) : Lo b.paid (totalPaid P) :=
  (h.per hp).mul h.el.square

theorem chargeLo : Lo b.charge (secondFee P) :=
  ((Lo.one.div h.I P.G.ip).to (fee₀ P)).best
    ((h.I.comp P.G.i1.le).div (h.I.mul h.Z) (mul_pos P.G.ip P.G.zp))

theorem ceiling (R : Ready b) : Hi b.ceiling (P.G.H*P.roof) := h.H.mul (h.roof R)

theorem jUpper (R : Ready b) (hp : b.pos = true) : Hi b.jUpper P.G.J := by
  have ht := (h.ceiling R).cross (h.chargeLo.mul (h.per hp)) (sq_nonneg P.G.l₀)
    (pow_le_one₀ P.G.lp'.le (lOne P.G)) (by
      apply le_trans _ (price₂ P)
      unfold totalPaid
      exact le_of_eq (by ring))
  have hh : val b.b ≤ P.G.l₀ := h.b.le.trans
    (le_add_of_nonneg_right (mul_pos (sub_pos.mpr P.G.b1) P.G.Jpos).le)
  apply ((hiRoot P.G.lp'.le ht).sub (Lo.self b.b) hh).cross
    ((Hi.self b.b).comp (h.b.le.trans P.G.b1.le)) P.G.Jpos.le P.G.J1.le
  unfold Geometry.l₀
  linarith only [mul_nonneg (sub_nonneg.mpr h.b.le) (sub_nonneg.mpr P.G.J1.le)]

theorem hLow (R : Ready b) (hp : b.pos = true) :
    Lo (quot (down b.charge b.paid) b.roof) P.G.H :=
  lower (h.chargeLo.mul (h.paid hp)) (h.roof R) P.G.Hp.le (price₂ P)

theorem zLow (R : Ready b) (hp : b.pos = true) :
    Lo (quot (down (unit-b.I) b.paid) (high b.I b.ceiling)) P.G.z :=
  lower ((h.I.comp P.G.i1.le).mul (h.paid hp)) (h.I.mul (h.ceiling R)) P.G.zp.le
    ((cleared P).trans_eq (by ring))

theorem iLow (R : Ready b) (hp : b.pos = true) :
    Lo (quot b.paid b.ceiling) P.G.i :=
  lower (h.paid hp) (h.ceiling R) P.G.ip.le (paid₀ P)

end Fits

end
end SPR.N8.Bounds445
