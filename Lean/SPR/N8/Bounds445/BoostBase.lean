import SPR.N8.Bounds445.MassBounds

/-!
# Estimating the slope of the roof with either sign of U
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem slopeEq (P : Profile) :
    2*P.G.P P.Q.σ = 2*P.G.k + P.G.v*(1-P.G.J/P.n) + 2*P.G.t*(P.U/P.V) := by
  have hh : P.U/P.V = 1+P.Q.e := mul_div_cancel_right₀ _ P.Vp.ne'
  rw [hh, Geometry.P,Shape.σ,Geometry.v,Geometry.J,Profile.n]
  have hy := P.G.yp
  have hj := P.G.jp
  field_simp
  ring

theorem coarse (P : Profile) :
    2*P.G.P P.Q.σ ≤ 2*P.G.k+P.G.v+2*P.G.t*(P.U/P.V) := by
  rw [slopeEq]
  linarith only [mul_pos P.G.vp (div_pos P.G.Jpos P.np)]

theorem negBase (P : Profile) (hu : P.U ≤ 0) :
    2*P.G.P P.Q.σ ≤ 2*P.G.k+P.G.v := by
  linarith only [coarse P,mul_nonpos_of_nonneg_of_nonpos P.G.tpos.le
    (div_nonpos_of_nonpos_of_nonneg hu P.Vp.le)]

theorem massBase (P : Profile) :
    2*P.G.P P.Q.σ ≤ 2*P.G.k+P.G.v+2*(P.G.t/Real.sqrt P.V) := by
  have hv := Real.sqrt_pos.mpr P.Vp
  have hh : P.U/P.V ≤ 1/Real.sqrt P.V := by
    rw [div_le_div_iff₀ P.Vp hv,one_mul]
    exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le P.variance) hv.le).trans_eq
      (Real.mul_self_sqrt P.Vp.le)
  linarith only [coarse P,mul_le_mul_of_nonneg_left hh P.G.tpos.le,
    show P.G.t*(1/Real.sqrt P.V) = P.G.t/Real.sqrt P.V by ring]

theorem posBase (P : Profile) (hx : 0 < P.xp) :
    2*P.G.P P.Q.σ ≤ 2+2*(P.G.v/P.xp) := by
  have hu : P.U = P.n*P.xp := by
    have he := P.ux
    rcases max_choice P.U 0 with hh|hh
    · exact hh.symm.trans he
    · unfold Profile.up at he
      linarith only [hh,he,mul_pos P.np hx]
  have he : P.G.t*(P.U/P.V)*P.xp ≤ P.G.v*(P.G.J/P.n) := by
    have ht := P.G.Jpos
    have hn := P.np
    have hv := P.Vp
    unfold Geometry.v
    field_simp
    have hh := mul_le_mul_of_nonneg_left P.variance P.G.tpos.le
    rw [hu] at hh ⊢
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_right P.xp1
    (mul_nonneg P.G.vp.le (sub_nonneg.mpr ((div_le_one P.np).mpr P.Jn.le)))
  have hk := mul_le_mul_of_nonneg_right P.G.kl.le hx.le
  apply le_of_mul_le_mul_right _ hx
  rw [slopeEq,add_mul 2, mul_assoc 2 (P.G.v/P.xp),div_mul_cancel₀ _ hx.ne']
  linarith only [hh,hk,he,mul_le_of_le_one_right P.G.vp.le
    ((div_le_one P.np).mpr P.Jn.le)]

end Fits

end
end SPR.N8.Bounds445
