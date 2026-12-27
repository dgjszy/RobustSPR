import SPR.N8.Bounds445.Weight
import SPR.N8.Bounds445.FirstValue
import SPR.N8.Bounds445.Roof

/-!
# The first price rules out the empty marker and bounds the second coordinate
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

include h

theorem firstCost (V : Conditions P) : Lo b.firstCost (P.G.u*P.roof) := by
  have hp := (h.I.comp P.G.i1.le).div h.I P.G.ip
  have hf := (h.gainX.square.mul h.gainY).div h.A P.G.ap
  apply (((hp.mul h.fraction).mul h.weight).mul (hf.mul h.valueA)).to
  have hh := P.price_a V.touch
  have ha := P.G.ap
  conv_lhs => rhs; rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc _ _ P.G.a,div_le_iff₀ ha]
  linarith only [hh]

theorem feasible (V : Conditions P) (R : Ready b) : b.firstCost ≤ b.money :=
  (h.firstCost V).ok (h.money R)

theorem floorB (V : Conditions P) (R : Ready b) :
    Lo (max (quot (down b.firstCost b.ml) b.roof) (quot b.firstCost b.roof-b.T)) P.G.b := by
  have h₁ := lower (h.firstCost V) (h.roof R) P.G.up.le le_rfl
  refine (lower ((h.firstCost V).mul h.ml) (h.roof R) P.G.bp.le ?_).best
    (cutLo h₁ h.T P.G.bp.le ?_)
  · rw [mul_right_comm,mul_comm P.G.u P.G.m,mu₀]
  · unfold Geometry.u
    linarith only [mul_pos P.G.bp P.G.tpos]

end Fits

end
end SPR.N8.Bounds445
