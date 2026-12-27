import SPR.N8.Bounds445.Table
import SPR.N8.Bounds445.First
import SPR.N8.Bounds445.MassBounds

/-!
# Upper mass bounds from the terminal residual and the first two poles
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem upperV (P : Profile) :
    P.V * ((1+P.r)*P.G.J*P.G.δ) ≤
      P.lam₀ * P.G.i * (P.G.F*P.G.m*(P.G.k^2*(P.M*P.n))) := by
  rw [s]
  apply le_of_mul_le_mul_right _ P.G.up
  have hh : P.G.δ * P.G.u = P.G.t := div_mul_cancel₀ _ P.G.up.ne'
  have he : P.G.F * P.G.m * P.G.u = P.G.U := by
    rw [mul_assoc,mu₀]
    exact div_mul_cancel₀ _ P.G.bp.ne'
  calc
    _ = P.V * P.G.s * P.G.t * P.G.J := by
      rw [mul_assoc _ _ P.G.u,mul_assoc _ P.G.δ,hh]
      ring
    _ ≤ _ := by
      apply le_trans P.upperV
      exact le_of_eq (by rw [← he]; ring)

theorem residualV (P : Profile) {x y : ℝ} (hx : P.up ≤ x) (hy : y ≤ P.M)
    (hy' : x ≤ y) : P.V ≤ P.residual + x^2 - (y-x)^2 := by
  have hu : P.U ≤ x := (le_max_left _ _).trans hx
  unfold Profile.residual
  linarith only [mul_le_mul_of_nonneg_left hu P.Mp.le,
    pow_le_pow_left₀ (sub_nonneg.mpr hy') (sub_le_sub hy le_rfl) 2]

include h

theorem late (V : Conditions P) : Hi b.late P.late := by
  have hn := (h.table V.trace.some).mul (mixHi h.I h.M P.G.i1.le P.M1.le)
  exact hn.div (Lo.one.add (h.r.mul (h.M.comp P.M1.le)))
    (Nat.add_pos_left (by decide : 0 < unit) _)

theorem scale (V : Conditions P) : Hi b.scale (P.late*(P.M+P.G.U)) :=
  (h.late V).mul (h.M.add h.wide)

theorem terminalCost (V : Conditions P) : Hi b.terminalCost P.residual :=
  (h.L.mul (h.scale V)).to P.residual_pos (P.terminal.trans_eq (mul_assoc _ _ _))

theorem terminalV (V : Conditions P) : Hi b.terminalV P.V := by
  let x := val b.U
  let y := max x P.M
  have hx : P.U ≤ x := (le_max_left _ _).trans h.U.le
  have hg : Lo (b.m-b.U) (y-x) :=
    cutLo h.m (Hi.self b.U) (sub_nonneg.mpr (le_max_left _ _))
      (sub_le_sub (le_max_right _ _) le_rfl)
  refine cutHi ((h.terminalCost V).add (Hi.self b.U).square) hg.square P.Vp.le ?_
  rcases max_choice x P.M with he|he
  · have hs : y = x := he
    rw [hs,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    change P.V ≤ P.residual+x^2
    unfold Profile.residual
    linarith only [sq_nonneg (P.M-x),mul_le_mul_of_nonneg_left hx P.Mp.le]
  · exact residualV _ h.U.le he.le (le_max_left _ _)

theorem massHi : Hi b.massHi P.V :=
  upper ((h.L.mul h.I).mul ((h.cost.mul h.mh).mul (h.K.square.mul (h.M.mul h.N))))
    (((Lo.one.add h.r).mul h.j).mul h.d) h.V (upperV _)

theorem vTop (V : Conditions P) : Hi b.vTop P.V := (h.terminalV V).best h.massHi

end Fits

end
end SPR.N8.Bounds445
