import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Charge

/-!
# Price paid at the upper odd root and the bound on V
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem late (h : Fits A b) : Hi b.late (1 + A.e * (A.κ + A.N)) :=
  Hi.one.add (h.E.mul (h.L.add h.N))

theorem span (h : Fits A b) : Lo b.span ((1 - A.κ) * (1 - A.N)) :=
  (h.L.comp A.κ1.le).mul (h.N.comp A.N1.le)

theorem liftU (h : Fits A b) : Lo b.liftU (A.u / (1 + A.u)) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (nn b.u)
  apply ((Lo.self b.u).div (Hi.one.add (Hi.self b.u)) hp).to
  rw [div_le_div_iff₀ hp (add_pos zero_lt_one A.up)]
  linarith only [h.u.le]

theorem lambda (h : Fits A b) : Lo b.lambda A.Λ := by
  have hp := add_pos zero_lt_one (mul_pos A.ep (add_pos A.κp A.Np))
  apply (((h.liftU.mul h.weight).mul h.span).div (h.S.mul h.late) (mul_pos A.σp hp)).to
  rw [A.Λ_eq]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem limitT (h : Fits A b) : Hi b.limitT A.V :=
  (h.lambda.comp A.Λ1.le).ratio (Lo.one.add h.lambda) A.Vp.le A.V1.le A.T0.le

theorem tighten (h : Fits A b) : Fits A b.tighten := by
  have ht := h.T.best h.limitT
  have hd := h.D.best (ht.to A.Dp.le A.DV.le)
  exact { h with T := ht, D := hd, X := h.X.best (hd.to A.Xp.le A.XD.le) }

end Fits

end
end SPR.N8.Bounds566
