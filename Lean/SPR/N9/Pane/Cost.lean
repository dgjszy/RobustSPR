import SPR.N9.Pane.Price
import SPR.N9.Pane.Peak

/-!
# Bounds for both total payments, retaining the product F H
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

def due (G : Geometry) (σ : ℝ) := G.δ+G.V+G.m*G.F*G.ψ σ

theorem due_pos (G : Geometry) (σ : ℝ) : 0 < due G σ :=
  add_pos_of_pos_of_nonneg (add_pos G.δp G.Vp)
    (mul_nonneg (mul_pos G.mp G.Fp).le (le_max_left _ _))

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem psi : Hi r.psi (G.m*G.ψ σ) := by
  have hi := h.i.times 3
  have hp := h.peak.times 2
  norm_num only [Nat.cast_ofNat] at hi hp
  have hu := (h.D.mul (hiPart Hi.one hi)).div h.rho
    (lt_of_lt_of_le (by decide : 0 < unit) (le_max_left _ _))
  have hl := (h.d.mul h.b).mul (lowPenalty h.i G.ip)
  have hm := (h.M.mul (hiPart hp Lo.one)).add hu
  exact (hiPart hm hl).to (mul_nonneg G.mp.le (le_max_left _ _)) (net_charge G σ)

theorem pay : Hi r.pay (due G σ) := by
  have he : due G σ = G.V+G.δ+G.m*G.ψ σ*G.F := by unfold due; ring
  rw [he]
  exact (h.e.add h.D).add (h.psi.mul h.F)

theorem allPay : Hi r.allPay (G.H*due G σ) := by
  rw [mul_comm]
  apply (h.pay.mul h.H).best
  rw [show due G σ*G.H = G.H*(G.δ+G.V)+G.m*G.ψ σ*(G.F*G.H) by unfold due; ring]
  exact (h.H.mul (h.D.add h.e)).add (h.psi.mul h.FH)

end Fits
end
end SPR.N9.Pane
