import SPR.N9.Residues.Unit
import SPR.N9.Residues.Unscale

/-!
# The physical reversal and the full quartic factor in the amplitude
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem Fq_pos : 0 < L.F.eval L.q := L.last false false L.nq
theorem yaj : 0 < L.raw L.j :=
  L.y_pos (L.ab.trans L.bj) (L.jδ.trans L.δq)
theorem yal : 0 < L.raw L.l := L.y_pos (L.ab.trans L.bl) (L.lm.trans L.mq)
theorem yad : 0 < L.raw L.d := L.y_pos (L.ab.trans L.bd) L.dq
theorem yah : 0 < L.raw L.h := L.y_pos (L.ab.trans L.bh) L.hq

theorem flip_high :
    L.flip.H₁.eval L.flip.q = L.a⁻¹ ^ 4 * L.F₁.eval L.a := by
  change (L.F₁.reflect 4).eval L.a⁻¹ = _
  rw [Windows.Data.inv_eval (L.ok.edge false true) (inv_pos.mpr L.ap),inv_inv]

theorem flip_low :
    L.flip.H.eval L.flip.a = L.q⁻¹ ^ 4 * L.F.eval L.q := by
  change (L.F.reflect 4).eval L.q⁻¹ = _
  rw [Windows.Data.inv_eval (L.ok.edge false false) (inv_pos.mpr L.qp),inv_inv]

/-- The a/q factor occurs four times, exactly cancelling the true reversal. -/
theorem amp_flip :
    L.flip.amp = L.raw L.l * L.F₁.eval L.a /
      (L.raw L.j * L.raw L.N * L.raw L.W₄ * L.raw L.π * L.raw L.ρ * L.F.eval L.q) := by
  unfold amp
  rw [L.flip_high,L.flip_low]
  change L.flip.raw L.j⁻¹ * L.flip.raw L.N⁻¹ * L.flip.raw L.W₄⁻¹ * L.flip.raw L.π⁻¹ *
    L.flip.raw L.ρ⁻¹ * _ / (L.flip.raw L.l⁻¹ * _) = _
  rw [L.y_flip (L.bp.trans L.bj),L.y_flip L.Np,L.y_flip (L.ok.zpos true true 3),
    L.y_flip (L.bp.trans L.bπ),L.y_flip (L.ap.trans L.aρ),L.y_flip (L.bp.trans L.bl)]
  exact invert_factors L.ap L.qp L.yaj L.yaN L.yaW L.yaπ L.yaρ L.yal L.Fq_pos _

end Row
end
end SPR.N9.Residues
