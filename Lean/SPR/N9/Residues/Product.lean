import SPR.N9.Residues.BothEnds
import SPR.N9.Residues.Return

/-!
# Strict product inequality for the same ten physical rows
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def surplus := L.a / L.q * (1 / -L.raw L.r) * -L.raw L.z

theorem surplus_one : 1 < L.surplus := by
  have hr : -L.raw L.r = (L.a - L.r) / (L.q - L.r) := by
    rw [raw,← neg_div,neg_sub]
  have hz : -L.raw L.z = (L.z - L.a) / (L.z - L.q) := by
    rw [raw,← div_neg,neg_sub]
  rw [surplus,hr,hz,one_div,inv_div]
  exact origin_pays L.ap L.rp L.ra L.aq L.qz

theorem same_box :
    L.x L.h / L.x L.d * L.amp * L.flip.amp = L.surplus := by
  have hb : 0 < -L.raw L.r := neg_pos.mpr
    (div_neg_of_neg_of_pos (sub_neg.mpr L.ra) (sub_pos.mpr (L.ra.trans L.aq)))
  have hy : L.C.eval L.q < 0 := L.q₀.sign true
  have hq : L.X.eval L.q * L.F.eval L.q + L.q * L.C.eval L.q * L.H₁.eval L.q = 0 :=
    L.zero L.q₀ (by decide) (by decide)
  rw [L.amp_flip,L.x_eq,L.x_eq,mul_div_mul_left _ _ L.scale_pos.ne']
  exact amplitude_identity L.yaj L.yaN L.yaπ L.yaρ L.yac L.yad L.Ha_pos L.Fq_pos
    L.qp L.yaW hb hy.ne L.amp_rows hq

/-- A necessary strict inequality using both actual orientations. -/
theorem product_one : 1 < L.x L.h / L.x L.d * L.amp * L.flip.amp := by
  rw [L.same_box]
  exact L.surplus_one

end Row
end
end SPR.N9.Residues
