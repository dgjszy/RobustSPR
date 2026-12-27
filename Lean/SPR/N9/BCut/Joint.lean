import SPR.N9.BCut.Normalize
import SPR.N9.BCut.Account

/-!
# The true derivative and the same reversed gain close the second-row estimate
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open BCut

def residual := L.ptr L.d / L.ptr L.h * L.flip.amp

theorem residual_pos : 0 < L.residual :=
  mul_pos (div_pos L.dp' L.hp') L.flip.amp_pos

theorem b_price :
    L.surplus < L.residual *
      (L.x L.ρ / L.x L.η * (L.x L.s * L.x L.π / L.x L.c) / (1 + L.lag)) := by
  have h := mul_lt_mul_of_pos_left L.amp_est L.residual_pos
  rw [lag,← add_sub_assoc]
  refine lt_of_eq_of_lt ?_ h
  rw [← L.product_eq,residual,ptr,ptr]
  ring

/-- No sign of q-o is required. All b contributions are from the actual second row. -/
theorem second_charge :
    (1 + L.lag) * L.denom_b < L.residual * (L.x L.b / (L.x L.b - L.x L.η)) *
      (L.Z * (2 + L.Z / (L.x L.b - L.x L.η))) := by
  have hs := L.xbξ.trans L.xξs
  have hp := L.xbξ.trans L.xξπ
  have ht := tangent (sub_pos.mpr L.xηb) (sub_pos.mpr L.xbc) (sub_pos.mpr hs)
    (sub_pos.mpr hp) (show L.x L.s - L.x L.b < L.Z by linarith only [L.sZ])
    (by linarith only [L.πZ]) L.b_chart
  exact (charge L.xρp L.xρη L.xηb L.xbc hs hp (add_pos one_pos L.lag_pos) L.residual_pos
    L.strip_chart L.b_price).trans (mul_lt_mul_of_pos_left ht
      (mul_pos L.residual_pos (div_pos L.xbp (sub_pos.mpr L.xηb))))

end
end SPR.N9.Residues.Row
