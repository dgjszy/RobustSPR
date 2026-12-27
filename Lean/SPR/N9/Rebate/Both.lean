import SPR.N9.Rebate.Bound
import SPR.N9.Rebate.Common

/-!
# Four joint bounds before the descent and fourth row tests
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem width_bound (g : L.preferred) :
    1 / L.x L.B < 1 / (1 + (L.x L.ξ - L.x L.η)) :=
  one_div_lt_one_div_of_lt (add_pos one_pos (sub_pos.mpr (L.xηb.trans L.xbξ)))
    (by linarith only [L.gap_width g])

theorem gap_value :
    L.x L.η < L.x L.ξ / (1 + (1 + 1 / L.x L.B + 1 / L.x L.h - 1 / L.x L.γ) *
      L.x L.ξ) := by
  let G := 1 + 1 / L.x L.B + 1 / L.x L.h - 1 / L.x L.γ
  have hp : 0 < G := by
    unfold G
    linarith only [one_div_lt_one_div_of_lt L.xhp L.xhγ,one_div_pos.mpr L.xBp]
  have hx := L.xξp
  have hy := L.xηp
  have h : G < 1 / L.x L.η - 1 / L.x L.ξ := L.gap_x
  change L.x L.η < L.x L.ξ / (1 + G * L.x L.ξ)
  rw [lt_div_iff₀ (by positivity)]
  field_simp at h
  linarith only [h]

theorem direct_bound : L.amp < (L.x L.ξ + L.Z) / (1 + (L.x L.ξ - L.x L.η)) := by
  rw [← add_sub_assoc]
  exact L.amp_limit.trans (div_lt_div_of_pos_right
    (mul_lt_of_lt_one_left (add_pos L.xξp L.Z_pos) ((div_lt_one L.xηp).mpr L.xρη))
    (by linarith only [L.xηb,L.xbξ]))

theorem product_eq :
    (1 / L.x L.d) / (1 / L.x L.h) * L.amp * L.flip.amp = L.surplus := by
  simp only [one_div,inv_div_inv]
  exact L.same_box

end
end SPR.N9.Residues.Row
