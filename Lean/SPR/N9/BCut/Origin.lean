import SPR.N9.VContact.PriceAtV

/-!
# The exact origin factor strictly increases between the two contacts
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem origin_ratio :
    L.cut L.r * L.a < L.surplus * (L.b * L.cut L.z) := by
  have h₀ : -L.raw L.r = (L.a - L.r) / (L.q - L.r) := by
    rw [raw,← neg_div,neg_sub]
  have h₁ : -L.raw L.z = (L.z - L.a) / (L.z - L.q) := by
    rw [raw,← div_neg,neg_sub]
  have h₂ : L.cut L.r = (L.b - L.r) / (L.a - L.r) := by
    rw [cut,edge,← neg_sub L.b L.r,← neg_sub L.a L.r,neg_div_neg_eq]
  rw [surplus,h₀,h₁,h₂,one_div,inv_div,cut,edge]
  have := sub_pos.mpr L.ra
  have := sub_pos.mpr L.qz
  have := sub_pos.mpr (L.ab.trans L.bz)
  have := L.ap
  have := L.qp
  field_simp
  linarith only [mul_pos (mul_pos L.rp (sub_pos.mpr L.bq)) (sub_pos.mpr L.qz),
    mul_pos (mul_pos L.bp (sub_pos.mpr (L.ra.trans L.aq))) (sub_pos.mpr L.bq)]

end
end SPR.N9.Residues.Row
