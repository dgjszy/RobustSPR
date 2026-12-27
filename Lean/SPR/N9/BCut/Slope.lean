import SPR.N9.BCut.Derivative
import SPR.N9.VContact.PriceAtV

/-!
# The second contact constrains both low gaps
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem b_paid :
    rate L.b L.c < rate L.b L.s + rate L.b L.π + 1 / (L.b - L.η) := by
  have hr := one_div_lt_one_div_of_lt (sub_pos.mpr (L.ra.trans L.ab))
    (sub_lt_self L.b L.rp)
  have hd := L.paid le_rfl L.bd (L.dB.trans L.Bh)
  have hj := L.paid le_rfl L.bj (L.jδ.trans (L.δy.trans L.yl))
  have hf := L.paid le_rfl L.bB (L.Bh.trans L.hγ)
  have hn := L.paid le_rfl L.bL₃ (L.L₃N.trans L.Nδ)
  linarith only [L.b_jet,hr,hd,hj,hf,hn,L.extra le_rfl L.bz,L.extra le_rfl L.bo,
    one_div_pos.mpr (sub_pos.mpr (L.ρη.trans L.ηb))]

theorem signed_rate :
    1 / (L.b - L.η) = -rate L.b L.q + L.speed L.b * (1 / (L.x L.b - L.x L.η)) := by
  have := sub_pos.mpr L.ηb
  have := sub_pos.mpr L.ηq
  have := sub_pos.mpr L.bq
  have := sub_pos.mpr L.aq
  have := L.scale_pos
  unfold speed rate
  rw [L.x_diff L.ηq L.bq]
  field_simp
  ring

/-- Only L₃ < δ is needed for the last pair. -/
theorem b_chart :
    1 / (L.x L.c - L.x L.b) < 1 / (L.x L.s - L.x L.b) + 1 / (L.x L.π - L.x L.b) +
      1 / (L.x L.b - L.x L.η) := by
  have h := L.b_paid
  rw [L.rate_eq L.bc (L.cu.trans (L.uξ.trans L.ξq)),L.rate_eq L.bs L.sq,
    L.rate_eq L.bπ L.πq,L.signed_rate] at h
  unfold rate at h
  apply lt_of_mul_lt_mul_left _ (L.speed_pos L.bq).le
  linarith only [h]

end
end SPR.N9.Residues.Row
