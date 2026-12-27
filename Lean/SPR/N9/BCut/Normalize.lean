import SPR.N9.BCut.Pay

/-!
# Restoring the three true denominator factors in the chart
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem cut_any {e : ℝ} (ha : L.a < e) (he : e < L.q) :
    L.cut e = (1 - L.x L.b / L.x e) * L.cut L.q := by
  have := L.scale_pos
  have := sub_pos.mpr he
  have := sub_pos.mpr ha
  have := sub_pos.mpr L.bq
  have := sub_pos.mpr L.aq
  unfold cut edge x
  field_simp
  ring

def denom_b :=
  (1 - L.x L.b * L.ptr L.d) * (1 - L.x L.b * L.ptr L.B) * (1 - L.x L.b * L.ptr L.γ)

theorem strip_chart :
    (1 - L.x L.b / L.x L.c) * (-(1 - L.x L.b / L.x L.η)) * L.denom_b <
      L.surplus * (1 - L.x L.b / L.x L.s) * (1 - L.x L.b / L.x L.π) *
        (-(1 - L.x L.b / L.x L.ρ)) := by
  have h := L.strip_p
  rw [L.cut_eq L.bc (L.cu.trans (L.uξ.trans L.ξq)),L.cut_any (L.aρ.trans L.ρη) L.ηq,
    L.cut_eq L.bd L.dq,L.cut_eq L.bB L.Bq,L.cut_eq L.bγ L.γq,
    L.cut_eq L.bs L.sq,L.cut_eq L.bπ L.πq,L.cut_any L.aρ (L.ρη.trans L.ηq)] at h
  apply lt_of_mul_lt_mul_right _ (pow_pos (L.cut_pos L.bq) 5).le
  simp only [denom_b,ptr,mul_one_div]
  linarith only [h]

end
end SPR.N9.Residues.Row
