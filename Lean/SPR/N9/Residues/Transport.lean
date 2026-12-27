import SPR.N9.Residues.Inside

/-!
# Transport of both inequalities including the affine rate offset
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

/-- The reciprocal gap with A at one. -/
theorem gap_x :
    1 + 1 / L.x L.B + 1 / L.x L.h - 1 / L.x L.γ <
      1 / L.x L.η - 1 / L.x L.ξ := by
  have h := L.low_gap
  rw [L.rate_eq L.aA L.Aq, L.rate_eq (L.ab.trans L.bB) L.Bq,
    L.rate_eq (L.ab.trans L.bh) L.hq,L.rate_eq (L.ab.trans L.bγ) L.γq,
    L.rate_eq (L.aρ.trans L.ρη) L.ηq,L.rate_eq (L.ab.trans L.bξ) L.ξq] at h
  simp only [x_a,x_A,rate,sub_zero,div_one] at h
  apply lt_of_mul_lt_mul_left _ (L.speed_pos L.aq).le
  linarith only [h,one_div_pos.mpr (sub_pos.mpr L.aq)]

/-- The two positive terms in m,n could also be kept in chart coordinates. -/
theorem steep_x :
    ∃ t ∈ Set.Icc 0 (L.x L.b),
      2 * rate t (L.x L.ξ) + rate t 1 + rate t (L.x L.d) +
        2 * rate t (L.x L.B) - rate t (L.x L.γ) <
          rate t (L.x L.s) + 2 * rate t (L.x L.π) := by
  obtain ⟨t,ht,h⟩ := L.steep_core
  have hb := ht.2
  have hp : L.x t ∈ Set.Icc 0 (L.x L.b) := by
    constructor
    · rcases ht.1.eq_or_lt with h'|h'
      · rw [← h',x_a]
      exact (L.x_pos h' (hb.trans_lt L.bq)).le
    rcases hb.eq_or_lt with h'|h'
    · rw [h']
    exact (L.x_lt h' L.bq).le
  refine ⟨L.x t,hp,?_⟩
  have hx := hb.trans_lt L.bξ
  have ha := hb.trans_lt L.bA
  rw [L.rate_eq hx L.ξq,L.rate_eq ha L.Aq,L.rate_eq (ha.trans L.Ad) L.dq,
    L.rate_eq (hb.trans_lt L.bB) L.Bq,L.rate_eq (hb.trans_lt L.bγ) L.γq,
    L.rate_eq (hx.trans L.ξs) L.sq,L.rate_eq (hx.trans L.ξπ) L.πq,x_A] at h
  have hq := hb.trans_lt L.bq
  have hm : t < L.m := (hb.trans_lt L.bδ).trans (L.δy.trans (L.yl.trans L.lm))
  have pay {e : ℝ} (he : t < e) : 0 < rate t e := one_div_pos.mpr (sub_pos.mpr he)
  apply lt_of_mul_lt_mul_left _ (L.speed_pos hq).le
  linarith only [h,pay hq,pay hm,pay (hm.trans L.mn)]

end Row
end
end SPR.N9.Residues
