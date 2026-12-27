import SPR.N9.Summit.Orientation

/-!
# Transport of the fourth-root bound to the common chart
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem aW₄ : L.a < L.W₄ :=
    L.ab.trans (L.bδ.trans (L.δy.trans (L.yl.trans (L.lm.trans (L.mn.trans L.nW₄)))))

/-- The physical proof loses no affine offset under the common change of chart. -/
theorem height (g : L.preferred) :
    1 + 1 / L.x L.W₄ ≤ 2 * (1 / L.x L.h) := by
  have k : rate L.a L.A + rate L.a L.W₄ ≤ 2 * rate L.a L.h := (L.fan g).half_physical
  rw [L.rate_eq L.aA L.Aq,L.rate_eq L.aW₄ L.W₄q,
    L.rate_eq (L.ab.trans L.bh) L.hq] at k
  simp only [x_a,x_A,rate,sub_zero,div_one] at k
  apply le_of_mul_le_mul_left _ (L.speed_pos L.aq)
  linarith only [k]

theorem half (g : L.preferred) : 1 / 2 < 1 / L.x L.h := by
  linarith only [L.height g,one_div_pos.mpr (L.x_pos L.aW₄ L.W₄q)]

end
end SPR.N9.Residues.Row
