import SPR.N9.TwoPrices.Change

/-!
# A spacing bound using two tangencies of the one quartic width
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

variable {A : Vertical.Layout} {E : ℝ[X]}

/-- No additional restrictions on the three missing bands are needed. -/
theorem spacing (B : Width E) (hu : balance A E A.u) (hv : balance A E A.v) :
    1 < 2*(A.v-A.b)*(3/A.v+1/(A.w-A.v)+2/(A.y-A.v)) := by
  have h : left A.b A.v < 2*fee A A.v := by
    by_contra! hp
    let M := make B A.cu (A.uv.trans A.vd) hu (pay_both hp)
    let N := make B (A.cu.trans A.uv) A.vd hv hp
    exact (Bill.total M N).not_ge (product_cap B hu hv)
  rw [left,div_lt_iff₀ (sub_pos.mpr (A.bu.trans A.uv))] at h
  unfold fee charge right at h
  convert h using 1
  ring

/-- The fourfold square, the lower adjacent corner and the two middle pins
are all read from a single shifted source. -/
theorem physical (B : Source) :
    let A := B.layout
    1 < 2*(A.v-A.b)*(3/A.v+1/(A.w-A.v)+2/(A.y-A.v)) := by
  apply spacing B.good
  · exact Pair.pin B B.layout.cu (B.layout.uv.trans B.layout.vd)
      ((Origin.moved B.Q B.ε B.u).trans (B.mid.zero _ _ (by decide) (by decide)))
  exact Pair.pin B (B.layout.cu.trans B.layout.uv) B.layout.vd
    ((Origin.moved B.Q B.ε B.v).trans (B.mid₂.zero _ _ (by decide) (by decide)))

end
end SPR.N9.TwoPrices
