import SPR.N9.Quartet.Monotone

/-!
# The first sixth-band pin must lie strictly inside the true odd band
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal Filter Topology Set

namespace Strip

variable {D : Data} (R : Strip D)

include R

/-- This rules out an entire side, including equality with the lower endpoint.
No assumption on which quartic width has zero leading coefficient is needed. -/
theorem inside (q : Pin D 6 false) :
    D.z true false 2 < q.t ∧ q.t < D.z true true 2 := by
  refine ⟨?_,q.before true true 2 (by decide) (by decide)⟩
  by_contra! hn
  have h := q.left 5 (by decide) (by decide)
  let a := (D.Q false false).eval q.t / (-(D.P false).eval q.t * (D.W false).eval q.t)
  have hp := R.removed h hn
  have ha : 1 ≤ a := (one_le_div hp).mpr (R.saving h.le)
  have h₀ : tilted D a q.t = 0 := by
    rw [cross,show a = _ from rfl,div_mul_cancel₀ _ hp.ne',sub_self]
  have hj := q.left 6 (by decide) (by decide)
  have hz := q.zero true true (by decide) (by decide)
  apply (ofSource R.ok R.first R.a₁ R.a₂ R.b₁ R.b₂ R.right R.last h hn ha h₀
    (Or.inr ⟨hj,hz,?_⟩)).elim impossible
  filter_upwards [lt_mem_nhds h] with t ht
  intro hq
  have hu : t ∈ Icc (D.w 5) (D.z true false 2) := ⟨ht.le,hq.le.trans hn⟩
  have hv : q.t ∈ Icc (D.w 5) (D.z true false 2) := ⟨h.le,hn⟩
  have he := (div_lt_div_iff₀ (R.positive hu) (R.positive hv)).mp (R.strict hu hv hq)
  rw [cross,sub_nonneg]
  unfold a
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [he]

end Strip

end
end SPR.N9.Quartet
