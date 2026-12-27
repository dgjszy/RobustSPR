import SPR.N9.Splice.Rare
import Mathlib.Analysis.Real.Cardinality

/-!
# An admissible constant perturbation in every open interval
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

theorem generic (M : Profile) {s t : ℝ} (h : s < t) : ∃ x ∈ Ioo s t, ¬ Bad M x := by
  by_contra! hn
  exact h.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((rare M).mono (fun x hx ↦ hn x hx)))

end
end SPR.N9.Splice
