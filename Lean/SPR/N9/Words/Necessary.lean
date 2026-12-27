import SPR.N9.Bands.Budget
import SPR.General.Loss.Capacity

/-!
# The initial nonic screen

Five band inequalities and the single-corner capacities hold for
the actual live rows of a single realization. The full box need not
have strictly positive widths in every coefficient.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss

namespace Pattern

variable (d : Pattern)

/-- All the live compact slots using one specified corner. -/
def slots (u v : Bool) : Finset (Fin 10) :=
  Finset.univ.filter fun i ↦ d.chart.live i ∧
    choice false (d.cell i) = u ∧ choice true (d.cell i) = v

def fits : Prop :=
  (d.slots false false).card ≤ d.limit ∧ (d.slots false true).card ≤ d.limit ∧
    (d.slots true false).card ≤ d.limit ∧ (d.slots true true).card ≤ d.limit

instance : Decidable d.fits := by unfold fits; infer_instance

def accepted : Prop := d.legal ∧ d.passes ∧ d.fits

instance : Decidable d.accepted := by unfold accepted; infer_instance

end Pattern

namespace Realization

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)

include R

/-- Every distinct row at a given corner gives a double compact zero.
The end reserves are charged independently. -/
theorem capacity (u v : Bool) : (d.slots u v).card ≤ d.limit := by
  let x (i : d.slots u v) := R.support.nodes i.val
  have hx : Function.Injective x := by
    intro i j hij
    exact Subtype.ext (R.support.ordered.injective hij)
  have hi (i : d.slots u v) := (Finset.mem_filter.mp i.property).2
  have hm (i : d.slots u v) : x i ∈ Set.Ioo (0 : ℝ) 1 := R.inside (hi i).1
  have hz (i : d.slots u v) : (spectrum 9 (corner K u v) b).eval (x i) = 0 := by
    obtain ⟨hi,he,ho⟩ := hi i
    have hh := (R.support.row i.val).tight R.ref
    rwa [R.selected hi,he,ho] at hh
  have hc := R.ref.capacity (corner_mem K u v) hx hm hz R.missing_zero.mp R.missing_top.mp
  rw [Fintype.card_coe] at hc
  exact d.limit_of_degree hc

theorem fits : d.fits :=
  ⟨R.capacity false false,R.capacity false true,R.capacity true false,R.capacity true true⟩

theorem accepted : d.accepted := ⟨R.legal,R.passes,R.fits⟩

end Realization
end SPR.N9

