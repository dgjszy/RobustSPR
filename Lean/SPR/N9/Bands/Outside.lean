import SPR.N9.Bands.Degree
import Mathlib.Analysis.Polynomial.Basic

/-!
# Closing the first and last gaps

A gap at the left is read only if the constant term is present.
At the right choose one finite point larger than all contacts and
all endpoint roots. Its sign is used only in the full degree chart.
-/

namespace SPR.N9

open Polynomial Filter SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Realization

variable (R : Realization K b d)

include R in
theorem at_zero (hz : d.chart.zero = false) (v : Bool) :
    0 < (side K b true v).eval 0 := by
  have he : (evenAxis b).eval 0 = b.coeff 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_evenAxis]
    simp
  simp only [side,edgeSum,block,Bool.not_true,Bool.false_eq_true,if_false,if_true,eval_add,
    eval_mul,eval_X,zero_mul,zero_add,he]
  exact mul_pos (mul_pos (R.positive_zero hz) (edge_zero R.ref.stable false v))
    (add_pos (edge_zero R.ref.stable true false) (edge_zero R.ref.stable true true))

private theorem eventual {p : ℝ[X]} (hd : p.natDegree = 4) (hh : 0 < p.leadingCoeff) :
    ∀ᶠ x in atTop, 0 < p.eval x := by
  have hp : 0 < p.degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hh.ne'),hd]
    norm_num
  exact (p.tendsto_atTop_of_leadingCoeff_nonneg hp hh.le).eventually_gt_atTop 0

include R in
theorem at_top (ht : d.chart.top = false) (v : Bool) :
    ∀ᶠ x in atTop, 0 < (side K b false v).eval x := by
  have he := R.ref.inner_pos.2
  have ho := R.positive_top ht
  have hE : 0 < (evenAxis b).coeff 4 := by rw [coeff_evenAxis]; norm_num; exact he
  have hO : 0 < (oddAxis b).coeff 4 := by rw [coeff_oddAxis]; norm_num; exact ho
  have hd : (evenAxis b).natDegree = 4 :=
    (evenAxis_degree_le R.ref.degree).antisymm (le_natDegree_of_ne_zero hE.ne')
  have hd' : (oddAxis b).natDegree = 4 :=
    (oddAxis_degree_le R.ref.degree).antisymm (le_natDegree_of_ne_zero hO.ne')
  have hedge (o u : Bool) := eventual (edge_degree R.ref.stable o u) (edge_lead R.ref.stable o u)
  filter_upwards [eventual hd (by rwa [leadingCoeff,hd]),
      eventual hd' (by rwa [leadingCoeff,hd']),hedge false false,hedge false true,
      hedge true v,eventually_gt_atTop (0 : ℝ)] with t h₁ h₂ h₃ h₄ h₅ ht'
  simp only [side,edgeSum,pair,block,Bool.not_false,Bool.false_eq_true,if_false,if_true,
    eval_add,eval_mul,eval_X]
  exact add_pos (mul_pos h₁ (mul_pos h₃ h₄))
    (mul_pos (mul_pos (mul_pos ht' h₂) h₅) (add_pos h₃ h₄))

/-- One common finite right endpoint. No sign is asserted if the reference
has lost its top coefficient. -/
theorem outer :
    ∃ y : ℝ, (∀ i, R.t i < y) ∧
      (∀ o u j, root R.ref.stable o u j < y) ∧
      (d.chart.top = false → ∀ v, 0 < (side K b false v).eval y) := by
  have ht : ∀ᶠ y in atTop, ∀ i, R.t i < y := eventually_all.mpr fun _ ↦ eventually_gt_atTop _
  have hr : ∀ᶠ y in atTop, ∀ o u j, root R.ref.stable o u j < y :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦
      eventually_all.mpr fun _ ↦ eventually_gt_atTop _
  have hc : ∀ᶠ y in atTop, d.chart.top = false → ∀ v, 0 < (side K b false v).eval y := by
    by_cases hz : d.chart.top = false
    · exact (eventually_all.mpr (fun v ↦ R.at_top hz v)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hz h).elim
  exact (ht.and (hr.and hc)).exists

end Realization
end SPR.N9

