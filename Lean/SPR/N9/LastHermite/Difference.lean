import SPR.N9.PinCone.Cone
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Four Hermite data and the Newton cone

Read a Newton function in the reflected variable. Two successive
divisions, first at the later point and then at the earlier one,
give both slope inequalities and the sign of the third difference.
-/
namespace SPR.N9.LastHermite
noncomputable section
open PinCone Set Topology Filter

/-- Third divided difference times the cube of the gap. -/
def defect (d A a B b : ℝ) := d * (a + b) - 2 * (B - A)

variable {s b p q : ℝ} {f g : ℝ → ℝ}

theorem reflected_step (hg : Cone s b g) (e : Step s b (-p) f g)
    (hp : -p ∈ Ioo s b) :
    HasDerivAt (fun t => f (-t)) (-g (-p)) p := by
  have hcont := hg.cont.continuousAt (isOpen_Ioo.mem_nhds hp)
  have hd : HasDerivAt f (g (-p)) (-p) := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply hcont.continuousWithinAt.tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hp),
      self_mem_nhdsWithin] with t ht hn
    have hn' : t ≠ -p := hn
    rw [slope_def_field, e t ht, add_sub_cancel_left]
    field_simp
  simpa using! hd.comp p (hasDerivAt_id' p).neg

theorem data (hf : Cone s b f) (hp : -p ∈ Ioo s b) (hq : -q ∈ Ioo s b) (h : p < q) :
    ∃ A B, HasDerivAt (fun t => f (-t)) A p ∧ HasDerivAt (fun t => f (-t)) B q ∧
      B ≤ 0 ∧ 0 ≤ f (-p) - f (-q) + (q - p) * B ∧
      defect (q - p) (f (-p)) A (f (-q)) B ≤ 0 := by
  obtain ⟨g, hg, e⟩ := hf.step hq
  obtain ⟨u, hu, eu⟩ := hg.step hp
  obtain ⟨v, hv, ev⟩ := hu.step hq
  have ex : Step s b (-p) f (fun t => g t + (q - p) * u t) := by
    intro t ht
    linear_combination e t ht - e _ hp + (q - p) * eu t ht
  have hc := hg.add ((Cone.constant _ (sub_nonneg.mpr h.le)).mul hu)
  refine ⟨_, _, reflected_step hc ex hp, reflected_step hg e hq, neg_nonpos.mpr (hg.nn hq),
    ?_, ?_⟩
  · linear_combination -e _ hp + (q - p) * eu _ hq +
      mul_nonneg (sq_nonneg (q - p)) (hu.nn hq)
  · unfold defect
    linear_combination 2 * e _ hp - (q - p) * eu _ hq -
      (q - p) ^ 2 * ev _ hp + mul_nonneg (pow_nonneg (sub_nonneg.mpr h.le) 3) (hv.nn hp)

end
end SPR.N9.LastHermite
