import SPR.N8.Boundary.DividedLimit
import SPR.N8.FullLimit

/-!
# Saturated comparisons along a physical sequence

The top amplitudes are the eighth weak coefficient for the even
comparison and a fixed positive multiple of it for the symmetric one.
The multiplier is independent of both parameters of the layer.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Evaluation polynomial before taking the limit. -/
def test (e : Test) (i : ℕ) : ℝ[X] := e.poly (u.s i).source (u.s i).weak

/-- The weak eighth coefficient in the limit. -/
def top : ℝ := (numeratorPoly u.b).coeff 8

/-- The sum of the positive leading magnitudes of the two original odd axes. -/
def scale {K : Box 8} : ℝ := -((oddEnd K true).coeff 3 + (oddEnd K false).coeff 3)

include u in
theorem scale_pos : 0 < scale (K := K) :=
  neg_pos.mpr (add_neg (oddEnd_top u.base.stable true) (oddEnd_top u.base.stable false))

theorem regular (i : ℕ) : (u.s i).weak.coeff 0 ≠ 0 :=
  ((u.s i).witness.positive_chart (u.chart i)).regular.1

theorem tend_T (v : Bool) (t : ℝ) :
    Tendsto (fun i ↦ (u.test (.even v) i).eval t) atTop (𝓝 ((u.T v).eval t)) := by
  have hx : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t) := tendsto_const_nhds
  have ha := u.tend_lower hx
  have hf := u.tend_upper hx
  have hh := u.tend_end hx v
  simp only [test, Test.poly, comparisonEven, comparisonOdd, if_neg (u.regular _),
    evenComparison, T, eval_add, eval_mul, eval_X]
  exact (((u.tend_even hx).mul hf).mul ha).add
    ((((hx.mul (u.tend_odd hx)).mul hh)).mul (hf.add ha))

theorem tend_L (t : ℝ) :
    Tendsto (fun i ↦ (u.test .both i).eval t) atTop (𝓝 (u.L.eval t)) := by
  have hx : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t) := tendsto_const_nhds
  have ha := u.tend_lower hx
  have hf := u.tend_upper hx
  have hm := u.tend_end hx false
  have hn := u.tend_end hx true
  simp only [test, Test.poly, comparisonEven, comparisonOdd, if_neg (u.regular _),
    symmetricComparison, L, eval_add, eval_mul, eval_X]
  exact ((((u.tend_even hx).mul hf).mul ha).mul (hn.add hm)).add
    ((((hx.mul (u.tend_odd hx)).mul hn).mul hm).mul (hf.add ha))

theorem tend_T_amplitude (v : Bool) :
    Tendsto (fun i ↦ amplitude (u.test (.even v) i) 12) atTop (𝓝 u.top) := by
  have hh (i : ℕ) : amplitude (u.test (.even v) i) 12 = (u.s i).weak.coeff 8 :=
    evenComparison_amplitude _ (natDegree_numeratorPoly_le _) (u.regular _) _
  simp only [hh]
  exact u.tend_coeff _

theorem tend_L_amplitude :
    Tendsto (fun i ↦ amplitude (u.test .both i) 15) atTop
      (𝓝 (u.top * scale (K := K))) := by
  have hh (i : ℕ) : amplitude (u.test .both i) 15 =
      (u.s i).weak.coeff 8 * scale (K := K) := by
    rw [test, symmetricComparison_amplitude _ (natDegree_numeratorPoly_le _) (u.regular i),
      Layer.odd_end, Layer.odd_end, odd_top _ _ u.base.stable, odd_top _ _ u.base.stable]
    rfl
  simp only [hh]
  exact (u.tend_coeff _).mul tendsto_const_nhds

/-- A full T path forces both non-drop and collapse of its first gap. -/
theorem T_bound {v : Bool} {z : ℕ → ℝ}
    (h : ∀ i, FullBounds (u.test (.even v) i) 11 (u.s i).lastRoot (z i))
    (hz : ∀ i, 0 ≤ z i) : 0 < u.top ∧ Tendsto z atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := u.last_bounded
  have ht := FullBounds.limit_positive (Eventually.of_forall h) (Eventually.of_forall hM)
    (u.tend_T_amplitude v) (u.tend_T v) (u.T_ne v)
  refine ⟨ht, FullBounds.gap_tendsto_zero (Eventually.of_forall h)
    (Eventually.of_forall hz) (u.tend_T_amplitude v) ht (u.dividedT_zero v) ?_⟩
  intro t
  have he := u.tend_T v t
  rwa [u.factor_T, eval_mul, eval_X] at he

/-- For L no sign of the divided value at zero is assumed. -/
theorem L_bound {z : ℕ → ℝ}
    (h : ∀ i, FullBounds (u.test .both i) 14 (u.s i).lastRoot (z i)) : 0 < u.top := by
  obtain ⟨M,hM⟩ := u.last_bounded
  have ht := FullBounds.limit_positive (Eventually.of_forall h) (Eventually.of_forall hM)
    u.tend_L_amplitude u.tend_L u.L_ne
  exact pos_of_mul_pos_left ht u.scale_pos.le

end
end SPR.N8.Shift.Run
