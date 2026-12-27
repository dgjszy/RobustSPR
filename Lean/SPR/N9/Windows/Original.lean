import SPR.N9.Windows.Data
import SPR.N9.Ratio.Signed

/-!
# The unreflected nonic data

Both true choices remain monic in the original variable. The sign
in front of the quotient of the weak even block is fixed by the
convention that the second endpoint polynomial is minus the true even axis.
-/

namespace SPR.N9.Windows

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

/-- The second cubic after removal of the common origin. -/
structure Axes (R : Realization K b d) (f : ℝ[X]) : Prop where
  factor : block b false = X * (-f)
  first : (oddAxis b).natDegree ≤ 3
  second : f.natDegree ≤ 3
  a : f.eval (R.w 3) = 0
  c : f.eval (R.w 5) = 0
  e : f.eval (R.w 7) = 0

theorem axes (R : Realization K b d) (hz : d.chart.zero) (ht : d.chart.top) :
    ∃ f, Axes R f := by
  obtain ⟨f,hf,hd,h₁,h₂,h₃⟩ := Tangent.axis R hz
  exact ⟨f,hf,oddAxis_degree_le (degree_eight R.ref (R.missing_top.mp ht)).le,
    hd,h₁,h₂,h₃⟩

noncomputable def original (K : Box 9) (b f : ℝ[X]) : Data :=
  ⟨oddAxis b,f,edge K true,fun k ↦ -edge K false (!k)⟩

namespace Axes

variable (h : Axes R f)

include h

theorem sheet (j k : Bool) :
    face K b false (!k) j = X * (original K b f).sheet j k := by
  simp only [face,h.factor,original,Data.sheet,show block b true = X * oddAxis b from rfl,
    Bool.not_false]
  ring

theorem valid : (original K b f).Valid := by
  have he : (original K b f).second = width K false := by
    simp [original,Data.second,width,sub_eq_add_neg,add_comm]
  refine ⟨h.first,h.second,fun j ↦ (edge_degree R.ref.stable true j).le,
    fun i ↦ ?_,?_,width_nonneg K true,?_,fun _ hx ↦ width_pos R.ref true hx⟩
  · simp only [original,natDegree_neg,edge_degree R.ref.stable,le_refl]
  · intro j k x hx
    have hh := (full_sheet R.ref (!k) j).nonneg x hx.le
    rw [h.sheet,eval_mul,eval_X] at hh
    exact nonneg_of_mul_nonneg_right hh hx
  rw [he]
  exact width_nonneg K false

theorem zero (a : Mark R r up) (j k : Bool)
    (hk : choice false r = (!k)) (hj : choice true r = j) :
    ((original K b f).sheet j k).eval a.x = 0 :=
  Tangent.eval_origin (h.sheet j k) a.pos (a.zero _ _ hk hj)

theorem even_value (t : ℝ) : (block b false).eval t = t * (-f.eval t) := by
  rw [h.factor,eval_mul,eval_X,eval_neg]

end Axes

theorem odd_value (b : ℝ[X]) (t : ℝ) : (block b true).eval t = t * (oddAxis b).eval t := by
  simp [block]

end SPR.N9.Windows
