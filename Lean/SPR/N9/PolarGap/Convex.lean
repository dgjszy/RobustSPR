import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# A positive third derivative controls a twice anchored quotient

Use two primitives of the excess in the trapezoidal rule. All
derivatives are ordinary derivatives, including at both endpoints.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Set

variable {a m : ℝ} {f g h : ℝ → ℝ}

theorem up {b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < g t) : f a < f b := by
  have hs : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact hp t ht
  exact hs (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

def excess (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  (t-a)*(g t+g a)-2*(f t-f a)

theorem trapezoid {k : ℝ → ℝ} (ham : a < m)
    (df : ∀ t ∈ Icc a m, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc a m, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc a m, HasDerivAt h (k t) t)
    (hk : ∀ t ∈ Ioo a m, 0 < k t) : 0 < excess a f g m := by
  let U (t : ℝ) := (t-a)*h t+g a-g t
  have dU (t : ℝ) (ht : t ∈ Icc a m) : HasDerivAt U ((t-a)*k t) t := by
    convert! (((((hasDerivAt_id' t).sub_const a).mul (dh t ht)).add_const (g a)).sub
      (dg t ht)) using 1
    ring
  have hU (b : ℝ) (hb : b ∈ Ioo a m) : 0 < U b := by
    have e := up (f := U) (g := fun t => (t-a)*k t) hb.1
      (fun t ht => dU t ⟨ht.1,ht.2.trans hb.2.le⟩)
      (fun t ht => mul_pos (sub_pos.mpr ht.1) (hk t ⟨ht.1,ht.2.trans hb.2⟩))
    rwa [show U a = 0 by unfold U; ring] at e
  have e : excess a f g a < excess a f g m := by
    refine up ham ?_ hU
    intro t ht
    convert! ((((hasDerivAt_id' t).sub_const a).mul ((dg t ht).add_const (g a))).sub
      (((df t ht).sub_const (f a)).const_mul 2)) using 1
    unfold U
    ring
  rwa [show excess a f g a = 0 by unfold excess; ring] at e

end
end SPR.N9.PolarGap
