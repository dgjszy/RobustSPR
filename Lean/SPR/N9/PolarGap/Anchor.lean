import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import SPR.N9.PolarGap.Convex

/-!
# The anchored second difference and its derivative
-/
namespace SPR.N9.PolarGap
noncomputable section
open Set

def line (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) := f a + (t-a)*g a
def rest (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) := (f t-line a f g t)/(t-a)^2
def growth (a : ℝ) (f g : ℝ → ℝ) (t : ℝ) := excess a f g t / (t-a)^3

variable {a m : ℝ} {f g : ℝ → ℝ}

theorem line_deriv (t : ℝ) : HasDerivAt (line a f g) (g a) t := by
  simpa only [one_mul] using!
    ((((hasDerivAt_id' t).sub_const a).mul_const (g a)).const_add (f a))

theorem grow {t : ℝ} (ht : a < t) (df : HasDerivAt f (g t) t) :
    HasDerivAt (rest a f g) (growth a f g t) t := by
  have h := sub_pos.mpr ht
  convert! (df.sub (line_deriv (a := a) (f := f) (g := g) t)).div
    (((hasDerivAt_id' t).sub_const a).pow 2)
    (sq_pos_of_pos h).ne' using 1
  simp only [growth,excess,line,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

structure Bending (a m : ℝ) (f g : ℝ → ℝ) : Prop where
  step : ∀ t ∈ Icc a m, HasDerivAt f (g t) t
  pos : ∀ t ∈ Ioc a m, 0 < growth a f g t

theorem bend {h k : ℝ → ℝ}
    (df : ∀ t ∈ Icc a m, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc a m, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc a m, HasDerivAt h (k t) t)
    (hk : ∀ t ∈ Ioo a m, 0 < k t) : Bending a m f g := by
  refine ⟨df,?_⟩
  intro t ht
  have hc : Icc a t ⊆ Icc a m := Icc_subset_Icc_right ht.2
  have ho : Ioo a t ⊆ Ioo a m := Ioo_subset_Ioo_right ht.2
  exact div_pos (trapezoid ht.1 (fun z hz => df z (hc hz)) (fun z hz => dg z (hc hz))
    (fun z hz => dh z (hc hz)) (fun z hz => hk z (ho hz))) (pow_pos (sub_pos.mpr ht.1) _)

theorem Bending.rise (h : Bending a m f g) {b : ℝ} (hab : a < b) (hbm : b < m) :
    rest a f g b < rest a f g m := by
  apply up (g := growth a f g) hbm
  · intro t ht
    exact grow (hab.trans_le ht.1) (h.step t ⟨hab.le.trans ht.1,ht.2⟩)
  intro t ht
  exact h.pos t ⟨hab.trans ht.1,ht.2.le⟩

end
end SPR.N9.PolarGap
