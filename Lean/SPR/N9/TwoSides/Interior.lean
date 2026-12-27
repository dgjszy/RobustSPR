import SPR.N9.TwoSides.Split

/-!
# Secant bounds from the two halves of the same interval

A falling function changes its preferred endpoint when multiplied by
t - η. No differentiability at either contact is required.
-/
namespace SPR.N9.TwoSides
noncomputable section

variable {a b t η x y z u : ℝ}

theorem left (ha : a < t) (he : t ≤ η) (hb : η < b)
    (h : (t - η) * x ≤ z)
    (hh : defect a b t ((a - η) * x) ((b - η) * y) z = (b - a) * (t - a) * (b - t) * u) :
    (b - η) * (x - y) ≤ (b - a) * (b - t) * u := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  have hl := mul_le_mul_of_nonneg_left h (sub_pos.mpr ((ha.trans_le he).trans hb)).le
  unfold defect at hh
  linarith only [hl,hh]

theorem right (ha : a < η) (he : η ≤ t) (hb : t < b)
    (h : (t - η) * y ≤ z)
    (hh : defect a b t ((a - η) * x) ((b - η) * y) z = (b - a) * (t - a) * (b - t) * u) :
    (η - a) * (x - y) ≤ (b - a) * (t - a) * u := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
  have hl := mul_le_mul_of_nonneg_left h (sub_pos.mpr ((ha.trans_le he).trans hb)).le
  unfold defect at hh
  linarith only [hl,hh]

open Set

theorem closed {f : ℝ → ℝ} (ha : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t, a < t → t < b → u ≤ f t) (ht : t ∈ Icc a b) : u ≤ f t := by
  have e : closure (Ioo a b) = Icc a b := closure_Ioo ha.ne
  exact le_on_closure (f := fun _ => u) (g := f) (s := Ioo a b) (fun x hx => h x hx.1 hx.2)
    continuousOn_const (by rw [e]; exact hf) (by rw [e]; exact ht)

end
end SPR.N9.TwoSides
