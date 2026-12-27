import SPR.N9.Raised.Cover

/-!
# Two exact differences replace coefficient truncation in the separation
-/
namespace SPR.N9.Raised
noncomputable section

theorem separate {a a₀ v v₀ : ℝ} (ha : a ≤ a₀) (hv : v₀ < v)
    (hd : v₀ * a ≤ a₀ * v) (xa : a < 0) (xv : v < 0) : False := by
  linarith only [hd,mul_neg_of_pos_of_neg (sub_pos.mpr hv) xa,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) xv.le]

namespace Window
variable {h : Bool} {p q b u : ℝ} (w : Window h p q b u)
include w

theorem positive : 0 ≤ entry h false 0 p q b u := by
  simpa only [diff,↓reduceIte] using w.sign false (i := 0) (by decide)

theorem clash (r : Bool) (hv : entry h r 1 p q b u < 0)
    (ha : entry h r 2 p q b u < 0) : False := by
  have h₁ := w.sign r (i := 1) (by decide)
  have h₂ := w.sign r (i := 2) (by decide)
  have h₃ := w.sign r (i := 3) (by decide)
  norm_num [diff,Cross.Cone.N] at h₁ h₂ h₃
  exact separate (v₀ := entry h r 1 p q b 0) h₂ (by linarith only [h₁,mul_pos w.pp w.up])
    h₃ ha hv
end Window
end
end SPR.N9.Raised
