import SPR.N9.Minor.Differences

/-!
# Two third differences with all distances left in the numerator
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

/-- Killing a quadratic at the two pairs, first with the double at zero. -/
def front (r : ℝ → ℝ) := L.J r - L.F ^ 2 * P r
def back (r : ℝ → ℝ) := L.V r - L.U r

structure Smooth (r : ℝ → ℝ) : Prop where
  zero : DifferentiableAt ℝ r 0
  one : DifferentiableAt ℝ r 1
  last : DifferentiableAt ℝ r L.F

variable {L} {r s : ℝ → ℝ}

theorem Smooth.add (h : L.Smooth r) (k : L.Smooth s) : L.Smooth (fun t ↦ r t + s t) :=
  ⟨h.zero.add k.zero,h.one.add k.one,h.last.add k.last⟩

theorem Smooth.front (h : L.Smooth r) (k : L.Smooth s) :
    L.front (fun t ↦ r t + s t) = L.front r + L.front s := by
  unfold Site.front J P
  erw [(h.zero.hasDerivAt.add k.zero.hasDerivAt).deriv]
  ring

theorem Smooth.back (h : L.Smooth r) (k : L.Smooth s) :
    L.back (fun t ↦ r t + s t) = L.back r + L.back s := by
  unfold Site.back V U
  erw [(h.one.hasDerivAt.add k.one.hasDerivAt).deriv,
    (h.last.hasDerivAt.add k.last.hasDerivAt).deriv]
  ring

def linear (d : ℝ) (r : ℝ → ℝ) (t : ℝ) := (t - d) * r t

theorem linearD (d : ℝ) {t : ℝ} (hr : DifferentiableAt ℝ r t) :
    HasDerivAt (linear d r) (r t + (t - d) * deriv r t) t := by
  simpa only [one_mul,linear] using! ((hasDerivAt_id' t).sub_const d).mul hr.hasDerivAt

theorem Satisfies.smooth (h : L.Satisfies r) (d : ℝ) : L.Smooth (linear d r) :=
  ⟨(linearD d h.zero).differentiableAt,(linearD d h.one).differentiableAt,
    (linearD d h.last).differentiableAt⟩

theorem Satisfies.front (h : L.Satisfies r) (d : ℝ) :
    L.front (linear d r) = L.F ^ 2 * (d - 1) * P r - (d - L.F) * L.J r := by
  unfold Site.front P J
  rw [(linearD d h.zero).deriv]
  unfold linear
  ring

theorem Satisfies.back (h : L.Satisfies r) (d : ℝ) :
    L.back (linear d r) = (d - 1) * L.U r - (d - L.F) * L.V r := by
  unfold Site.back U V
  rw [(linearD d h.one).deriv,(linearD d h.last).deriv]
  unfold linear F
  ring

theorem Satisfies.control (h : L.Satisfies r) {d : ℝ} (hd : L.F < d)
    (hh : 0 ≤ L.back (linear d r)) :
    L.e ^ 2 * L.front (linear d r) ≤ L.F ^ 2 * L.back (linear d r) := by
  apply le_of_mul_le_mul_left _ h.pos
  have hp := mul_le_mul_of_nonneg_left h.ordered (sub_nonneg.mpr hd.le)
  have he := mul_le_mul_of_nonneg_left h.bound (mul_nonneg (sq_nonneg L.F) hh)
  rw [h.back] at he
  rw [h.back,h.front]
  linarith only [he,mul_le_mul_of_nonneg_left hp (sq_nonneg L.e)]

end Site

end
end SPR.N9.Minor

