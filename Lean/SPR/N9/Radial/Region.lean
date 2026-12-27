import SPR.N9.Radial.Chart

/-!
# Two projective charts cover all positive input gaps
-/
namespace SPR.N9.Radial
noncomputable section

open Cross.Cone

def cone (f : Form ℝ) (small : Bool) :=
  ∀ D x t R y : ℝ, 0 ≤ D → 0 ≤ x → 0 ≤ t → 0 ≤ R → 0 ≤ y →
    0 ≤ chart f small D x t R y

def scale (f : Form ℝ) :=
  ∀ (c : ℝ), 0 < c → ∀ (h D i t R j : ℝ),
    0 ≤ f (c*h) (c*D) (c*i) (c*t) (c*R) (c*j) → 0 ≤ f h D i t R j

structure Radius (h D i t R j : ℝ) where
  hh : 0 < h
  hd : 0 ≤ D
  hi : 0 ≤ i
  ht : 0 < t
  hr : 0 < R
  hj : 0 < j

namespace Radius
variable {h D i t R j : ℝ} (P : Radius h D i t R j)
include P

theorem dp : 0 < h + D := add_pos_of_pos_of_nonneg P.hh P.hd
theorem bp : 0 < t + R + j := add_pos (add_pos P.ht P.hr) P.hj

theorem root : ∃ x : ℝ, 0 ≤ x ∧ (h+D)*(x*(x+2)) = i := by
  have hi : 0 ≤ i/(h+D) := div_nonneg P.hi P.dp.le
  let s := Real.sqrt (1+i/(h+D))
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith only [hi])
  refine ⟨s-1,sub_nonneg.mpr hs,?_⟩
  have he : s^2 = 1+i/(h+D) := Real.sq_sqrt (by linarith only [hi])
  rw [show (s-1)*(s-1+2) = s^2-1 by ring,he,add_sub_cancel_left]
  exact mul_div_cancel₀ _ P.dp.ne'

omit P in
theorem cube {x : ℝ} (hx : (h+D)*(x*(x+2)) = i) :
    (h+D+i)^3 = (h+D)*((h+D)*(1+x)^3)^2 := by
  rw [show h+D+i = (h+D)*(1+x)^2 by linarith only [hx]]
  ring

end Radius

end
end SPR.N9.Radial
