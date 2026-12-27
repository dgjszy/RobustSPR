import SPR.N8.TailPeak.Frame
import SPR.N8.Triple.Leading

/-!
# The lower quartic and cubic in their physical root coordinates

g absorbs the positive odd normalization. The upper corner at the first
odd root supplies an independent bound on the constant term.
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open TailPeak Five

def quartic (a b c d t : ℝ) := (a-t)*(b-t)*(c-t)*(d-t)

def cubic (a b c t : ℝ) := (a-t)*(b-t)*(c-t)

/-- Input required by the two amplitude comparisons. -/
structure Roots (F : Frame) where
  α : ℝ
  i : ℝ
  Y : ℝ
  O : ℝ
  η : ℝ
  k : ℝ
  n : ℝ
  g : ℝ
  gp : 0 < g
  ap : 0 < α
  ae : α < η
  ei : η < i
  iv : i < F.v
  xk : F.x < k
  ky : k < Y
  yY : Y < F.y
  yo : Y < O
  eval : ∀ z, F.S F.L z =
    F.X z*quartic α i Y O z + F.T z*(g*cubic η k n z)
  width : F.δ*F.E.eval η ≤ -quartic α i Y O η

namespace Roots

open Triple Triple.Leading

variable {F : Frame} (R : Roots F)

theorem ep : 0 < R.η := R.ap.trans R.ae
theorem ey : R.η < F.y := R.ei.trans (R.iv.trans F.vy)
theorem kY : R.k < F.y := R.ky.trans R.yY
theorem ey' : R.η < R.Y := R.ei.trans (R.iv.trans (F.vx.trans (R.xk.trans R.ky)))

theorem tform (A : Layout) : Form 4 (-1) A.T := by
  have ht : Form 1 1 (fun t => t) := by simpa using Form.linear 0
  have he : A.T = fun t => -(t*((t-A.c)*(t-A.d)*(t-A.j))) := by
    funext t
    unfold Layout.T
    ring
  rw [he]
  simpa only [mul_one,neg_one_mul] using
    (ht.mul (((Form.linear A.c).mul (Form.linear A.d)).mul (Form.linear A.j))).times (-1)

theorem seventh :
    R.O = R.g + 2 * (F.τ + F.x + F.y + F.L.m) - (F.r + F.s + F.h + F.l + R.α + R.i + R.Y) := by
  have h₁ := ((square F.x).mul (square F.y)).mul ((square F.τ).mul (pair F.L))
  have h₂ := (((line F.r).mul (line F.s)).mul (line F.h)).mul (line F.l)
  have h₃ := (((line R.α).mul (line R.i)).mul (line R.Y)).mul (line R.O)
  have h₄ := ((Form.linear R.η).mul (Form.linear R.k)).mul (Form.linear R.n)
  have h₅ := Leading.lift ((tform F.toLayout).mul (h₄.times (-R.g)))
  have he := Leading.eq h₁ ((h₂.mul h₃).add h₅) (by
    intro z
    have hh := R.eval z
    unfold Layout.S Layout.V Layout.R Layout.X quartic cubic at hh
    linear_combination hh)
  linarith only [he.2]

end Roots

end
end SPR.N8.Lower44
