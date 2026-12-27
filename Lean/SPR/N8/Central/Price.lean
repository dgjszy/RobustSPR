import SPR.N8.Central.EndpointSigns
import SPR.N8.Central.Layout

/-!
# Two lower bounds at the diagonal endpoint

We retain the full mass term in the affine cost. Clearing only the positive
denominators yields the two expressions checked in EndpointSigns.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

namespace Layout

variable (A : Layout)

def denom := A.d+A.u-A.a-A.b
def lam := (A.u-A.a)*(A.d-A.a)/A.denom
def rate := (A.d-A.b+A.d*A.lam/A.a)/A.b
def budget := A.d*(A.d-A.b+A.lam)
def part (p i : ℝ) :=
  (A.d - A.e) * (A.d - p) * ((A.d - A.s) / (A.d - A.u)) * ((A.d - i) / (A.d - A.v))
def deposit (p i : ℝ) := A.e*p*A.s*i*A.d^2/(A.u^2*A.v^2)
def price (p i : ℝ) := A.part p i + A.rate*A.deposit p i

theorem dp : 0 < A.d := A.up.trans A.ud
theorem vp : 0 < A.v := A.up.trans A.uv
theorem au : A.a < A.u := A.ab.trans A.bu
theorem ed : A.e < A.d := A.ea.trans (A.au.trans A.ud)
theorem sd : A.s < A.d := A.su.trans A.ud
theorem bd : A.b < A.d := A.bu.trans A.ud
theorem den_pos : 0 < A.denom := by
  unfold denom
  linarith only [A.au,A.bd]
theorem lam_pos : 0 < A.lam :=
  div_pos (mul_pos (sub_pos.mpr A.au) (sub_pos.mpr (A.au.trans A.ud))) A.den_pos
theorem rate_pos : 0 < A.rate :=
  div_pos (add_pos (sub_pos.mpr A.bd) (div_pos (mul_pos A.dp A.lam_pos) A.ap)) A.bp

/-- The two simultaneous tests at the actual, ordered coordinates. -/
theorem signs (hh : A.s - A.b ≤ A.a - A.e) :
    let U := A.d-A.u
    let K := A.d-A.b
    let M := (A.u-A.a)*(A.d-A.a)
    let L := (A.d-A.s)*(A.d-A.e)^2*A.a*A.b*A.denom
    let B := A.d*U*A.u*A.a*A.b*(K*A.denom+M)
    let C := U*A.s*A.e^2*(K*A.a*A.denom+A.d*M)
    0 ≤ A.u ^ 2 * L + A.d * C - A.u * B ∧ 0 ≤ A.u * (A.u + A.d) * L + A.d * C - A.d * B := by
  let H := A.s-A.b
  let m := A.a-A.e-H
  let δ := A.b-A.a
  let z := A.u-A.s
  let U := A.d-A.u
  have h := Endpoints.signs A.ep.le (sub_pos.mpr A.ud) (sub_pos.mpr A.bs)
    (sub_nonneg.mpr A.su.le) (sub_nonneg.mpr hh) (sub_nonneg.mpr A.ab.le)
  change 0 ≤ Endpoints.Q A.e U H z m δ ∧ 0 ≤ Endpoints.R₁ A.e U H z m δ at h
  unfold Endpoints.Q Endpoints.R₁ at h
  dsimp only at h
  rw [show A.e+H+m = A.a by unfold m; ring, show A.a+δ = A.b by unfold δ; ring,
    show A.b+H = A.s by unfold H; ring,show A.s+z = A.u by unfold z; ring,
    show A.u+U = A.d by unfold U; ring,show H+z+U = A.d-A.b by unfold H z U; ring,
    show H+z+δ = A.u-A.a by unfold H z δ; ring,
    show A.d-A.b+(A.u-A.a) = A.denom by unfold denom; ring,
    show A.d-A.b+δ = A.d-A.a by unfold δ; ring,
    show U+z = A.d-A.s by unfold U z; ring,
    show H+m+δ+(A.d-A.b) = A.d-A.e by unfold m δ; ring] at h
  exact h

end Layout

end
end SPR.N8.Central
