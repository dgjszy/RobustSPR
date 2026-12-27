import SPR.N6.Algebra.LowerZero

/-!
# The first high-frequency ratio endpoint

Measure contact distances from the rightmost node, so the reflected gaps
`x,f,y` are the physical gaps `g,f,e`. The two positive first moments give
one completion for the whole half-line, including its contact endpoint.
-/
namespace SPR.N6.Tail.HighZero
noncomputable section

def slack (d e f g h : ℝ) : ℝ :=
  f*(f+g)-d*(e+2*f+g)-(2*d+e)*(d+h-f)

def kappa (d f h : ℝ) : ℝ := d+h-f

set_option maxHeartbeats 2000000 in
-- Verify the identity with the original factored contact quotient in one ring calculation.
/-- A denominator-free moment identity in the reflected contact coordinates.
`M` and `N` are the first moments measured from opposite ends. -/
private theorem moment_identity (x f y d h v : ℝ) :
    let I := x + f
    let J := f + y
    let D := I + y
    let s := J + v
    let w₀ := J * f^2 * (D + d)
    let w₁ := I * D^2 * (J + d)
    let w₂ := J * D^2 * (I + h)
    let w₃ := I * f^2 * (D + h)
    let M := x * w₁ + I * w₂ + D * w₃
    let N := D * w₀ + J * w₁ + y * w₂
    let R := D * (x*I*J + x*y^2 + f*y*J) + d * (x*(D^2 - f*d) + f*y*(2*f+y)) +
      h * (D*(f*D + y*(D-f)) + f*I*J + d*(D^2 + f*I))
    D^2 * J * LowerZero.q0 d y f x h 1 (f + v) =
      D^2 * J * R * s^2 + N * (D*J*(f*J + (f-d)*v) + v*y*h*s) + v*J*d*M*s := by
  dsimp only
  unfold LowerZero.q0 LowerZero.q00 LowerZero.q01 LowerZero.q02
  ring

/-- The physical first high ratio entry is nonnegative on the entire half-line
as soon as the first root gap is at most the central gap. -/
theorem first_nonnegative {d e f g h v : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 < f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hv : 0 ≤ v) (hdf : d ≤ f) :
    0 ≤ LowerZero.q0 d e f g h 1 (f + v) := by
  let D := g + f + e
  have hD : 0 < D := by dsimp [D]; positivity
  have hfD : f ≤ D := by dsimp [D]; linarith
  have hsq : 0 ≤ D^2 - f*d := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul hfD (hdf.trans hfD) hd hD.le)
  have hdiff := sub_nonneg.mpr hfD
  have hgap := sub_nonneg.mpr hdf
  have hid := moment_identity g f e d h v
  dsimp only at hid
  rw [show g + f + e = D from rfl] at hid
  apply nonneg_of_mul_nonneg_right (a := D^2 * (f+e)) _ (by positivity)
  rw [hid]
  positivity

end
end SPR.N6.Tail.HighZero
