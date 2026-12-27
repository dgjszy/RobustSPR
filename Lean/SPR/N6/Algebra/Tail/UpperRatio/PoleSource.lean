import SPR.N6.Algebra.Tail.UpperRatio.Quadratics

/-! Divided differences and principal parts recover the exact sextic mixed core
in both frequency charts, also at the contacts where the quartic has a double zero. -/
namespace SPR.N6.Tail.UpperRatio

/-- The projectively scaled correction quotient. The coordinate is `τ = t - B`.
The arguments `d,h` represent `S*(A-a), S*(C-c)`, respectively. -/
def poleZero (upper : Bool) (S d e f g h τ : ℝ) : ℝ :=
  let I := e + f
  let J := f + g
  let D := e + f + g
  let wA := (D * S + h) * f * J
  let wB := (J * S + h) * I * D
  let wb := (I * S + d) * D * J
  let wc := (D * S + d) * I * f
  let W := wA + wB + wb + wc
  let R := e * wB + I * wb + D * wc
  let Rc := D * W - R
  let GA := R * e * (D * S + h)
  let GB := (e * W - R) * e * (J * S + h)
  let Gb := -(I * W - R) * g * (I * S + d)
  let j := e * f * I
  let K := e * (Gb - GB) - f * (GB - GA) - j * D * S * W
  if upper then
    let Q := h * J * D
    let Q' := h * (D + J) - D * J * S + (D * S + d) * g
    K * D ^ 2 * (τ - J) ^ 2 + j * ((D * W - 2 * Rc) * Q + D * Rc * Q') * (τ - J) +
      j * D * Rc * Q
  else
    let Q := d * I * D
    let Q' := I * D * S - e * (D * S + h) - d * (D + I)
    K * D ^ 2 * (τ + e) ^ 2 - j * ((D * W - 2 * R) * Q - D * R * Q') * (τ + e) +
      j * D * R * Q

set_option maxHeartbeats 12000000 in
/-- Both scaled pole formulas reproduce the original Lean zero source on the
physical slice, including the two contact frequencies. -/
theorem poleZero_eq_source (upper : Bool) (d e f g h τ : ℝ) (hf : f ≠ 0) :
    poleZero upper 1 d e f g h τ =
      e * f ^ 2 * (e + f) * (e + f + g) *
      (if upper then LowerZero.q1 else LowerZero.q0) d e f g h ((e + f + g) / f) τ := by
  cases upper <;>
    simp only [poleZero, Bool.false_eq_true, if_false, if_true, LowerZero.q0, LowerZero.q1,
      LowerZero.q00, LowerZero.q01, LowerZero.q02, LowerZero.q10, LowerZero.q11, LowerZero.q12] <;>
    field_simp [hf] <;> ring

/-- Combine the scaled correction with the baseline square before splitting in frequency. -/
def poleCore (upper : Bool) (S d A e f g h t : ℝ) : ℝ :=
  let I := e + f
  let J := f + g
  let D := e + f + g
  let B := A + e
  let b := A + I
  let c := A + D
  let den1 := (I * S + d) * (D * S + d)
  let den2 := (D * S + h) * (J * S + h)
  let W := (D * S + h) * f * J + (J * S + h) * I * D +
    (I * S + d) * D * J + (D * S + d) * I * f
  let mix := ((A * S - d) * (A + B) + b * c * S) * den2 +
    (A * B * S + (c * S + h) * (b + c)) * den1
  e * f ^ 2 * I * D ^ 2 * W * den1 * den2 * (t - (if upper then c else A)) ^ 2 +
    mix * poleZero upper S d e f g h (t - B)

set_option maxHeartbeats 4000000 in
/-- On the actual slice the full expression is a positive multiple of the existing core
when `e,f,g > 0`. This identity itself requires only `f ≠ 0`. -/
theorem poleCore_eq_source (upper : Bool) (d A e f g h t : ℝ) (hf : f ≠ 0) :
    poleCore upper 1 d A e f g h t =
      e * f ^ 2 * (e + f) * (e + f + g) *
        Tail.RootSource.core upper (A-d) A (A+e) (A+(e+f)) (A+(e+f+g)) (A+(e+f+g)+h)
          ((e+f+g)/f) t := by
  let I := e + f
  let J := f + g
  let D := e + f + g
  let B := A + e
  let b := A + I
  let c := A + D
  let W := (D+h)*f*J + (J+h)*I*D + (I+d)*D*J + (D+d)*I*f
  let d₁ := (I+d)*(D+d)
  let d₂ := (D+h)*(J+h)
  let M := ((A-d)*(A+B)+b*c)*d₂ + (A*B+(c+h)*(b+c))*d₁
  let Z := (if upper then LowerZero.q1 else LowerZero.q0) d e f g h (D/f) (t-B)
  have hw : Tail.RootSource.weight (A-d) A B b c (c+h) (D/f) = D*W := by
    dsimp [Tail.RootSource.weight, W, I, J, D, B, b, c]
    field_simp [hf]
    ring
  have h₁ : Tail.RootSource.den1 (A-d) b c = d₁ := by
    dsimp [Tail.RootSource.den1, b, c, d₁]
    ring
  have h₂ : Tail.RootSource.den2 A B (c+h) = d₂ := by
    dsimp [Tail.RootSource.den2, B, c, d₂, D, J]
    ring
  have hm : Tail.RootSource.mixture (A-d) A B b c (c+h) = M := by
    unfold Tail.RootSource.mixture
    rw [h₁, h₂]
  have hd : A - (A-d) = d := by ring
  have he : A+e-A = e := by ring
  have hf' : A+(e+f)-(A+e) = f := by ring
  have hg : A+(e+f+g)-(A+(e+f)) = g := by ring
  have hh : A+(e+f+g)+h-(A+(e+f+g)) = h := by ring
  have hz : Tail.RootSource.zero upper (A-d) A B b c (c+h) (D/f) t = Z := by
    dsimp only [Tail.RootSource.zero, Z, I, J, D, B, b, c]
    rw [hd, he, hf', hg, hh]
  change poleCore upper 1 d A e f g h t =
    e*f^2*I*D * Tail.RootSource.core upper (A-d) A B b c (c+h) (D/f) t
  rw [Tail.RootSource.core, h₁, h₂, hw, hm, hz]
  simp only [poleCore, mul_one, poleZero_eq_source _ _ _ _ _ _ _ hf]
  change e*f^2*I*D^2*W*d₁*d₂*(t-(if upper then c else A))^2 + M*(e*f^2*I*D*Z) =
    e*f^2*I*D*(d₁*d₂*(D*W)*(t-(if upper then c else A))^2+M*Z)
  ring

end SPR.N6.Tail.UpperRatio
