import SPR.N6.Algebra.Tail.QuadraticCore

/-!
# The upper-ratio quadratic in each frequency coordinate

The four contact weights give the leading coefficient by a divided difference.
The linear and constant pole terms use the value and derivative of the even
width at the outer contact. Keeping the formulas ring-polymorphic lets the
sign proof and the physical-source identities use precisely the same input.
-/
namespace SPR.N6.Tail.UpperRatio

/-- Power coefficients in increasing order. -/
structure Quad (R : Type) where
  constant : R
  linear : R
  square : R

/-- Three homogeneous coordinates of the outer-root reconstruction. -/
structure Width (R : Type) where
  mass : R
  left : R
  right : R

section Formula
variable {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [Pow R ℕ] [OfNat R 1] [OfNat R 2]

/-- The three physical widths in the order constant, quadratic, linear. -/
def widths (A e f g x y z : R) : Width R :=
  let D := e+f+g
  let L := D+f
  let N := (e+f)*D
  let c := A+D
  ⟨L*x + (A^2*L + (2*A+e)*N)*y + (A*L+N)*z,
   f*(f+g)*(x+A*z+A^2*y), f*(e+f)*(x+c*z+c^2*y)⟩

/-- High frequency uses v=t-b. Low frequency uses the homogeneous pair
(t,B-t), so that zero frequency is evaluated without dividing by t. -/
def quadratic (low : Bool) (A e f g : R) (w : Width R) : Quad R :=
  let I := e+f
  let J := f+g
  let D := e+f+g
  let B := A+e
  let b := A+I
  let c := A+D
  let S := w.mass
  let d := w.left
  let h := w.right
  let den1 := (I*S+d)*(D*S+d)
  let den2 := (D*S+h)*(J*S+h)
  let mix := ((A*S-d)*(A+B)+b*c*S)*den2 + (A*B*S+(c*S+h)*(b+c))*den1
  let wA := (D*S+h)*f*J
  let wB := (J*S+h)*I*D
  let wb := (I*S+d)*D*J
  let wc := (D*S+d)*I*f
  let W := wA+wB+wb+wc
  let left := e*wB+I*wb+D*wc
  let right := D*W-left
  let GA := left*e*(D*S+h)
  let GB := (e*W-left)*e*(J*S+h)
  let Gb := -(I*W-left)*g*(I*S+d)
  let j := e*f*I
  let K := e*(Gb-GB)-f*(GB-GA)-j*D*S*W
  let leading := D^2*(j*f*W*den1*den2+mix*K)
  if low then
    let Q := h*J*D
    let Q' := h*(D+J)-D*J*S+(D*S+d)*g
    let lin := mix*j*((D*W-2*right)*Q+D*right*Q')
    let con := mix*j*D*right*Q
    ⟨leading*J^2-lin*J+con, 2*leading*J*c-lin*(J+c)+2*con, leading*c^2-lin*c+con⟩
  else
    let Q := d*I*D
    let Q' := I*D*S-e*(D*S+h)-d*(D+I)
    let lin := mix*j*((D*W-2*left)*Q-D*left*Q')
    let con := mix*j*D*left*Q
    ⟨leading*I^2-lin*I+con, 2*leading*I-lin, leading⟩

end Formula

/-- Evaluate on a closed projective frequency interval, including either endpoint. -/
def Quad.eval (p : Quad ℝ) (u v : ℝ) : ℝ :=
  p.constant*u^2 + p.linear*u*v + p.square*v^2

end SPR.N6.Tail.UpperRatio
