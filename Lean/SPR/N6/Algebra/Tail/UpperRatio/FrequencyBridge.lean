import SPR.N6.Algebra.Tail.UpperRatio.PoleSource

/-! Polynomial identities between the homogeneous frequency tests and the
source. Neither identity divides by the frequency or a contact difference. -/
namespace SPR.N6.Tail.UpperRatio

theorem frequency_identity (low : Bool) (A e f g t : ℝ) (w : Width ℝ) :
    (quadratic low A e f g w).eval (if low then t else 1)
      (if low then A+e-t else t-(A+(e+f))) =
    (if low then (A+e)^2 else 1) * poleCore low w.mass w.left A e f g w.right t := by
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
  let mix := ((A*S-d)*(A+B)+b*c*S)*den2+(A*B*S+(c*S+h)*(b+c))*den1
  let wA := (D*S+h)*f*J
  let wB := (J*S+h)*I*D
  let wb := (I*S+d)*D*J
  let wc := (D*S+d)*I*f
  let W := wA+wB+wb+wc
  let l := e*wB+I*wb+D*wc
  let n := D*W-l
  let j := e*f*I
  let GA := l*e*(D*S+h)
  let GB := (e*W-l)*e*(J*S+h)
  let Gb := -(I*W-l)*g*(I*S+d)
  let K := e*(Gb-GB)-f*(GB-GA)-j*D*S*W
  let leading := D^2*(j*f*W*den1*den2+mix*K)
  have hbase : e*f^2*I*D^2*W*den1*den2 + mix*(K*D^2) = leading := by
    dsimp only [leading,j]
    ring
  cases low
  · let Q := d*I*D
    let v₁ := (D*W-2*l)*Q-D*l*(I*D*S-e*(D*S+h)-d*(D+I))
    change (leading*I^2-mix*j*v₁*I+mix*j*D*l*Q)*1^2+
      (2*leading*I-mix*j*v₁)*1*(t-b)+leading*(t-b)^2 =
      1*(e*f^2*I*D^2*W*den1*den2*(t-A)^2+
        mix*(K*D^2*(t-B+e)^2-j*v₁*(t-B+e)+j*D*l*Q))
    have hτ : t-B+e = t-A := by dsimp [B]; ring
    rw [hτ]
    dsimp only [b]
    clear_value v₁ Q leading K mix den1 den2 j W l n D I J B b c wA wB wb wc GA GB Gb S d h
    linear_combination -(t-A)^2*hbase
  · let Q := h*J*D
    let v₁ := (D*W-2*n)*Q+D*n*(h*(D+J)-D*J*S+(D*S+d)*g)
    change (leading*J^2-mix*j*v₁*J+mix*j*D*n*Q)*t^2+
      (2*leading*J*c-mix*j*v₁*(J+c)+2*(mix*j*D*n*Q))*t*(B-t)+
      (leading*c^2-mix*j*v₁*c+mix*j*D*n*Q)*(B-t)^2 =
      B^2*(e*f^2*I*D^2*W*den1*den2*(t-c)^2+
        mix*(K*D^2*(t-B-J)^2+j*v₁*(t-B-J)+j*D*n*Q))
    have hc : c = B+J := by dsimp [c,D,B,J]; ring
    rw [hc]
    clear_value v₁ Q leading K mix den1 den2 j W l n D I J B b c wA wB wb wc GA GB Gb S d h
    linear_combination -B^2*(t-(B+J))^2*hbase

end SPR.N6.Tail.UpperRatio
