import SPR.N9.FourthPair.Data

/-!
# Center derivative with both late distances retained
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

open Horizontal Filter Topology

private theorem jetF : Jet Q.f 1 (2 * -Q.ω + Q.μ) := by
  simpa only [one_pow, one_mul] using! (Jet.minus Q.ω).square.mul (Jet.head Q.μ)

private theorem jetZ : Jet Q.Z 1 (2 * (-G.x + -G.y) + (2 * G.Δ + (2 * -Q.ω + Q.μ))) := by
  simpa only [one_mul,one_pow] using! ((Jet.minus G.x).mul (Jet.minus G.y)).square.mul
    ((Jet.head G.Δ).square.mul Q.jetF)

private theorem jet_add (a : ℝ) : Jet (fun x => 1 + x / a) 1 (1 / a) := by
  simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using Jet.head (1 / a)

private theorem jetOdd :
    Jet (fun t => od G t * low G t * Q.tail t) 1
      (1 / G.s + -G.d + -G.j + 1 / G.c + (-G.K + -G.N + 1 / G.i) + (-Q.ζ + -Q.o)) := by
  simpa only [one_mul] using!
    (((((jet_add G.s).mul (Jet.minus G.d)).mul (Jet.minus G.j)).mul (jet_add G.c)).mul
      (((Jet.minus G.K).mul (Jet.minus G.N)).mul (jet_add G.i))).mul
        ((Jet.minus Q.ζ).mul (Jet.minus Q.o))

variable (A : Q.Readings)

theorem slope_identity : A.E 0 = A.F 0 + Q.slope := by
  let u := fun t => (1 + t) * (1 - G.h * t) * (1 - G.l * t) * (A.F t - A.E t)
  have hd : DifferentiableAt ℝ u 0 := by
    have hi := A.smooth 0
    unfold u
    fun_prop
  have he := Q.jetZ.same Q.jetOdd hd (by
    filter_upwards with t
    rw [A.base]
    unfold u ev
    ring)
  simp only [u,mul_zero,add_zero,sub_zero,one_mul] at he
  unfold slope
  linarith only [he]

include A in
theorem root_eq : Q.Z (-1) = od G (-1) * low G (-1) * Q.tail (-1) := by
  simpa [ev] using A.base (-1)

theorem even_eq : Q.Z (-G.b) = -(ev G (-G.b)) * A.E (-G.b) := by
  rw [A.base]
  linarith only [A.touch]


end Tail

end
end SPR.N9.FourthPair

