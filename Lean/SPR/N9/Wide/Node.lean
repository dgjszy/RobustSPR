import SPR.N9.Wide.Tail
import SPR.N8.Horizontal.Jet
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The two extra odd factors pay for transporting the even edge
-/
namespace SPR.N9.Wide
noncomputable section

namespace Tail

variable {G : Geometry} (Q : Tail G)

open SPR.N8.Horizontal Filter Topology

private theorem jetF : Jet Q.full 1 (-2*Q.e + Q.μ) := by
  have hh : Jet Q.f 1 (-2*Q.e) := by
    refine ⟨Q.toShape.at_zero,?_⟩
    have h := hasDerivAt_id' (0:ℝ)
    convert! ((h.const_mul (2*Q.e)).const_sub 1).add ((h.pow 2).const_mul Q.C) using 1
    norm_num
  simpa only [one_mul] using! hh.mul (Jet.head Q.μ)

private theorem jetZ : Jet Q.Z 1 (2 * (-G.x + -G.y) + (2 * G.Δ + (-2*Q.e + Q.μ))) := by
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
open Shape
namespace Tail
variable {G : Geometry} (Q : Tail G)

theorem debit :
    W G * Q.slope ≤ Q.weight * (G.δ + G.m * G.F * G.ψ Q.σ) := by
  have hh : Q.slope < Q.toShape.slope := by
    unfold slope Shape.slope
    linarith only [Q.zp,Q.mp,Q.op]
  exact (mul_le_mul_of_nonneg_left hh.le (Wp G).le).trans (Q.toShape.charge.trans
    (le_mul_of_one_le_left
      (add_nonneg G.δp.le (mul_nonneg (mul_pos G.mp G.Fp).le (le_max_left _ _)))
      Q.phi1'.le))

variable (A : Q.Readings)

theorem touch_eq :
    (-A.F (-G.b)) * block G =
    -(od G (-G.b) * low G (-G.b)) * ((1 + G.b * Q.ζ) * (1 + G.b * Q.o)) := by
  have hh := A.touch
  rw [ev_node,tail] at hh
  linarith only [hh]

theorem upper_fee : W G * A.F 0 < Q.weight * G.V := by
  apply lt_of_mul_lt_mul_right _ (block_pos G).le
  have hs := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left A.node (Wp G)) (block_pos G)
  refine hs.trans_le ?_
  calc
    _ = W G * ((-A.F (-G.b)) * block G) * fee G / (1 + G.b * Q.ζ) := by ring
    _ = φ G * block G * rem G * (1 + G.b * Q.o) := by
      rw [Q.touch_eq A,← node_eq]
      have hb := G.bp
      have hz := Q.zp
      field_simp
    _ = Q.weight * rem G * block G := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rem_le G) (zero_lt_one.trans Q.phi1').le) (block_pos G).le

theorem upper_E :
    W G * A.E (-G.b) < Q.weight * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have h := mul_le_mul_of_nonneg_left A.rise (Wp G).le
  rw [Q.slope_identity A] at h
  linarith only [h,Q.upper_fee A,Q.debit]

end Tail

end
end SPR.N9.Wide
