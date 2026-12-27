import SPR.N9.Roof.Ratio

/-!
# The full odd width pulled back through both late poles
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace Model
variable {S Q : ℝ[X]} (P : Model S Q)

def rate (F : Frame) :=
  P.m * P.d * (P.d - P.c) ^ 2 * F.s * (P.j - P.d) * (P.z - P.d) / Q.eval P.d

def weight (F : Frame) (y z : ℝ) :=
  let t := node P.c P.d F.s y z
  P.rate F * P.D.eval t * (y + F.s * chi P.c P.d P.j * z) * (y + F.s * P.Z * z) *
    (y + F.s * (P.c / P.d) * z) * (y + F.s * z) ^ 4

theorem rate_pos (F : Frame) : 0 < P.rate F :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos P.mp P.dp)
    (sq_pos_of_pos (sub_pos.mpr P.cd))) F.sp) (sub_pos.mpr P.dj))
    (sub_pos.mpr P.dz)) P.pos_d

theorem at_high (F : Frame) : P.weight F 1 0 = P.rate F * P.D.eval P.d := by
  simp [weight,node]

theorem wp (F : Frame) : 0 < P.weight F 1 0 := by
  rw [P.at_high]
  exact mul_pos (P.rate_pos F) (P.dpay P.d P.dp)

theorem gap_form (F : Frame) {y z : ℝ} (he : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 9 * Q.eval (node P.c P.d F.s y z) =
      (y + F.s * z) ^ 9 * S.eval (node P.c P.d F.s y z) +
        Q.eval P.d * (y * z * P.weight F y z) := by
  let t := node P.c P.d F.s y z
  have h₀ : t*(y+F.s*z) = P.d*(y+F.s*(P.c/P.d)*z) := by
    have := P.dp
    unfold t node
    field_simp
  have h₁ : (P.c-t)*(y+F.s*z) = (P.c-P.d)*y := by
    unfold t node
    field_simp
    ring
  have h₂ : (P.d-t)*(y+F.s*z) = (P.d-P.c)*F.s*z := by
    unfold t node
    field_simp
    ring
  have h₃ : (P.j-t)*(y+F.s*z) = (P.j-P.d)*(y+F.s*chi P.c P.d P.j*z) :=
    node_id P.dj.ne' he
  have h₄ : (P.z-t)*(y+F.s*z) = (P.z-P.d)*(y+F.s*P.Z*z) :=
    node_id P.dz.ne' he
  have h₅ : (y+F.s*z)^9*(t*third P.toLayout t*(P.z-t)) =
      (P.d*(y+F.s*(P.c/P.d)*z))*((P.c-P.d)*y)*((P.d-P.c)*F.s*z)*
      ((P.j-P.d)*(y+F.s*chi P.c P.d P.j*z))*((P.z-P.d)*(y+F.s*P.Z*z))*
        (y+F.s*z)^4 := by
    rw [← h₀,← h₁,← h₂,← h₃,← h₄,third]
    rw [show (9:ℕ) = 1+1+1+1+1+4 by decide,pow_add,pow_add,pow_add,pow_add,pow_add,pow_one]
    ac_rfl
  have h₆ : (y+F.s*z)^9*((t*P.m*third P.toLayout t)*(P.z-t)*P.D.eval t) =
      -(Q.eval P.d*(y*z*P.weight F y z)) := by
    rw [show (y+F.s*z)^9*((t*P.m*third P.toLayout t)*(P.z-t)*P.D.eval t) =
      P.m*P.D.eval t*((y+F.s*z)^9*(t*third P.toLayout t*(P.z-t))) by ac_rfl,h₅]
    unfold weight rate
    rw [← neg_sub P.d P.c]
    dsimp only
    rw [mul_left_comm (Q.eval P.d) (y*z)]
    simp only [← mul_assoc]
    rw [mul_assoc _ (Q.eval P.d), mul_div_cancel₀ _ P.pos_d.ne']
    simp only [neg_mul, mul_neg, pow_two]
    unfold t
    ring
  change _ = (y+F.s*z)^9*S.eval t + _
  rw [P.gap,mul_add,h₆]
  abel

end Model
end
end SPR.N9.Roof

