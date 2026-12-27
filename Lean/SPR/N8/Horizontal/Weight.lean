import SPR.N8.Horizontal.Mapped

/-!
# The odd width between the poles

The normalized difference has two simple pole factors y z. The
remaining factor is a smooth function on y+s z > 0.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)


def rate (F : Frame) :=
  P.m * (P.d - P.c) ^ 2 * F.s * (P.j - P.d) / Q.eval P.d

def weight (F : Frame) (y z : ℝ) :=
  let t := node P.c P.d F.s y z
  P.rate F * t * P.D.eval t * (y + F.s * chi P.c P.d P.j * z) * (y + F.s * z) ^ 5

theorem dj : P.d < P.j := P.dy.trans P.yj

theorem rate_pos (F : Frame) : 0 < P.rate F :=
  div_pos (mul_pos (mul_pos (mul_pos P.mp (sq_pos_of_pos
    (sub_pos.mpr P.cd))) F.sp) (sub_pos.mpr P.dj)) P.pos_d

theorem gap_form (F : Frame) {y z : ℝ} (he : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * Q.eval (node P.c P.d F.s y z) =
      (y + F.s * z) ^ 8 * S.eval (node P.c P.d F.s y z) +
        Q.eval P.d * (y * z * P.weight F y z) := by
  let t := node P.c P.d F.s y z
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
  have h₄ : (y+F.s*z)^8*third P.toLayout t =
      ((P.c-P.d)*y)*((P.d-P.c)*F.s*z)*((P.j-P.d)*(y+F.s*chi P.c P.d P.j*z))*(y+F.s*z)^5 := by
    rw [← h₁,← h₂,← h₃,third]
    rw [show (8:ℕ) = 1+1+1+5 by decide,pow_add,pow_add,pow_add,pow_one]
    ac_rfl
  have h₅ : (y+F.s*z)^8*(t*(P.m*third P.toLayout t)*P.D.eval t) =
      -(Q.eval P.d*(y*z*P.weight F y z)) := by
    rw [show (y+F.s*z)^8*(t*(P.m*third P.toLayout t)*P.D.eval t) =
      t*P.m*P.D.eval t*((y+F.s*z)^8*third P.toLayout t) by ac_rfl,h₄]
    unfold weight rate
    have := P.pos_d
    rw [← neg_sub P.d P.c]
    dsimp only
    change _ = -(Q.eval P.d*(y*z*
      (P.m*(P.d-P.c)^2*F.s*(P.j-P.d)/Q.eval P.d*t*P.D.eval t*
      (y+F.s*chi P.c P.d P.j*z)*(y+F.s*z)^5)))
    field_simp
  change _ = (y+F.s*z)^8*S.eval t + _
  rw [P.gap,mul_add,h₅]
  abel

end Data

end
end SPR.N8.Horizontal
