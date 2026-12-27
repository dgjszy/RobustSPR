import SPR.N9.Prism.Model

/-!
# The true quartic width in the projected difference
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

open Chord Middle

namespace Model

variable {S Q : ℝ[X]} (P : Model S Q)


def rate (F : Frame) :=
  P.m * (P.d - P.c) ^ 2 * F.s * (P.j - P.d) / Q.eval P.d

def weight (F : Frame) (y z : ℝ) :=
  let t := node P.c P.d F.s y z
  P.rate F * P.D.eval t * (y + F.s * chi P.c P.d P.j * z) * (y + F.s * z) ^ 5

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
  have h₅ : (y+F.s*z)^8*((P.m*third P.toLayout t)*P.D.eval t) =
      -(Q.eval P.d*(y*z*P.weight F y z)) := by
    rw [show (y+F.s*z)^8*((P.m*third P.toLayout t)*P.D.eval t) =
      P.m*P.D.eval t*((y+F.s*z)^8*third P.toLayout t) by ac_rfl,h₄]
    unfold weight rate
    have := P.pos_d
    rw [← neg_sub P.d P.c]
    dsimp only
    change _ = -(Q.eval P.d*(y*z*
      (P.m*(P.d-P.c)^2*F.s*(P.j-P.d)/Q.eval P.d*P.D.eval t*
      (y+F.s*chi P.c P.d P.j*z)*(y+F.s*z)^5)))
    field_simp
  change _ = (y+F.s*z)^8*S.eval t + _
  rw [P.gap,mul_add,h₅]
  abel

end Model

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem weight_bound {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < y + F.s * z) :
    P.weight F y z ≤ P.weight F 1 0 * (y + F.h * z) * (y + F.s * z) ^ 5 := by
  have hs := F.sp
  have hc := P.cp
  have hd := P.dp
  have hx : 0 < node P.c P.d F.s y z := by
    refine div_pos ?_ he
    rcases hy.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      rw [mul_assoc P.c]
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hc he)
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hu : node P.c P.d F.s y z ≤ P.d := by
    rw [node,div_le_iff₀ he]
    linarith only [mul_nonneg (sub_nonneg.mpr P.cd.le) (mul_nonneg hs.le hz)]
  have hh : F.s*chi P.c P.d P.j ≤ F.h := by
    rw [← p.y]
    exact mul_le_mul_of_nonneg_left (chi_late P.cd P.dy P.yj).le hs.le
  have h₁ := zero_lt_one.trans (chi_one P.cd P.dj)
  have h₂ := P.rate_pos F
  have h₃ := P.dpay _ hx
  have h₄ := P.dpay _ hd
  have h₅ := P.dmono hx hu
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left h₅ h₂.le)
    (add_le_add_right (mul_le_mul_of_nonneg_right hh hz) y)
    (by positivity) (by positivity)
  have ht : P.weight F 1 0 = P.rate F*P.D.eval P.d := by simp [Model.weight,node]
  rw [ht]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg he.le _)

end View

end
end SPR.N9.Prism

