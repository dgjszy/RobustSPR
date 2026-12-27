import SPR.N8.Vertical.Transform

/-!
# The even width and its two simple pole factors
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

open Horizontal (Frame chi node node_id)

def rate (F : Frame) :=
  P.p * (P.d - P.r) * (P.d - P.c) ^ 2 * F.s * (P.j - P.d) / S.eval P.d

def weight (F : Frame) (y z : ℝ) :=
  let t := node P.c P.d F.s y z
  P.rate F * P.E.eval t * (y + F.s * chi P.c P.d P.r * z)*
    (y + F.s * chi P.c P.d P.j * z) * (y + F.s * z) ^ 4

theorem rate_pos (F : Frame) : 0 < P.rate F :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos P.pp (sub_pos.mpr (P.rc.trans P.cd)))
    (sq_pos_of_pos (sub_pos.mpr P.cd))) F.sp) (sub_pos.mpr P.dj)) P.pos_d

theorem price_d (F : Frame) : P.weight F 1 0 = P.rate F * P.E.eval P.d := by
  simp [weight,node]

set_option maxHeartbeats 650000 in
-- Homogeneous expansion of four factors and two copies of the pole distance.
theorem gap_form (F : Frame) {y z : ℝ} (he : y + F.s * z ≠ 0) :
    (y + F.s * z) ^ 8 * S.eval (node P.c P.d F.s y z) =
      (y + F.s * z) ^ 8 * Q.eval (node P.c P.d F.s y z) +
        S.eval P.d * (y * z * P.weight F y z) := by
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
  have hr : (P.r-t)*(y+F.s*z) = (P.r-P.d)*(y+F.s*chi P.c P.d P.r*z) :=
    node_id (P.rc.trans P.cd).ne he
  have h₄ : (y+F.s*z)^8*four P.toLayout t =
      ((P.r-P.d)*(y+F.s*chi P.c P.d P.r*z))*((P.c-P.d)*y)*((P.d-P.c)*F.s*z)*
      ((P.j-P.d)*(y+F.s*chi P.c P.d P.j*z))*(y+F.s*z)^4 := by
    rw [← hr,← h₁,← h₂,← h₃,four]
    rw [show (8:ℕ) = 1+1+1+1+4 by decide,pow_add,pow_add,pow_add,pow_add,pow_one]
    ac_rfl
  change _ = (y+F.s*z)^8*Q.eval t + _
  rw [P.gap,mul_add]
  congr 1
  change (y+F.s*z)^8*(P.p*four P.toLayout t*P.E.eval t) = _
  rw [show (y+F.s*z)^8*(P.p*four P.toLayout t*P.E.eval t) =
    P.p*P.E.eval t*((y+F.s*z)^8*four P.toLayout t) by ac_rfl,h₄]
  unfold weight rate
  have := P.pos_d
  rw [← neg_sub P.d P.c,← neg_sub P.d P.r]
  dsimp only
  unfold t
  field_simp

end Sheets

end
end SPR.N8.Vertical
