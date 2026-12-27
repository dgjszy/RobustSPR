import SPR.N8.Long33.Seventh
import SPR.N8.Long33.Early
import SPR.N8.Long33.Intercept

/-!
# The two - pole readings in the coordinates of the intersection lemma
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Frame

variable (R : Frame)

theorem scene_n : R.scene.n = R.n := by
  change 1 + (R.n - 1) = _
  ring

theorem scene_E : R.scene.E = R.E := by
  change R.n - 1 + (1 - R.v) = R.n - R.v
  ring

theorem scene_C : R.scene.C = R.C := by
  change R.n - 1 + (R.δ - R.n) = R.δ - 1
  ring

theorem scene_δ : R.scene.δ = R.δ := by
  rw [Scene.δ, scene_n]
  exact add_sub_cancel _ _

theorem scene_L : R.scene.L = R.L := by
  change R.δ - R.n + (R.l - R.δ) = R.l - R.n
  ring

theorem scene_U : R.scene.U = R.n + R.τ := by rw [Scene.U, scene_n]; rfl

theorem scene_s : R.scene.s = R.s := by rw [Scene.s, scene_n]; rfl

theorem scene_price : R.scene.price = R.C / (R.z * R.δ) * R.floor := by
  rw [Scene.price, scene_C, scene_s, scene_δ, scene_n]
  rfl

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem scene_valid (h : 1 ≤ R.C) : R.scene.Valid :=
  ⟨H.zp, H.Dp, sub_pos.mpr (H.dq.trans H.ql), H.τp, H.mp, H.m1, R.scene_s ▸ H.s_lt,
    R.scene_C ▸ h⟩

/-- Keep the two original poles and both original observation points. -/
def poles : R.scene.Poles where
  P := R.P
  Q := R.Q
  g := R.g
  A := R.left
  b := R.right
  gp := H.gp
  gz := sub_lt_sub_left H.h1 _
  Ap := H.left_pos
  bp := H.right_pos
  pp := H.Pp
  pd := sub_lt_sub_right H.pδ _
  dq := sub_lt_sub_right H.dq _
  ql := by rw [R.scene_L]; exact sub_lt_sub_right H.ql _

theorem j_bound :
    R.scene.j ≤ (R.n - R.v) / (R.n * R.O) * (R.N * R.b R.n / (R.n - R.k)) := by
  have he : 0 < R.n - R.v := sub_pos.mpr (H.v1.trans H.n1)
  have hn := H.np
  have hz := H.zp
  have hd := H.δp
  have ho := H.Op
  have ht := H.τp
  have hj : 0 < R.n ^ 2 + R.n + 1 := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left H.atN_unit.le
    (div_pos he (mul_pos hn ho)).le)
  rw [Scene.j, Scene.k, Scene.f, Scene.den, R.scene_E, R.scene_n, R.scene_δ]
  change (R.n - R.v) * ((R.n ^ 2 + R.n + 1) * (1 + 2 * R.τ)) /
    (R.n * R.z * ((R.n + 2) * (R.n * R.δ + 2 * R.τ * (R.δ + R.z)))) ≤ _
  field_simp
  rw [mul_comm _ R.O]
  exact H.capO.le

end Valid

end
end SPR.N8.Tail33
