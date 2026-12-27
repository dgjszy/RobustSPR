import SPR.N8.Tail33.Later
import SPR.N8.Tail33.Even
import SPR.N8.Tail33.Floor
import SPR.N8.Lane33.Exclude

/-!
# The divided two - pole function and the pivot secant
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Frame

variable (R : Frame)

def left := R.Y * R.l * (R.h - R.d) * (R.j - R.h) / (R.d * R.j * (R.l - R.h))
def right := R.Y * R.h * (R.l - R.d) * (R.l - R.j) / (R.d * R.j * (R.l - R.h))
def M (t : ℝ) := R.left / (R.h - t) + R.right / (R.l - t)
def slope := R.left / ((R.p - R.h) * (R.q - R.h)) + R.right / ((R.l - R.p) * (R.l - R.q))
def angle := (R.p - R.n) * (R.q + R.τ) / (R.n + R.τ)
def intercept := R.M R.p - R.angle * R.slope
def step := (R.δ - R.n) / (R.δ - R.y) * ((R.y - R.k) / (R.n - R.k))

/-- The data for the long interval comparison. -/
def scene : Scene := ⟨R.z, R.D, R.l - R.δ, R.τ, R.m⟩

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem left_pos : 0 < R.left :=
  div_pos (mul_pos (mul_pos (mul_pos H.Yp H.lp)
    (sub_pos.mpr (H.d1.trans H.h1))) (sub_pos.mpr H.hj))
      (mul_pos (mul_pos H.dp H.jpos) (sub_pos.mpr (H.hn.trans H.nl)))

theorem right_pos : 0 < R.right :=
  div_pos (mul_pos (mul_pos (mul_pos H.Yp H.hp)
    (sub_pos.mpr (H.d1.trans H.l1))) (sub_pos.mpr H.jl))
      (mul_pos (mul_pos H.dp H.jpos) (sub_pos.mpr (H.hn.trans H.nl)))

theorem slope_pos : 0 < R.slope :=
  add_pos (div_pos H.left_pos (mul_pos (sub_pos.mpr H.hpt) (sub_pos.mpr H.hq)))
    (div_pos H.right_pos (mul_pos (sub_pos.mpr H.pl) (sub_pos.mpr H.ql)))

theorem angle_pos : 0 < R.angle :=
  div_pos (mul_pos (sub_pos.mpr H.npt) (add_pos_of_pos_of_nonneg H.qp H.τp))
    (add_pos_of_pos_of_nonneg H.np H.τp)

theorem angle_gt : R.p - R.n < R.angle := by
  rw [Frame.angle, lt_div_iff₀ (add_pos_of_pos_of_nonneg H.np H.τp)]
  exact mul_lt_mul_of_pos_left (add_lt_add_left H.nq _) H.Pp

theorem stepGt : 1 < R.step := by
  have h₁ := (one_lt_div (sub_pos.mpr H.yδ)).mpr (sub_lt_sub_left H.ny R.δ)
  have h₂ := (one_lt_div (sub_pos.mpr H.kn)).mpr (sub_lt_sub_right H.ny R.k)
  exact h₁.trans (lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₂)

theorem stepPos : 0 < R.step := zero_lt_one.trans H.stepGt

theorem difference {t : ℝ} (hh : R.h ≠ t) (hl : t < R.l) :
    R.Y - t * R.M t = R.N / R.O * R.line t := by
  have hd := H.dp
  have hj := H.jpos
  have hn := H.Np
  have ho := H.Op
  have h₁ := sub_ne_zero.mpr hh
  have h₂ := sub_pos.mpr hl
  have h₃ := sub_pos.mpr (H.hn.trans H.nl)
  unfold Frame.M Frame.left Frame.right Frame.line
  field_simp
  ring

theorem secant : R.M R.q - R.M R.p = (R.q - R.p) * R.slope := by
  have h₁ := sub_pos.mpr H.hpt
  have h₂ := sub_pos.mpr H.hq
  have h₃ := sub_pos.mpr H.pl
  have h₄ := sub_pos.mpr H.ql
  unfold Frame.M Frame.slope
  rw [← neg_sub R.q R.h, ← neg_sub R.p R.h]
  field_simp
  ring

end Valid

end
end SPR.N8.Tail33
