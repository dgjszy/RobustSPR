import SPR.N8.Stack.Pole

/-!
# Removing the late factor on every earlier chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

def Q (A : Central.Data) (t : ℝ) := wall A.N A.n t
def g (t : ℝ) := P.L.val t/t

theorem amount {t : ℝ} (ht : 0 < t) (hn : t < A.N) :
    A.g t * Q A t = P.g t * P.R.val t := by
  have h₁ := sub_pos.mpr hn
  have h₂ := sub_pos.mpr (hn.trans A.Nn)
  have h₃ := A.pos
  unfold Central.Data.g G Z J g Q wall
  rw [P.factor,sub_zero]
  field_simp

variable (hm : A.b < P.R.m)
include hm

theorem wall_fall : P.R.val A.y * Q A A.x < P.R.val A.x * Q A A.y := by
  have h := P.fall hm
  dsimp only at h
  have hv := dist_small A.xy A.yN
  have hl := dist_small A.xy (A.yh.trans A.hl)
  have hn := dist_small A.xy A.yn
  have he := h.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hv.1 hl.2) hn.1) P.px.2)
  have h₁ := sub_pos.mpr A.yN
  have h₂ := sub_pos.mpr (A.xy.trans A.yN)
  have h₃ := sub_pos.mpr A.yn
  have h₄ := sub_pos.mpr (A.xy.trans A.yn)
  simp only [Chord.dist,abs_sub_comm A.y A.N,abs_sub_comm A.x A.N,
    abs_sub_comm A.y A.n,abs_sub_comm A.x A.n,abs_of_pos h₁,abs_of_pos h₂,
    abs_of_pos h₃,abs_of_pos h₄] at he
  unfold Q wall
  field_simp at he
  linarith only [he]

theorem earlier {t u : ℝ} (ht : t < u) (hu : u ≤ A.d) :
    P.R.val u * Q A t < P.R.val t * Q A u :=
  from_right A.Np.le A.xy A.yN A.Nn ht (ht.le.trans (hu.trans A.dx.le))
    (hu.trans (A.dx.trans A.xy).le) (P.wall_fall hm)

theorem small₀ : P.R.p < A.N * A.n :=
  initial A.Np.le A.xp A.xy A.yN A.Nn (P.wall_fall hm)

theorem pos {t : ℝ} (hu : t ≤ A.d) : 0 < P.R.val t := by
  have he := from_right A.Np.le A.xy A.yN A.Nn (hu.trans_lt A.dx) (hu.trans A.dx.le)
    A.xy.le (P.wall_fall hm)
  exact pos_of_mul_pos_left ((mul_pos P.px.2 (mul_pos
    (sub_pos.mpr (hu.trans_lt A.dN)) (sub_pos.mpr (hu.trans_lt (A.dN.trans A.Nn))))).trans he)
    (mul_pos (sub_pos.mpr (A.xy.trans A.yN)) (sub_pos.mpr (A.xy.trans A.yn))).le

end Slice

end
end SPR.N8.Stack
