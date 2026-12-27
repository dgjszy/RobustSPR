import SPR.N8.Twin.Reading
import SPR.N8.Twin.Disk

/-!
# The late component and the three right distances

The early quadratic divided by t increases on the late interval, so
its contribution can be removed from the upper bound.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Initial

variable {S : ℝ[X]} (P : Initial S)

theorem both {t : ℝ} (ht : 0 < t) (hs : 0 < S.eval t) :
    0 < P.A.val t ∧ 0 < P.B.val t := by
  rw [P.fact] at hs
  have hh := pos_of_mul_pos_left (pos_of_mul_pos_left hs (sq_nonneg _)) (sq_nonneg _)
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left hh (P.B.nn ht.le)) P.top.le,
    pos_of_mul_pos_right hh (mul_nonneg P.top.le (P.A.nn ht.le))⟩

theorem ratio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let f := Chord.dist x y
    ratio x y S = (P.A.val y / P.A.val x) * (P.B.val y / P.B.val x) * (f P.u ^ 2 * f P.v ^ 2) := by
  have ht := P.top
  simp only [ratio,P.fact,abs_mul,abs_pow,Chord.dist,div_pow,abs_of_pos ht,
    abs_of_nonneg (P.A.nn hx.le),abs_of_nonneg (P.A.nn hy.le),abs_of_nonneg (P.B.nn hx.le),
    abs_of_nonneg (P.B.nn hy.le),abs_sub_comm P.v,abs_sub_comm P.u]
  field_simp

theorem tail_ratio :
    let f := Chord.dist P.x P.y
    P.B.val P.y / P.B.val P.x < f P.j * f P.g * f P.n := by
  have h := P.high
  unfold Upper at h
  rw [P.ratio_eq P.xp P.yp] at h
  have hl : P.y/P.x ≤ P.A.val P.y/P.A.val P.x := by
    rw [div_le_div_iff₀ P.xp (P.both P.xp P.sx').1,mul_comm P.y,← sub_nonneg,P.A.chord]
    have h₂ : P.A.p < P.x*P.y := P.small.trans (by
      rw [sq]
      exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg P.ax (P.ax.trans P.xy).le P.ap P.xp.le)
    exact mul_nonneg (sub_nonneg.mpr P.xy.le) (sub_nonneg.mpr h₂.le)
  have hh := div_nonneg (P.B.nn P.yp.le) (P.B.nn P.xp.le)
  have hq := mul_pos (pow_pos (dist_pos (P.uv.trans P.vx) P.xy) 2)
    (pow_pos (dist_pos P.vx P.xy) 2)
  apply lt_of_mul_lt_mul_left _ (div_pos P.yp P.xp).le
  apply lt_of_mul_lt_mul_right _ hq.le
  dsimp only at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hh) hq.le)
    (h.trans_eq (by ring))

theorem tail_two :
    P.B.val P.y / P.B.val P.x < Chord.dist P.x P.y P.j * Chord.dist P.x P.y P.g :=
  P.tail_ratio.trans_le (mul_le_of_le_one_right
    (mul_nonneg (dist_nonneg ..) (dist_nonneg ..)) (dist_small P.xy P.yn).2.le)

theorem falls : Falls P.B P.x P.y P.g P.j := by
  have h := P.tail_two
  have h₁ := sub_pos.mpr P.yg
  have h₂ := sub_pos.mpr (P.xy.trans P.yg)
  have h₃ := sub_pos.mpr P.yj
  have h₄ := sub_pos.mpr (P.xy.trans P.yj)
  have h₅ := (P.both P.xp P.sx').2
  rw [Chord.dist,Chord.dist,abs_sub_comm P.y P.j,abs_sub_comm P.x P.j,
    abs_sub_comm P.y P.g,abs_sub_comm P.x P.g,abs_of_pos h₁,abs_of_pos h₂,
    abs_of_pos h₃,abs_of_pos h₄] at h
  field_simp at h
  unfold Falls
  linarith only [h]

theorem late : P.x + P.y < 2 * P.B.m := by
  have hp := (P.both P.xp P.sx').2
  have h₁ := dist_small P.xy P.yj
  have h₂ := dist_small P.xy P.yg
  have h₃ := (P.tail_two.trans (mul_lt_one_of_nonneg_of_lt_one_left h₁.1.le h₁.2 h₂.2.le))
  have ht := sub_neg.mpr ((div_lt_one hp).mp h₃)
  rw [P.B.delta] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (sub_nonneg.mpr P.xy.le))

theorem early : P.A.m < P.a := by
  by_contra! hh
  exact P.small.not_ge ((pow_le_pow_left₀ P.ap.le hh 2).trans
    (P.A.bound (P.ap.le.trans hh)))

end Initial

end
end SPR.N8.Twin
