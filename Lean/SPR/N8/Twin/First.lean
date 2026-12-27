import SPR.N8.Twin.Tail

/-!
# Estimating the early component at the first weak odd root

The late quadratic contributes less than the two right anchors. Thus the
early component divided by its distance to r increases by the full first
gap ratio. Its divided differences are bounded by one.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Initial

variable {S : ℝ[X]} (P : Initial S)

theorem early_fall :
    P.B.val P.b / P.B.val P.a < Chord.dist P.a P.b P.g * Chord.dist P.a P.b P.j := by
  have h := P.falls.earlier P.xy P.yg P.gj P.xp P.ab P.bx.le
  have h₁ := sub_pos.mpr (P.bx.trans (P.xy.trans P.yg))
  have h₂ := sub_pos.mpr (P.ax.trans (P.xy.trans P.yg))
  have h₃ := sub_pos.mpr (P.bx.trans (P.xy.trans P.yj))
  have h₄ := sub_pos.mpr (P.ax.trans (P.xy.trans P.yj))
  have h₅ := (P.both P.ap P.sa).2
  rw [Chord.dist,Chord.dist,abs_sub_comm P.b P.j,abs_sub_comm P.a P.j,
    abs_sub_comm P.b P.g,abs_sub_comm P.a P.g,abs_of_pos h₁,abs_of_pos h₂,
    abs_of_pos h₃,abs_of_pos h₄]
  field_simp
  unfold Falls at h
  linarith only [h]

theorem fast :
    Chord.dist P.a P.b P.r < P.A.val P.b / P.A.val P.a *
      (Chord.dist P.a P.b P.u * Chord.dist P.a P.b P.v) := by
  have h := P.low
  unfold Lower at h
  rw [P.ratio_eq P.ap P.bp] at h
  have hp := (dist_small P.ab P.bu).1
  have hq := (dist_small P.ab (P.bu.trans P.uv)).1
  have hg := (dist_small P.ab (P.bx.trans (P.xy.trans P.yg))).1
  have hj := (dist_small P.ab (P.bx.trans (P.xy.trans P.yj))).1
  have ha := div_pos (P.both P.bp P.sb).1 (P.both P.ap P.sa).1
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hq).le
  apply lt_of_mul_lt_mul_right _ (mul_pos hg hj).le
  have ht := mul_lt_mul_of_pos_left P.early_fall
    (mul_pos ha (mul_pos (pow_pos hp 2) (pow_pos hq 2)))
  dsimp only at h
  linarith only [ht,h]

theorem growth :
    (P.c - P.a) * (P.A.val P.a / (P.a - P.r)) < (P.c - P.b) * (P.A.val P.b / (P.b - P.r)) := by
  have h₁ := sub_pos.mpr P.ra
  have h₂ := sub_pos.mpr (P.ra.trans P.ab)
  have h₃ := sub_pos.mpr P.bu
  have h₄ := sub_pos.mpr (P.ab.trans P.bu)
  have h₅ := sub_pos.mpr (P.bu.trans P.uv)
  have h₆ := sub_pos.mpr (P.ab.trans (P.bu.trans P.uv))
  have h₇ := (P.both P.ap P.sa).1
  have h₈ := (P.both P.bp P.sb).1
  have hc := sub_pos.mpr P.ac
  have h := P.fast
  rw [Chord.dist,Chord.dist,Chord.dist,abs_sub_comm P.b P.u,abs_sub_comm P.a P.u,
    abs_sub_comm P.b P.v,abs_sub_comm P.a P.v,abs_of_pos h₁,abs_of_pos h₂,
    abs_of_pos h₃,abs_of_pos h₄,abs_of_pos h₅,abs_of_pos h₆] at h
  have ht : (P.u-P.b)*(P.v-P.b)*(P.c-P.a) < (P.u-P.a)*(P.v-P.a)*(P.c-P.b) := by
    linarith only [mul_pos (sub_pos.mpr P.ab) (sub_pos.mpr P.distance)]
  field_simp at h ⊢
  apply lt_of_mul_lt_mul_right _ (mul_pos h₄ h₆).le
  linarith only [mul_lt_mul_of_pos_left h hc,mul_lt_mul_of_pos_right ht (mul_pos h₈ h₁)]

theorem cap :
    P.A.val P.c < (P.c - P.r) * ((P.c - P.a) + (P.c - P.b)) := by
  let g := fun t => P.A.val t/(t-P.r)
  have step (a b) (ha : P.r < a) (hb : a < b) : g b-g a ≤ b-a := by
    have h₁ := sub_pos.mpr ha
    have h₂ := sub_pos.mpr (ha.trans hb)
    unfold g
    field_simp
    have ht := mul_nonneg (sub_nonneg.mpr hb.le) (P.A.nn P.rp.le)
    unfold Pair.val quad at ht ⊢
    linarith only [ht]
  have ha := P.growth
  have hb : g P.b < P.c-P.a := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr P.ab.le)
    have hm := mul_le_mul_of_nonneg_left (step _ _ P.ra P.ab) (sub_pos.mpr P.ac).le
    unfold g at hm ⊢
    linarith only [hm,ha]
  rw [mul_comm,← div_lt_iff₀ (sub_pos.mpr P.rc)]
  exact show g P.c < _ by linarith only [hb,step _ _ (P.ra.trans P.ab) P.bc]

end Initial

end
end SPR.N8.Twin
