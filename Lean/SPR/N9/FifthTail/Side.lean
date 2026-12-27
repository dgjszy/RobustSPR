import SPR.N9.FifthTail.Ratio

/-!
# Odd width across the fifth and last readings

The lower true quartic is negative at the fifth mark and
nonnegative from its last root onwards. The upper chart does
not require division by its free gain.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues FifthTail

variable {D : Data} (R : Rows D)

theorem root_τ : D.z false true 0 < R.τ.t :=
  (R.ok.bands false true true false 0 0 (by decide)).trans
    (R.first.after true false 0 (by decide) (by decide))

theorem root_b : D.z false true 1 < R.b.t :=
  R.third.after false true 1 (by decide) (by decide)

theorem x_root : R.x.t < D.z false true 2 :=
  R.sixth.before false true 2 (by decide) (by decide)

include R in
theorem h_root : D.w 6 < D.z false true 3 :=
  R.ok.before false true 3 6 (by decide) (by decide) (by decide) (by decide)

theorem root_q : D.z false false 3 < R.q.t :=
  R.last.after false false 3 (by decide) (by decide)

theorem v_last_root : R.v.t < D.z false true 3 :=
  (R.fifth.right 6 (by decide) (by decide)).trans R.h_root

theorem paid_more : (D.A false true).eval R.v.t < R.jv.y := by
  have hm : D.z false false 2 < R.v.t :=
    R.fifth.after false false 2 (by decide) (by decide)
  have h₀ := (R.ok.upper false false (i := 0) (j := 2) (by decide)).trans hm
  have h₁ := (R.ok.upper false false (i := 1) (j := 2) (by decide)).trans hm
  have h₃ : R.v.t < D.z false false 3 :=
    R.fifth.before false false 3 (by decide) (by decide)
  rw [R.read_v]
  change _ < (D.W false).eval R.v.t
  rw [Data.W, eval_sub, lt_sub_iff_add_lt, add_lt_iff_neg_left, R.ok.edge_eval false false]
  exact mul_neg_of_pos_of_neg (R.ok.top _ _)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁))
      (sub_pos.mpr hm)) (sub_neg.mpr h₃))

include R in
theorem late_width {t : ℝ} (ht : D.z false false 3 ≤ t) :
    (D.W false).eval t ≤ (D.A false true).eval t := by
  have h (i : Fin 4) (hi : i < 3) :=
    sub_pos.mpr ((R.ok.upper false false hi).trans_le ht)
  rw [Data.W, eval_sub, sub_le_self_iff, R.ok.edge_eval false false]
  exact mul_nonneg (R.ok.top _ _).le (mul_nonneg
    (mul_pos (mul_pos (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))).le
    (sub_nonneg.mpr ht))

theorem first_positive : 0 < (D.A false true).eval R.v.t := by
  rw [R.ok.edge_eval]
  have hb := R.bw.trans R.wv
  exact mul_pos (R.ok.top _ _) (FifthTail.positive
    (R.root_τ.trans ((R.τa.trans R.ab).trans hb))
    (R.root_b.trans hb) (R.vx.trans R.x_root) R.v_last_root)

end
end SPR.N9.SixValues.Rows
