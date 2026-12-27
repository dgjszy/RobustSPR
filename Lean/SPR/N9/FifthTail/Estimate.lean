import SPR.N9.FifthTail.Side

/-!
# Eliminating all true roots and their gain at a common later point

Both the value comparison and each lower support use the same fifth mark.
In particular, a bound on the final contact can be substituted directly.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues FifthTail

variable {D : Data} (R : Rows D)

/-- A free lower bound for the last upper root is retained as k. -/
def strip (k t : ℝ) := block R.τ.t R.b.t R.x.t k t

theorem strip_pos {k : ℝ} (hk : R.v.t < k) : 0 < R.strip k R.v.t := by
  have hb := R.bw.trans R.wv
  exact FifthTail.positive ((R.τa.trans R.ab).trans hb) hb R.vx hk

theorem strip_ratio {t k : ℝ} (ht : D.z false false 3 ≤ t)
    (hv : R.v.t < k) (hk : k < D.z false true 3) :
    (D.A false true).eval t / (D.A false true).eval R.v.t <
      R.strip k t / R.strip k R.v.t := by
  have hh : D.z false true 3 < t := (R.ok.order false 3).trans_le ht
  have hb := R.bw.trans R.wv
  rw [R.ok.edge_eval, R.ok.edge_eval, mul_div_mul_left _ _ (R.ok.top _ _).ne']
  exact FifthTail.lift R.root_τ ((R.τa.trans R.ab).trans hb) R.root_b hb R.vx
    R.x_root ((R.ok.upper false true (i := 2) (j := 3) (by decide)).trans hh) hv hk hh

theorem strict_width {t k : ℝ} (ht : D.z false false 3 ≤ t)
    (hv : R.v.t < k) (hk : k < D.z false true 3) :
    (D.W false).eval t * R.strip k R.v.t < R.jv.y * R.strip k t := by
  have hs := R.strip_pos hv
  have he := R.strip_ratio ht hv hk
  rw [div_lt_div_iff₀ R.first_positive hs, mul_comm (R.strip k t)] at he
  have hp := R.ok.pos false t ((R.ok.zpos _ _ _).trans_le ht)
  have hw := (mul_le_mul_of_nonneg_right (R.late_width ht) hs.le).trans_lt he
  have ht' := pos_of_mul_pos_right ((mul_pos hp hs).trans hw) R.first_positive.le
  exact hw.trans (mul_lt_mul_of_pos_right R.paid_more ht')

/-- Lower supports and the strict bound at the same later point. -/
theorem strict_transfer {rev : Bool} (hm : MonicChart D rev) {t k : ℝ}
    (ht : D.z false false 3 ≤ t) (hv : R.v.t < k) (hk : k < D.z false true 3) (p : ℕ) :
    Adjacent.cost (t / R.v.t) R.jv.y (R.v.t * R.jv.d) p * R.strip k R.v.t <
      R.jv.y * R.strip k t := by
  have hn : R.v.t < t := ((hv.trans hk).trans (R.ok.order false 3)).trans_le ht
  apply lt_trans _ (R.strict_width ht hv hk)
  apply mul_lt_mul_of_pos_right _ (R.strip_pos hv)
  rw [R.read_v]
  exact Adjacent.width (R.ok.widths false)
    (hm.lengths false 1 (by decide) (Or.inr (by cases rev <;> decide)))
    (hm.lengths false 3 (by decide) (Or.inr (by cases rev <;> decide))) R.fifth.pos
    ((R.ok.zpos _ _ _).trans_le ht) hn.ne' p

end
end SPR.N9.SixValues.Rows
