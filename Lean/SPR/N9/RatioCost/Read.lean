import SPR.N9.RatioCost.Affine

/-!
# Reconstruct the actual polynomial evaluations
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Polynomial RatioCost
variable (L : Fan)

theorem root_line {y : ℝ} (hy : L.a < y) (x : ℝ) :
    RatioCost.Chart.line (L.Y y) (L.affine x) * (y - L.a) = y - x := by
  have h := sub_pos.mpr hy
  have hs := L.span_pos
  change (1 - L.span / (y - L.a) * ((x - L.a) / L.span)) * (y - L.a) = y - x
  field_simp
  ring

theorem transfer (x : ℝ) :
    RatioCost.Chart.prod (L.Y L.k) (L.Y L.n) (L.affine x) * L.norm =
      (1 - L.affine x) * L.span ^ 2 * L.M x := by
  rw [RatioCost.Chart.prod,norm,M,M,← L.root_line L.aK x,← L.root_line L.aN₄ x]
  ring

theorem raw_rise (x : ℝ) : L.a * L.frame.rise (L.affine x) = x := by
  have ha := L.ap
  have hs := L.span_pos
  change L.a * (1 + L.span / L.a * ((x - L.a) / L.span)) = x
  field_simp
  ring

theorem total_read {x : ℝ} (hx : x < L.A) :
    L.total (L.affine x) * (1 - L.affine x) * (L.span ^ 2 * L.M x) = L.E.eval x := by
  have hk := hx.trans (L.Av.trans (L.vd.trans (L.df.trans (L.fB.trans L.Bk))))
  have hp := sub_pos.mpr ((L.affine_inc hx).trans_eq L.affine_one)
  have hn := L.norm_pos
  have hq : 0 < RatioCost.Chart.prod (L.Y L.k) (L.Y L.n) (L.affine x) :=
    pos_of_mul_pos_left ((L.transfer x).symm ▸
      mul_pos (mul_pos hp (pow_pos L.span_pos 2)) (L.M_pos hk)) hn.le
  have hd : L.E.natDegree ≤ 4 :=
    natDegree_sub_le _ _ |>.trans (max_le (L.ok.edge _ _) (L.ok.edge _ _))
  rw [mul_assoc,← mul_assoc (1 - L.affine x),← L.transfer,
    eval_eq_sum_range' (Nat.lt_succ_of_le hd),total,RatioCost.Chart.read,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weights,RatioCost.Chart.term]
  conv_rhs => rw [← L.raw_rise x,mul_pow]
  field_simp

theorem lower_read (x : ℝ) :
    L.F.eval x = (L.affine x - L.affine L.α) * (L.affine x - L.affine L.i) *
      (L.span ^ 2 * L.M x) := by
  have h : L.F.eval x = L.κ * ((x - L.α) * (x - L.i) * (x - L.k) * (x - L.n)) :=
    L.ok.edge_eval false false x
  rw [h,M,← L.affine_diff x L.α,← L.affine_diff x L.i]
  ring

end
end SPR.N9.Bend.Fan
