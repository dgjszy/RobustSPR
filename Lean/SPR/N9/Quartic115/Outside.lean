import SPR.N9.Quartic115.Spectrum

/-!
# Past the last upper contact one of the two adjacent corners is strict
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

theorem weak_right {t : ℝ} (hm : (M.moved L).m < t) (hl : t < (M.moved L).l) :
    (M.moved L).weak t < 0 := by
  let D := M.moved L
  have hd := D.dx.trans (D.xz.trans (D.zm.trans hm))
  have hs := D.sd.trans hd
  have hr := D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans hs)))))
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))
    (sub_pos.mpr (D.hm.trans hm))) (sub_neg.mpr hl)

theorem paid_right {t : ℝ} (hl : (M.moved L).l ≤ t) : 0 < M.lowerCost L t := by
  have h : M.j < t+M.ω := by
    apply sub_lt_iff_lt_add.mp
    exact lt_of_lt_of_le (sub_lt_sub_right (M.jp.trans (M.pq.trans M.ql)) M.ω) hl
  have h₀ := M.zpos.trans (M.zx.trans (M.xj.trans h))
  have hp := add_pos h₀ M.pos
  have hc : 0 < (M.D.P false).eval (t+M.ω+M.zero) := by
    rw [← taylor_eval]
    change 0 < M.Vw.eval (t+M.ω)
    rw [M.toFrame.low]
    exact mul_pos M.lop (mul_pos (mul_pos (sub_pos.mpr (M.cd.trans (M.dj.trans h)))
      (sub_pos.mpr (M.dj.trans h))) (sub_pos.mpr h))
  have hd := mul_pos hc (M.ok.pos false _ hp)
  have hn := (M.ok.sheet false false).nonneg _ hp.le
  apply pos_of_mul_pos_right _ (M.fee_pos true).le
  rw [M.lower_eval,pivot,← add_assoc]
  simp only [Data.W,Data.Q,eval_mul,eval_add,eval_sub] at hd hn ⊢
  linarith only [hd,hn]

theorem lower_late (hv : (M.moved L).Live) {t : ℝ} (ht : (M.moved L).m < t) :
    0 < M.lowerCost L t := by
  let D := M.moved L
  rcases lt_or_ge t D.l with hl|hl
  · have hp := D.αp.trans (D.ατ.trans (D.τx.trans (D.xz.trans (D.zm.trans ht))))
    rw [M.lower_exact L hv]
    have h : 0 ≤ D.P t := mul_nonneg (mul_nonneg (mul_nonneg (L.nn hp.le)
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos
      (M.weak_right L ht hl) (M.even_pos hp.le)).trans_le h)
  exact M.paid_right L hl

end
end SPR.N9.FreePin.Layout
