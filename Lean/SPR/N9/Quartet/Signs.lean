import SPR.N9.Quartet.Bridge

/-!
# Six strict signs of the quartic projection
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Bridge

variable {L : Frame} {I : Plot L} (P : Bridge I)

theorem at_zero : 0 < P.R 0 := by
  have h := P.one 0
  rw [show L.T 0 = 0 by simp [Frame.T],mul_zero,add_zero] at h
  have hp : 0 < L.S.eval 0 := by
    simp only [Frame.S,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (h.trans_gt hp)
    (L.leftV L.xp).le) (L.early L.up).le

theorem at_start : P.R L.τ < 0 := by
  have h := P.primary L.τ
  rw [show I.Y L.τ = 0 by simp [Plot.Y,Frame.core], mul_zero,zero_add] at h
  have hd := L.τv.trans L.vd
  have hj := hd.trans L.dj
  have hz := hj.trans (L.jl.trans L.lz)
  have ha : I.a L.τ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr I.τβ)
    (sub_pos.mpr (I.τβ.trans I.βW))
  have ht : 0 < L.T L.τ := by
    rw [Frame.T,mul_assoc _ (L.τ - L.j),mul_assoc L.τ]
    exact mul_pos (mul_pos L.τp (mul_pos_of_neg_of_neg (sub_neg.mpr L.τc)
      (sub_neg.mpr hd))) (mul_pos_of_neg_of_neg (sub_neg.mpr hj) (sub_neg.mpr hz))
  exact neg_of_mul_neg_right (h ▸ mul_neg_of_neg_of_pos ha ht : L.U L.τ * P.R L.τ < 0)
    (L.early L.τu).le

theorem at_c : 0 < P.R L.c := by
  have h := P.primary L.c
  rw [show L.T L.c = 0 by simp [Frame.T],mul_zero,add_zero] at h
  have hy := I.corepos (L.τp.trans L.τc) L.τc.ne' (L.cv.trans (L.vp.trans L.pw)).ne
  exact pos_of_mul_pos_right (h.symm.trans_gt (mul_pos (L.leftV (L.cv.trans L.vx)) hy))
    (L.early L.cu).le

private theorem outer {t : ℝ} (h : L.y < t) (hw : t < L.w) (he : L.T t = 0) :
    0 < P.R t := by
  have hd := P.primary t
  rw [he,mul_zero,add_zero] at hd
  have hy := I.corepos (L.ypos.trans h) (L.τy.trans h).ne' hw.ne
  exact pos_of_mul_pos_right (hd.symm.trans_gt (mul_pos (L.rightV h) hy))
    (L.late (L.vy.trans h)).le

theorem at_j : 0 < P.R L.j :=
  P.outer L.yj (L.jl.trans L.lw) (by simp [Frame.T])

theorem at_z : 0 < P.R L.z :=
  P.outer (L.yl.trans L.lz) L.zw (by simp [Frame.T])

theorem at_l : P.R L.l < 0 := by
  have h := P.one L.l
  rw [Frame.S,L.row,show L.X₀ L.l = 0 by simp [Frame.X₀],zero_mul,zero_add] at h
  have ha : 0 < L.H.eval L.l + I.A L.l := I.R.right L.yl.le
  have ht : L.T L.l < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos L.lp (sub_pos.mpr (L.cv.trans L.vl)))
      (sub_pos.mpr (L.dj.trans L.jl))) (sub_pos.mpr L.jl)) (sub_neg.mpr L.lz)
  apply neg_of_mul_neg_right _ (L.late L.vl).le
  apply neg_of_mul_neg_right _ (L.rightV L.yl).le
  rw [h]
  linarith only [mul_neg_of_pos_of_neg ha ht]
end Bridge

end
end SPR.N9.Quartet

