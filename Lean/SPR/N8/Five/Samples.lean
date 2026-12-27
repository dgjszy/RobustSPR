import SPR.N8.Five.Data

/-!
# Signs of the two residual quartics at ordinary points
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Data

variable (B : Data)

theorem Rpos {t : ℝ} (hs : 0 < B.S B.L t) : 0 < B.R B.L t :=
  pos_of_mul_pos_right hs (sq_nonneg (B.V t))

theorem cR : 0 < B.R B.L B.c := B.Rpos (B.sc (B.ra.trans B.ac) B.cs)

theorem jR : 0 < B.R B.L B.j := B.Rpos (B.lower_pos B.hj B.jl)

theorem tR : 0 < B.R B.L 0 :=
  mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr B.τp.ne)) B.L.pos₀

theorem tT : 0 < B.T B.τ :=
  mul_pos B.τp (mul_pos (mul_pos (sub_pos.mpr B.τc)
    (sub_pos.mpr (B.τc.trans B.cd))) (sub_pos.mpr (B.τc.trans (B.cd.trans B.dj))))

theorem Tlate {t : ℝ} (ht : B.j < t) : B.T t < 0 := by
  have hd := B.dj.trans ht
  exact mul_neg_of_pos_of_neg (B.pj.trans ht) (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (B.cd.trans hd)) (sub_neg.mpr hd))
    (sub_neg.mpr ht))

theorem Qpos {t : ℝ} (hy : B.y < t) (hl : t < B.l) : 0 < B.Q₀ t := by
  apply pos_of_mul_pos_right _ (sq_nonneg (B.U t))
  rw [← B.odd]
  exact B.open_late hy hl

end Data

end
end SPR.N8.Five
