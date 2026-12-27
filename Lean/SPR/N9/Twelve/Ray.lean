import SPR.N9.Twelve.Sum

/-!
# The comparison excludes every negative value of the residual
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem left_positive {t : ℝ} (ht : t ≤ 0) : 0 < D.comparison t := by
  have hn (i : Fin 12) : 0 < h.atRoot i - t :=
    sub_pos.mpr (((ht.trans_lt D.αp).trans_le
      (show D.α ≤ D.pin i.castSucc from D.pin_order.monotone (Fin.zero_le _))).trans
      (h.below i))
  rw [h.factor.1]
  simp_rw [← neg_sub (h.atRoot _) t]
  rw [Finset.prod_neg]
  norm_num
  exact Finset.prod_pos (fun i _ => hn i)

private theorem neg_side {t : ℝ} (ht : t < 0) : 0 < D.P t := by
  have hp := h.left_positive ht.le
  have hα := sub_neg.mpr (ht.trans D.αp)
  have hi := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cπ.trans D.πi))))))))))
  have hk := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     D.βk)))))))))))))
  have hn := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     (D.βh.trans (D.hν.trans (D.νδ.trans D.δn))))))))))))))))
  have hρ := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans D.aρ)))))
  have hπ := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans D.cπ)))))))))
  have hγ := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     (D.βk.trans D.kγ))))))))))))))
  have hδ := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     (D.βh.trans (D.hν.trans D.νδ)))))))))))))))
  have hc := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans D.bc))))))))
  have hd := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans D.sd))))))))))
  have hj := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     (D.βh.trans (D.hm.trans D.mj)))))))))))))))
  have hη := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     D.ρη))))))
  have hβ := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans D.xβ))))))))))))
  have hν := sub_neg.mpr (ht.trans (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
     (D.βh.trans D.hν))))))))))))))
  have h₁ : 0 < D.low t := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg hα hi) hk) hn
  have h₂ : 0 < D.high t := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg hρ hπ) hγ) hδ
  have h₃ : D.odd t < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg ht hc) hd) hj) hη) hβ) hν
  unfold comparison at hp
  have hh := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg D.gp h₃) h₂
  exact pos_of_mul_pos_right (by linarith only [hp,hh] : 0 < D.low t * D.P t) h₁.le

theorem global (t : ℝ) : 0 ≤ D.L.val t := by
  rcases lt_or_ge t 0 with ht|ht
  · have hh := h.neg_side ht
    unfold P at hh
    exact (pos_of_mul_pos_left (pos_of_mul_pos_left
      (pos_of_mul_pos_left hh (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)).le
  exact D.L.nn ht

theorem square (t : ℝ) : (t-D.L.m)^2 ≤ D.L.val t := by
  have hm := h.global D.L.m
  unfold Twin.Pair.val Twin.quad at *
  linarith only [hm]

end Live

end
end SPR.N9.Twelve.Frame
