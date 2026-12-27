import SPR.N9.Twelve.Profile

/-!
# Strict signs from the true order on the two axes
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

theorem weak_η : D.weak D.η < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (D.ra.trans
     (D.aρ.trans D.ρη)))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans D.cs))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         D.βh))))))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βh.trans (D.hν.trans (D.νδ.trans D.δl)))))))))))

theorem weak_d : 0 < D.weak D.d :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ra.trans (D.aρ.trans
     (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans D.sd)))))))
      (sub_pos.mpr D.sd))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans D.βh))))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δl)))))))

theorem weak_ν : D.weak D.ν < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (D.ra.trans (D.aρ.trans (D.ρη.trans
     (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
     D.hν)))))))))))
      (sub_pos.mpr (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν))))))
      (sub_pos.mpr D.hν))
      (sub_neg.mpr (D.νδ.trans D.δl)))

theorem high_α : 0 < D.high D.α :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (D.ατ.trans
     (D.τr.trans (D.ra.trans D.aρ))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans D.cπ)))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βk.trans D.kγ))))))))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans
         D.νδ)))))))))))))))

theorem high_k : 0 < D.high D.k :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ρη.trans (D.ηb.trans
     (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans D.βk))))))))
      (sub_pos.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans D.βk))))))
      (sub_neg.mpr D.kγ))
      (sub_neg.mpr (D.kγ.trans (D.γν.trans D.νδ))))

theorem high_n : 0 < D.high D.n :=
  (mul_pos (mul_pos (mul_pos (sub_pos.mpr (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans
     (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))))))
      (sub_pos.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans
         (D.νδ.trans D.δn)))))))))
      (sub_pos.mpr (D.γν.trans (D.νδ.trans D.δn))))
      (sub_pos.mpr D.δn))

theorem high_a : 0 < D.high D.a :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr D.aρ)
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans D.cπ))))))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
         (D.dx.trans (D.xβ.trans (D.βk.trans D.kγ)))))))))))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
         (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ))))))))))))

theorem high_b : D.high D.b < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (D.ρη.trans
     D.ηb))
      (sub_neg.mpr (D.bc.trans D.cπ)))
      (sub_neg.mpr (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βk.trans
         D.kγ))))))))
      (sub_neg.mpr (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
         (D.hν.trans D.νδ)))))))))

theorem high_η : D.high D.η < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr D.ρη)
      (sub_neg.mpr (D.ηb.trans (D.bc.trans D.cπ))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βk.trans D.kγ)))))))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βh.trans (D.hν.trans D.νδ))))))))))

theorem high_d : 0 < D.high D.d :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ρη.trans (D.ηb.trans
     (D.bc.trans (D.cs.trans D.sd)))))
      (sub_pos.mpr (D.πi.trans D.id')))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans (D.βk.trans D.kγ)))))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ))))))

theorem high_ν : D.high D.ν < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (D.ρη.trans (D.ηb.trans (D.bc.trans
     (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν)))))))))
      (sub_pos.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν)))))))
      (sub_pos.mpr D.γν))
      (sub_neg.mpr D.νδ))

theorem low_π : D.low D.π < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (D.ατ.trans
     (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans D.cπ))))))))
      (sub_neg.mpr D.πi))
      (sub_neg.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans D.βk))))))
      (sub_neg.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans
         (D.νδ.trans D.δn)))))))))

theorem low_δ : D.low D.δ < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (D.ατ.trans (D.τr.trans (D.ra.trans
     (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans
     (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ))))))))))))))
      (sub_pos.mpr (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ)))))))
      (sub_pos.mpr (D.kγ.trans (D.γν.trans D.νδ))))
      (sub_neg.mpr D.δn))

theorem low_η : D.low D.η < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (D.ατ.trans
     (D.τr.trans (D.ra.trans (D.aρ.trans D.ρη)))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cπ.trans D.πi)))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         D.βk))))))))
      (sub_neg.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))))))

theorem low_d : 0 < D.low D.d :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ατ.trans (D.τr.trans
     (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans D.sd)))))))))
      (sub_pos.mpr D.id'))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans D.βk))))
      (sub_neg.mpr (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))

theorem low_ν : D.low D.ν < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (D.ατ.trans (D.τr.trans (D.ra.trans
     (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans
     (D.xβ.trans (D.βh.trans D.hν)))))))))))))
      (sub_pos.mpr (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν))))))
      (sub_pos.mpr (D.kγ.trans D.γν)))
      (sub_neg.mpr (D.νδ.trans D.δn)))

theorem low_τ : D.low D.τ < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr D.ατ)
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cπ.trans D.πi)))))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans D.βk))))))))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans
         D.δn)))))))))))))))

theorem low_x : 0 < D.low D.x :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ατ.trans (D.τr.trans
     (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
     D.dx))))))))))
      (sub_pos.mpr (D.id'.trans D.dx)))
      (sub_neg.mpr (D.xβ.trans D.βk)))
      (sub_neg.mpr (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δn))))))

end
end SPR.N9.Twelve.Frame
