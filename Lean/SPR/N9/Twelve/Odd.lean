import SPR.N9.Twelve.Signs

/-!
# One set of signed readings of the seventh-degree product
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

theorem odd_α : 0 < D.odd D.α :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
     (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg D.αp
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         D.bc))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans D.sd))))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hm.trans
         D.mj)))))))))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans D.ρη))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans D.xβ))))))))))))
      (sub_neg.mpr (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans
         (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν))))))))))))))

theorem odd_k : 0 < D.odd D.k :=
  (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
     (mul_pos (mul_pos (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans
     (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans D.βk))))))))))))
      (sub_pos.mpr (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans D.βk))))))
      (sub_pos.mpr (D.dx.trans (D.xβ.trans D.βk))))
      (sub_neg.mpr (D.kz.trans (D.zm.trans D.mj))))
      (sub_pos.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         D.βk))))))))
      (sub_pos.mpr D.βk))
      (sub_neg.mpr (D.kγ.trans D.γν)))

theorem odd_n : 0 < D.odd D.n :=
  (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (D.αp.trans (D.ατ.trans (D.τr.trans
     (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
     (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))))))))))
      (sub_pos.mpr (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans
         (D.νδ.trans D.δn)))))))))
      (sub_pos.mpr (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))
      (sub_pos.mpr (D.jδ.trans D.δn)))
      (sub_pos.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))))))))
      (sub_pos.mpr (D.βh.trans (D.hν.trans (D.νδ.trans D.δn)))))
      (sub_pos.mpr (D.νδ.trans D.δn)))

theorem odd_π : 0 < D.odd D.π :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg
     (mul_neg_of_pos_of_neg (mul_pos (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans
     (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans D.cπ))))))))
      (sub_pos.mpr D.cπ))
      (sub_neg.mpr (D.πi.trans D.id')))
      (sub_neg.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hm.trans
         D.mj))))))))
      (sub_pos.mpr (D.ηb.trans (D.bc.trans D.cπ))))
      (sub_neg.mpr (D.πi.trans (D.id'.trans (D.dx.trans D.xβ)))))
      (sub_neg.mpr (D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν)))))))

theorem odd_δ : 0 < D.odd D.δ :=
  (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (D.αp.trans (D.ατ.trans (D.τr.trans
     (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
     (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ))))))))))))))
      (sub_pos.mpr (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans
         D.νδ))))))))
      (sub_pos.mpr (D.dx.trans (D.xβ.trans (D.βh.trans (D.hν.trans D.νδ))))))
      (sub_pos.mpr D.jδ))
      (sub_pos.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans
         (D.βh.trans (D.hν.trans D.νδ))))))))))
      (sub_pos.mpr (D.βh.trans (D.hν.trans D.νδ))))
      (sub_pos.mpr D.νδ))

theorem odd_a : 0 < D.odd D.a :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
     (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (D.αp.trans (D.ατ.trans (D.τr.trans D.ra)))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans D.bc)))))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans D.sd)))))))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
         (D.dx.trans (D.xβ.trans (D.βh.trans (D.hm.trans D.mj))))))))))))
      (sub_neg.mpr (D.aρ.trans D.ρη)))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
         (D.dx.trans D.xβ)))))))))
      (sub_neg.mpr (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans
         (D.dx.trans (D.xβ.trans (D.βh.trans D.hν)))))))))))

theorem odd_b : D.odd D.b < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
     (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (D.αp.trans (D.ατ.trans (D.τr.trans
     (D.ra.trans (D.aρ.trans (D.ρη.trans D.ηb))))))
      (sub_neg.mpr D.bc))
      (sub_neg.mpr (D.bc.trans (D.cs.trans D.sd))))
      (sub_neg.mpr (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
         (D.hm.trans D.mj)))))))))
      (sub_pos.mpr D.ηb))
      (sub_neg.mpr (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans D.xβ))))))
      (sub_neg.mpr (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
         D.hν))))))))

theorem odd_τ : 0 < D.odd D.τ :=
  (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
     (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (D.αp.trans D.ατ)
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans D.bc)))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans D.sd)))))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans (D.hm.trans D.mj))))))))))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans D.ρη)))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans (D.sd.trans (D.dx.trans D.xβ)))))))))))
      (sub_neg.mpr (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans (D.ηb.trans (D.bc.trans
         (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans D.hν)))))))))))))

theorem odd_x : D.odd D.x < 0 :=
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
     (mul_pos (mul_pos (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans
     (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans D.dx))))))))))
      (sub_pos.mpr (D.cs.trans (D.sd.trans D.dx))))
      (sub_pos.mpr D.dx))
      (sub_neg.mpr (D.xβ.trans (D.βh.trans (D.hm.trans D.mj)))))
      (sub_pos.mpr (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans D.dx))))))
      (sub_neg.mpr D.xβ))
      (sub_neg.mpr (D.xβ.trans (D.βh.trans D.hν))))

end
end SPR.N9.Twelve.Frame
