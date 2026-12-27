import SPR.N8.Corridor566.SwitchRatio

/-!
# A strict ratio bound for each admissible lower odd root
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

theorem bound :
    (D.up D.a)^2 * (D.up D.b)^2 * D.down D.m <
      D.s * D.up D.c * D.up D.η * D.down D.d := by
  have hd := D.down_pos D.sd
  have hk := D.down_pos (D.sx.trans D.xk)
  have hm := D.down_pos (D.sx.trans D.xm)
  have hp := D.down_pos (D.sx.trans D.xp')
  have hj := D.down_pos (D.sx.trans D.xj)
  have hn := D.down_pos (D.sx.trans D.xn)
  have hc := D.up_pos D.cw
  have he := D.up_pos D.ηw
  have hs := D.sp
  have hu := D.down_inc (D.sx.trans D.xk) (D.kn.trans D.nm)
  have hv := D.down_inc (D.sx.trans D.xj) D.jp
  have hw := D.down_inc (D.sx.trans D.xn) (D.nm.trans (D.mj.trans D.jp))
  apply lt_of_mul_lt_mul_right _ (mul_pos hm (sq_pos_of_pos hp)).le
  have hh := V.switch_ratio
  simp only [sq, ← mul_assoc] at hh ⊢
  apply hh.trans
  gcongr

end Scene.Valid

end
end SPR.N8.Corridor566
