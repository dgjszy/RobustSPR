import SPR.N8.Corridor566.Same

/-!
# Price retained after removing the two later contact gaps
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

theorem constant_x :
    D.a / ((D.x-D.a)*(D.x-1)*z D.x D.n*z D.x D.δ) < D.E 0 / D.E D.x := by
  apply lt_of_eq_of_lt _ (V.constant D.ix.le le_rfl)
  unfold z
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem tail_x :
    (D.x-D.a)*(D.x-D.b)^2 * (z D.x D.n)^3 * (D.r*D.s) <
      D.a*D.b^2*(D.x-1) * ((D.x-D.r)*(D.x-D.s)) * (z D.x D.h*z D.x D.δ) := by
  have ha := sub_pos.mpr (D.aw.trans D.wx)
  have hb := sub_pos.mpr (D.bw.trans D.wx)
  have hc := sub_pos.mpr D.wx
  have hr := sub_pos.mpr (D.rw.trans D.wx)
  have hs := sub_pos.mpr D.sx
  have h₁ := z_pos D.xp.le D.xn
  have h₂ := z_pos D.xp.le D.xδ
  have h₃ := z_pos D.xp.le D.xh
  have h₄ := z_pos D.xp.le D.xm
  have h₅ := z_pos D.xp.le D.xp'
  have h₆ := z_lt D.xp D.np D.nm
  have h₇ := z_lt D.xp D.np (D.nm.trans (D.mj.trans D.jp))
  have h₈ := z_one D.xp (D.xp.trans D.xl)
  have h₉ := V.constant_x
  have hp := D.ap
  have hp' := D.bp
  have hq := D.rp
  have hq' := D.sp
  have he := (V.sheet D.ix.le le_rfl).1
  have h₀ := (base D).1.trans (base D).2
  have hh : (D.x-D.a)^2*(D.x-D.b)^2 * (z D.x D.n)^2 * (z D.x D.n)^2 *
      (D.r*D.s) * (D.a / ((D.x-D.a)*(D.x-1)*z D.x D.n*z D.x D.δ)) <
      D.a^2*D.b^2*((D.x-D.r)*(D.x-D.s))*z D.x D.h * 1 := by
    apply lt_trans _ (V.comparison.trans _)
    · gcongr
    · gcongr
  field_simp at hh
  convert hh using 1 <;> simp only [mul_assoc, mul_comm, mul_left_comm]

end Scene.Valid

end
end SPR.N8.Corridor566
