import SPR.N8.Corridor566.Bottom

/-!
# Eliminating the two later even factors using contact x
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

private theorem joint :
    D.c*D.η*(D.x-D.a)*(D.x-D.b)^2 * (z D.x D.n)^2 * ((D.x-D.i)/D.i) <
      D.a*D.b^2*(D.x-1)*(D.x-D.c)*(D.x-D.η)*((D.x-D.d)/D.d) := by
  have hh := mul_lt_mul_of_pos_right V.tail_x (div_pos (sub_pos.mpr D.ix) D.ip)
  have h₁ := D.ap
  have h₂ := D.bp
  have h₃ := sub_pos.mpr D.wx
  have h₄ := D.cp
  have h₅ := D.ep
  have h₆ := D.rp
  have h₇ := D.sp
  have h₈ := z_pos D.xp.le D.xn
  have hq := mul_lt_mul_of_pos_left V.price_x
    (show 0 < D.a*D.b^2*(D.x-1) by positivity)
  have ht := hh.trans (lt_of_eq_of_lt (by simp only [mul_assoc]) hq)
  rw [μ] at ht
  field_simp at ht ⊢
  exact ht

theorem price_b :
    (z D.x D.n)^2 / D.c * ((D.x-D.a)/(D.x-D.η)) * ((D.x-D.c)/(D.x-1)) *
        (((D.x-D.i)/D.i)/((D.x-D.d)/D.d)) < D.a/D.η := by
  have h₁ := D.ap
  have h₂ := D.bp
  have h₃ := sub_pos.mpr D.wx
  have h₄ := D.cp
  have h₅ := D.ep
  have h₆ := sub_pos.mpr (D.aw.trans D.wx)
  have h₇ := sub_pos.mpr (D.ηw.trans D.wx)
  have h₈ := z_pos D.xp.le D.xn
  have h₉ := sub_pos.mpr (D.cw.trans D.wx)
  have h₁₀ := div_pos (sub_pos.mpr D.ix) D.ip
  have h₁₁ := div_pos (sub_pos.mpr D.dx) D.dp
  have h₁₂ := D.bc
  have hh : D.c*D.η*(D.x-D.a)*(D.x-D.c)^2 * (z D.x D.n)^2 * ((D.x-D.i)/D.i) <
      D.a*D.c^2*(D.x-1)*(D.x-D.c)*(D.x-D.η)*((D.x-D.d)/D.d) := by
    apply lt_trans _ (V.joint.trans _)
    · gcongr
    · gcongr
  have hd := D.dp
  have hi := D.ip
  have hx := sub_pos.mpr D.dx
  field_simp at hh ⊢
  exact hh

end Scene.Valid

end
end SPR.N8.Corridor566
