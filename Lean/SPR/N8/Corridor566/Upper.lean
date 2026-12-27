import SPR.N8.Corridor566.Middle

/-!
# The price at v paid by each of the odd coefficients
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

omit V in
private theorem decrease (D : Scene) :
    (D.v-D.ξ)*z D.v D.d*z D.v D.j*(D.v-D.A)*(D.B-D.v) <
    (D.v-1)*z D.v D.d*z D.v D.j*(D.v-D.i)*(D.B*z D.v D.δ) := by
  have h₁ := D.ξπ.trans (D.πi.trans D.iv)
  have h₂ := D.Av
  have h₃ := D.vx.trans D.xB
  have h₄ := z_pos D.vp.le D.vd
  have h₅ := z_pos D.vp.le (D.vx.trans D.xj)
  have h₆ := D.wξ
  have h₇ := D.iA
  have h₈ := D.vp.trans h₃
  have h₉ : D.B-D.v < D.B*z D.v D.δ := by
    apply lt_of_eq_of_lt (mul_div_cancel₀ (D.B-D.v) h₈.ne').symm
    exact mul_lt_mul_of_pos_left (z_lt D.vp h₈ D.Bδ) h₈
  gcongr

def charge (D : Scene) := D.i * D.B * (D.G/(D.g*D.k*D.n))

theorem price_v :
    (D.v-D.r)*(D.v-D.s)*(z D.v D.h*z D.v D.k) <
      D.μ*((D.v-D.c)*(D.v-1)*z D.v D.d*charge D) := by
  have h₁ := (mul_lt_mul_of_pos_right (cost D D.sv D.vx.le)
    (div_pos (sub_pos.mpr D.iv) D.ip)).trans_eq V.v_balance
  have hp := div_pos D.Gp (mul_pos (mul_pos D.gp D.kp) D.np)
  have h₂ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (decrease D) hp)
    (mul_pos D.μp (sub_pos.mpr (D.cw.trans D.wv)))
  have h₃ := h₁.trans (lt_of_eq_of_lt (by simp only [mul_assoc]) h₂)
  have h₄ := mul_pos (mul_pos (z_pos D.vp.le (D.vx.trans D.xj))
    (z_pos D.vp.le (D.vx.trans D.xδ))) (div_pos (sub_pos.mpr D.iv) D.ip)
  apply lt_of_mul_lt_mul_right _ h₄.le
  convert h₃ using 1
  · simp only [mul_assoc]
  · have he : charge D * ((D.v-D.i)/D.i) =
        D.B * (D.G/(D.g*D.k*D.n)) * (D.v-D.i) := by
      have hi := D.ip
      unfold charge
      field_simp
    rw [mul_comm (z D.v D.j * z D.v D.δ), ← mul_assoc, ← mul_assoc D.μ,
      mul_assoc _ (charge D), he]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem cubic_charge : charge D < D.i*D.δ/(D.k*D.n) := by
  have h := V.oddCoefficients.1
  have hg := D.gp
  have hk := D.kp
  have hn := D.np
  have hi := D.ip
  have hb := D.xp.trans D.xB
  have hδ := D.Bδ
  unfold charge
  field_simp
  rw [mul_comm D.g D.δ]
  exact (mul_le_mul_of_nonneg_left h hb.le).trans_lt (mul_lt_mul_of_pos_right hδ hg)

theorem linear_charge :
    charge D < D.i*(1+D.η*(1/D.k+1/D.n))/(D.i+1) := by
  have h := V.oddCoefficients.2
  have hg := D.gp
  have hk := D.kp
  have hn := D.np
  have hi := D.ip
  have ht := D.Gp
  have hb := D.xp.trans D.xB
  have hu := D.wξ
  have hv := D.iA
  unfold charge
  field_simp
  linarith only [h, mul_pos ht (mul_pos (zero_lt_one.trans hu) (hi.trans hv)),
    mul_pos (mul_pos ht hb) (sub_pos.mpr hu),
    mul_pos (mul_pos ht hb) (sub_pos.mpr hv)]

end Scene.Valid

end
end SPR.N8.Corridor566
