import SPR.N9.Test667.Factor

/-!
# No box containing real data can be discarded
-/
namespace SPR.N9.Test667.Fits
noncomputable section

open SPR.N8.Dyadic LastSeven
variable {D : Panel} {c : Cell}
variable (h : Fits D c)
include h

theorem diff : Lo (c.L-c.B) (D.A-D.B) := h.L.sub h.B
  (div_le_div_of_nonneg_right D.ba D.dp.le)

theorem testOne : c.testOne = false := by
  unfold Cell.testOne
  dsimp only
  by_cases hv : 0 < c.den (down c.m c.E)
  · have hm := (Hi.self c.E).sub ((Lo.compl h.I D.su.le).mul h.L)
      (D.paid_norm.le.trans h.E.le)
    have he := (h.flow.mul (h.factor hv)).mul hm
    have hg := mul_le_mul_of_nonneg_left (h.one_factor hv) D.flow_pos.le
    rw [← mul_assoc,← mul_assoc] at hg
    have ht := h.diff.lt he (D.gain_norm.trans_le hg)
    simp [ht.not_ge]
  simp [hv]

theorem testTwo : c.testTwo = false := by
  unfold Cell.testTwo
  dsimp only
  by_cases hv : 0 < c.den (high c.M c.E)
  · have hd := (h.diff.mul (h.V.add (h.m.mul h.b))).mul h.y
    have hf := ((Hi.self (high c.M c.E)).mul (h.factor hv)).to
      (mul_pos (mul_pos D.np D.Up) D.surge_pos).le (h.two_factor hv)
    have he := ((h.B.mul h.flow).mul hf).mul (h.Y.add (h.M.mul h.A))
    have ht := hd.lt he D.gain_last
    simp [ht.not_ge]
  simp [hv]

theorem live : c.dead = false := by
  have ht : down c.t c.e < min c.eu c.er :=
    lt_min ((h.t.mul h.e).lt h.eu D.width_U) ((h.t.mul h.e).lt h.er D.edge_R)
  have hy := h.Y.pos D.Yp
  have hx := h.x.lt_one D.Xu
  have hs := h.base.lt h.E D.cash₂p
  simp [Cell.dead,h.range.not_ge,hy.ne',hx.not_ge,h.L_lt.not_ge,ht.not_ge,hs.not_ge,
    h.square_bound.not_ge,h.testOne,h.testTwo]

end
end SPR.N9.Test667.Fits
