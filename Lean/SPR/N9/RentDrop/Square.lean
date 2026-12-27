import SPR.N9.RentDrop.Groups

/-!
# A strict two-power bound paid at the fifth point

The last true root pays part of the discount even if the other
three far factors are discarded. Widths are never renormalized.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop
variable (D : Frame)

theorem two_power {v : ℝ} (hv : D.b < v) (hd : v < D.d)
    (he : D.δ + D.a < 2 * D.j) :
    D.cash D.a < D.cash D.b * ratio D.a D.b v ^ 2 * half D.a D.b D.h := by
  let R := ratio D.a D.b
  have h₁ := D.dx.trans D.xβ
  have h₂ := h₁.trans D.βh
  have hvv := pos D.ab' hv
  have hu := mul_lt_mul (decrease D.ab' hv hd) (decrease D.ab' hv (hd.trans h₁)).le
    (pos D.ab' (D.bx.trans D.xβ)) hvv.le
  have hj := refund D.ab' D.bh' (D.hm.trans D.mj) D.jδ he
  have hn := decrease D.ab' D.bγ' D.γν
  have hx := mul_lt_mul hj hn.le (pos D.ab' D.bν') ((pos D.ab' D.bj').trans hj).le
  have h₃ := mul_pos (pos D.ab' D.bd') (pos D.ab' (D.bx.trans D.xβ))
  have h₄ := mul_pos (pos D.ab' D.bj') (pos D.ab' D.bν')
  have hz := mul_lt_mul hu hx.le h₄ (h₃.trans hu).le
  have hy := lt_mul_of_one_lt_right ((mul_pos h₃ h₄).trans hz)
    (one D.ab' (D.bj'.trans (D.jδ.trans D.δl)))
  have hp : 0 < fourWith R D.h D.l D.γ D.δ :=
    mul_pos (mul_pos (mul_pos (pos D.ab' D.bh')
      (pos D.ab' (D.bj'.trans (D.jδ.trans D.δl)))) (pos D.ab' D.bγ'))
      (pos D.ab' (D.bν'.trans D.νδ))
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [D.transfer, sq]
  unfold fourWith
  dsimp only [R]
  convert mul_lt_mul_of_pos_left (hz.trans hy) (D.cash_pos D.bd') using 1 <;> ac_rfl

end
end SPR.N9.Twelve.Frame
