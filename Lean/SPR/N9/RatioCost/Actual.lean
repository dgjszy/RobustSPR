import SPR.N9.RatioCost.Receipt
import SPR.N9.RatioCost.Spread
import SPR.N9.Floor.Bound

/-!
# Move at the actual fourth reading without splitting into endpoints
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem rhoXi : L.affine L.ρ < L.affine L.ξ := L.affine_inc (L.ρb.trans L.bξ)
theorem xiPi : L.affine L.ξ < L.affine L.π := L.affine_inc L.ξπ
theorem VS : L.V < L.S₀ := L.descending (L.ab.trans L.bs) L.sv
theorem VP : L.V < L.P₀ := L.descending L.aπ (L.πA.trans L.Av)
theorem VX : L.V < L.X₀ := L.VP.trans L.PX

def spread : Spread := ⟨L.S₀,L.P₀,L.X₀,L.D₀,L.V,L.SX,L.PX,L.VS,L.VP,L.DV,L.V1⟩
abbrev σ := L.spread.σ
def lowerBill : RatioCost.Cap :=
  (L.frame.shorten L.rhoXi L.xiPi).cap (L.rising_Y L.aB).le L.B1'.le
    (L.rising_Y L.aH).le L.H1'.le

theorem sigma_gt {q : ℝ[X]} (hq : Peel L.P q L.a L.b L.w) (hn : ¬ L.exceeds q) :
    1 < L.σ := L.spread.one (L.product_floor hq hn)
theorem sigma_s : L.σ < L.S₀ := L.spread.σs
theorem sigma_x : L.σ < L.X₀ := L.sigma_s.trans L.SX
theorem price_move :
    (L.σ - L.V) * L.lowerBill.cost L.V ≤ (L.S₀ - L.V) * L.bill.cost L.V := by
  have h := L.frame.move (L.rising_Y L.aB).le L.B1'.le (L.rising_Y L.aH).le L.H1'.le
    L.yv.le L.V1.le L.rhoXi L.xiPi
  change L.lowerBill.cost L.V / ((L.affine L.ξ)⁻¹ - L.V) ≤
    L.bill.cost L.V / ((L.affine L.π)⁻¹ - L.V) at h
  rw [L.affine_inv,L.affine_inv,inv_inv,inv_inv] at h
  exact L.spread.price h

/-- The fourth contact after simultaneous root movement. -/
theorem movedV :
    (L.σ - L.V) * L.lowerBill.cost L.V * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) *
      L.V * L.H.eval L.a <
    (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * (L.V - L.Z₀) ^ 2 *
      (L.X₀ - L.V) * L.H₁.eval L.a := by
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  have h := mul_le_mul_of_nonneg_right L.price_move
    (mul_pos (mul_pos (mul_pos (mul_pos hr hh) hb) L.yv) L.H₀p).le
  apply lt_of_mul_lt_mul_right _ L.bill.pos.le
  have he : L.bill.cost L.V * L.bill.m = 1 - L.V * (L.bill.b - L.bill.e) :=
    div_mul_cancel₀ _ L.bill.pos.ne'
  have ht := mul_le_mul_of_nonneg_right h L.bill.pos.le
  have hu := congrArg (fun v => (L.S₀ - L.V) * v * (L.V + L.beta) * (L.V - L.H₀) *
    (L.V - L.B₀) * L.V * L.H.eval L.a) he
  linarith only [ht,hu,L.fourth_read]

end
end SPR.N9.Bend.Fan
