import SPR.N9.Summit.Early
import SPR.N9.Twin.Power

/-!
# Translate all reciprocal coordinates at the fourth upper odd root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem tip_pos : 0 < L.tip := L.rising_Y (L.av.trans L.vW)
theorem tipV : L.tip < L.V := L.descending L.av L.vW
theorem tip_h : L.tip < L.H₀ := L.descending L.aH L.hW
theorem s_one : 1 < L.S₀ := L.unit.symm.trans_lt (L.descending (L.ab.trans L.bs) L.sA)

def atTip : RatioCost.Shift := ⟨L.tip,L.tip_pos,L.tipV.trans L.V1⟩
def tipPanel : Panel where
  H := L.atTip.Y L.H₀
  G := L.atTip.Y L.cut.G
  B := L.atTip.Y L.B₀
  F := L.atTip.Y L.cut.F
  D := L.atTip.Y L.D₀
  V := L.atTip.Y L.V
  σ := L.atTip.Y L.S₀
  X := L.atTip.Y L.X₀
  U := L.atTip.Y L.U
  C := L.atTip.Y L.C₀
  b := L.atTip.Y L.b₀
  E := L.atTip.Y L.E₀
  δ := L.atTip.N L.offset
  β := L.atTip.N L.beta
  hp := L.atTip.pos L.tip_h
  hg := L.atTip.inc L.cut.HG
  gb := L.atTip.inc L.cut.GB
  bf := L.atTip.inc L.cut.BF
  fd := L.atTip.inc L.cut.FD
  dv := L.atTip.inc L.DV
  v1 := (L.atTip.inc L.V1).trans_eq L.atTip.one
  s1 := L.atTip.one.symm.trans_lt (L.atTip.inc L.s_one)
  sx := L.atTip.inc L.SX
  xu := L.atTip.inc L.XU
  uc := L.atTip.inc L.Uc
  cb := L.atTip.inc L.cB'
  be := L.atTip.inc L.bE'
  dp := div_pos (add_pos L.offset_pos L.tip_pos) L.atTip.wp
  db := L.atTip.ninc L.beta_gt

theorem cost_tip : L.tipPanel.Q < L.tariff :=
  L.atTip.rate_lt L.cut.X1 (L.XU.trans L.UE)

theorem fourth_tip : L.tipPanel.charge = L.feeV / L.atTip.w :=
  L.atTip.fee_shift L.B₀ L.H₀ L.offset L.X₀ L.E₀ L.V

theorem inv_tip : 1 / L.tipPanel.X - 1 / L.tipPanel.E < 1 / L.tipPanel.B - 1 :=
  L.atTip.inv (L.tip_h.trans (L.cut.HG.trans L.cut.GB)) L.B1' L.cut.X1
    (L.XU.trans L.UE) L.inverse_cost

theorem odd_tip : Twin.Quartic L.tipPanel := by
  change Twin.odd (L.atTip.Y L.E₀) (L.atTip.Y L.B₀) (L.atTip.Y L.H₀)
      (L.atTip.N L.offset) 1 <
    Twin.odd (L.atTip.Y L.E₀) (L.atTip.Y L.B₀) (L.atTip.Y L.H₀)
      (L.atTip.N L.offset) (L.atTip.Y L.X₀)
  rw [← L.atTip.one,Twin.shift_odd,Twin.shift_odd]
  exact L.odd_change

end
end SPR.N9.Bend.Fan
