import SPR.N9.RatioCost.Panel
import SPR.N9.RatioCost.Both

/-!
# Normalize the true marked data in a single affine chart
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

def trans : RatioCost.Shift := ⟨L.Z₀,L.Zp,L.ZV.trans L.V1⟩
def panel (hs : 1 < L.σ) : Panel where
  H := L.trans.Y L.H₀
  G := L.trans.Y L.cut.G
  B := L.trans.Y L.B₀
  F := L.trans.Y L.cut.F
  D := L.trans.Y L.D₀
  V := L.trans.Y L.V
  σ := L.trans.Y L.σ
  X := L.trans.Y L.X₀
  U := L.trans.Y L.U
  C := L.trans.Y L.C₀
  b := L.trans.Y L.b₀
  E := L.trans.Y L.E₀
  δ := L.trans.N L.offset
  β := L.trans.N L.beta
  hp := L.trans.pos L.cut.ZH
  hg := L.trans.inc L.cut.HG
  gb := L.trans.inc L.cut.GB
  bf := L.trans.inc L.cut.BF
  fd := L.trans.inc L.cut.FD
  dv := L.trans.inc L.DV
  v1 := (L.trans.inc L.V1).trans_eq L.trans.one
  s1 := L.trans.one.symm.trans_lt (L.trans.inc hs)
  sx := L.trans.inc L.sigma_x
  xu := L.trans.inc L.XU
  uc := L.trans.inc L.Uc
  cb := L.trans.inc L.cB'
  be := L.trans.inc L.bE'
  dp := div_pos (add_pos L.offset_pos L.Zp) L.trans.wp
  db := L.trans.ninc L.beta_gt

variable (hs : 1 < L.σ)

theorem panel_rate : (L.panel hs).Q < L.tariff :=
  L.trans.rate_lt L.cut.X1 (L.XU.trans L.UE)

theorem panel_fee :
    (L.panel hs).charge = L.feeV / L.trans.w :=
  L.trans.fee_shift L.B₀ L.H₀ L.offset L.X₀ L.E₀ L.V

theorem panel_first (h : L.prices) :
    1 - (L.panel hs).D < (1 - (L.panel hs).B) * (1 - (L.panel hs).H) := by
  have hw := L.trans.wp
  simp only [panel,L.trans.below]
  field_simp
  exact h.1

theorem panel_second :
    let P := L.panel hs
    (P.b - P.σ) * (P.b - P.X) * (P.b + P.β) * (P.b - P.H) ^ 2 <
      (P.b + P.δ) * (P.b - P.C) * (P.b - P.D) * P.b * (P.b - P.B) := by
  have hw := L.trans.wp
  simp only [panel,L.trans.diff,L.trans.sum]
  rw [RatioCost.Shift.Y]
  field_simp
  exact L.second_same

end
end SPR.N9.Bend.Fan
