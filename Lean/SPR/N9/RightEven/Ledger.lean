import SPR.N9.RightEven.Relative

/-!
# Reconstruction of the same three-term payment at q
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair TwinFee PairJet

private theorem account {d h L M V I : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hl : 0 < L) (hm : 0 < M) (hi : 0 < I) (hv : 0 < V) (β Θ : ℝ) :
    let c := ((d + L) * V + h * L) / (d * M * h * L)
    V + β + Θ / (V + I) =
    (h * L - (L + d) * β + Θ) * (V / (h * L)) +
    (M * (d * β - Θ) - (d + I) * Θ) * c +
    (d + I) * (M + I) * Θ * RightPair.last d h V M c I := by
  dsimp only [RightPair.last]
  field_simp
  ring

namespace Frame.Readings

variable {P : Frame} {ρ π : ℝ} {L : Rates} (H : Readings P ρ π L)
include H

theorem balance (hr : P.α < ρ) (ht : P.α < π) (hc : L.c ≤ P.α * L.b) :
    P.Balance L (P.evalP ρ π) := by
  refine ⟨zero_lt_one.trans (H.above hr ht),hc,?_⟩
  rw [P.relative,H.first,H.middle,H.last]
  exact account P.dp P.hp P.Lp P.Mp P.Ip P.Vp _ _

theorem portion (hr : P.α < ρ) (ht : P.α < π) (hc : L.c ≤ P.α * L.b)
    (hd : P.d = 1) :
    P.weight L (P.evalP ρ π) * unitPrice P.h P.L P.V ≤ P.beta ρ π := by
  have hB := H.balance hr ht hc
  have hl : P.h ≤ P.L := by
    unfold Frame.h Frame.L
    linarith only [P.gp,P.pN,P.Nδ]
  have hv : P.L ≤ P.V := by
    unfold Frame.L Frame.V
    linarith only [P.iY,P.δq]
  have hf := H.first
  rw [hd,mul_comm _ (P.beta ρ π),add_comm P.L] at hf
  exact share P.hp P.Lp hl hv P.Ip.le (H.above hr ht).le
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr ht)).le hB.weight_nonneg
    (P.relative ρ π) hf hB.split

end Frame.Readings

end
end SPR.N9.RightEven
