import SPR.N9.PairWidth.Readings

/-!
# Closed price formula with arbitrary physical scale
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

variable (P : Stage)

private theorem identity {c d L M I Z : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hl : 0 < L) (hm : 0 < M) (hi : 0 < I) (hz : 0 < Z) (B T : ℝ) :
    let R := (d+L)*Z+c*L
    (c*L-(L+d)*B+T)*(Z/(c*L)) + (M*(d*B-T)-(d+I)*T)*(R/(c*d*L*M)) +
      (d+I)*(M+I)*T*((R+L*M*(Z+c+d*c/(Z+I))/(d+I))/(c*d*L*M*(M+I))) =
      Z+B+T/(Z+I) := by
  dsimp only
  field_simp
  ring

theorem Readings.price {P : Stage} {ρ π : ℝ} {L : Rates} (h : Readings P ρ π L)
    (b : Bool) : P.bill L b = (P.node b-ρ)*(P.node b-π)/(P.node b-P.α) := by
  have hz := (P.arm b false).Zp
  have hk : P.bill L b = (P.arm b false).Z + beta P ρ π +
      theta P ρ π/((P.arm b false).Z + P.I) := by
    unfold Stage.bill
    rw [h.first,h.middle,h.last]
    exact identity P.G.cp P.G.dp P.G.Lp P.G.Mp P.Ip hz _ _
  rw [hk,P.αe,P.Ze]
  have hp := sub_pos.mpr (P.αp.trans_le (P.lower b))
  unfold beta theta
  field_simp
  ring

end
end SPR.N9.PairWidth
