import SPR.N9.RightEven.Balance

/-!
# Nonnegative Newton weights and the remaining pair of scalar charges
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair PairJet TwinFee RightPair

namespace Frame
variable (P : Frame)

def weight (L : Rates) (r : ℝ) := (L.b * P.c + L.c * P.c' P.I) / (P.V * r)

/-- The complete three-node identity and the constraint coming from E(0). -/
structure Balance (L : Rates) (r : ℝ) : Prop where
  pos : 0 < r
  low : L.c ≤ P.α * L.b
  total : P.V * r = L.a * (P.V / (P.h * P.L)) + L.b * P.c + L.c * P.c' P.I

namespace Balance

variable {P : Frame} {L : Rates} {r : ℝ} (h : P.Balance L r)
include h

theorem weight_nonneg : 0 ≤ P.weight L r := by
  have a := P.dp
  have b := P.hp
  have c := P.Vp
  have d := P.Mp
  have e := P.cp
  have f := P.Ip
  have hb := L.hb
  have hc := L.hc
  have hr := h.pos
  unfold weight c' RightPair.last
  positivity

theorem split : (1 - P.weight L r) * (P.h * P.L * r) = L.a := by
  have hr := h.pos
  have hh := P.hp
  have hl := P.Lp
  have hv := P.Vp
  have ha := h.total
  unfold weight
  field_simp at ha ⊢
  linarith only [ha]

theorem upper : P.weight L r ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.split.symm ▸ L.ha)
    (mul_pos (mul_pos P.hp P.Lp) h.pos))

theorem pair :
    P.q * (L.b * P.c + L.c * P.c' P.I) ≤
    P.V * P.aggregate * (L.b + L.c / (P.q - P.α)) := by
  have h₀ := h.low
  have hc : L.c ≤ (P.i - P.I) * L.b := by simpa [I] using h₀
  have he := together P.dp P.hp P.Mp P.large P.cp P.Ip.le L.hb L.hc hc
  rw [show P.V + P.i = P.q by unfold V; ring,
    show P.V + P.I = P.q - P.α by unfold V I; ring] at he
  exact he

end Balance
end Frame

end
end SPR.N9.RightEven
