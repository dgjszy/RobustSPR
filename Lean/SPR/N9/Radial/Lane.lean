import SPR.N9.Radial.FirstBound

/-!
# Endpoint data on the actual reversed frame
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

abbrev D := P.Y - P.i
def E := D P + D P + P.i
def Shift := E P * Desk.e P = (D P)^2
def vol := P.U * (t P * P.U + P.h * j P)
def v₀ := v P * E P - (D P)^2
def V₀ := P.V * E P - (D P)^2
def space := P.g * j P + 2 * t P * P.gap

def W (lower : Bool) := if lower then space P else 1
def part (lower : Bool) := if lower then w P else 1
def point (lower : Bool) :=
  if lower then t P * (space P + R P * P.gap) else b P

theorem hD : 0 < D P := sub_pos.mpr P.iY
theorem hE : 0 < E P :=
  add_pos (add_pos (hD P) (hD P)) (P.low.trans P.αi)

theorem hv (he : Shift P) : v₀ P = (P.p-P.m) * E P := by
  rw [v₀,← show E P * Desk.e P = _ from he]
  unfold v Desk.e
  ring

theorem hV (he : Shift P) : V₀ P = (P.q-P.m) * E P := by
  rw [V₀,← show E P * Desk.e P = _ from he]
  unfold Frame.V Desk.e
  ring

theorem denom : 0 < space P :=
  add_pos (mul_pos (Desk.gp P) (jp P)) (mul_pos (by have := tp P; positivity) P.pos)

theorem wp (lower : Bool) : 0 < W P lower := by
  cases lower
  · exact zero_lt_one
  exact denom P

theorem mid (lower : Bool) : 0 < point P lower := by
  cases lower
  · exact Desk.bp P
  exact mul_pos (tp P) (add_pos (denom P) (mul_pos (rp P) P.pos))

theorem radius : Radius P.h (D P) P.i (t P) (R P) (j P) :=
  ⟨P.hp,(hD P).le,(P.low.trans P.αi).le,tp P,rp P,jp P⟩

end Lane

end
end SPR.N9.Radial
