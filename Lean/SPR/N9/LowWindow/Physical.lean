import SPR.N9.LowWindow.Early
import SPR.N9.LowWindow.Gain
import SPR.N9.LowWindow.Width
import SPR.N9.LowWindow.Spread
import SPR.N9.LowWindow.Demand
import SPR.N9.LowWindow.Arc
import SPR.N9.LowWindow.Fourth

/-!
# Necessary conditions for the regular branch in one chart

Only forward implications are used. All five groups of inequalities
have a joint witness extracted from the same regular branch.
-/

noncomputable section
namespace SPR.N9.LowWindow

/-- Three readings of the fifth contact and the lower bound from the fourth. -/
structure Free (v : Chart) : Prop where
  arc : v.t < v.W * ((v.L - v.s) / (v.L - v.c)) + (1 - v.t) * (v.d * v.S / v.pair)
  capped : v.q * v.θ * v.P < 1
  linear : v.q * v.θ * v.N ≤ (v.L - v.s) * v.S
  square : v.q * v.θ * v.N * (v.L - v.s) ≤ PeakReserve.cost ((v.L - v.s)^2) v.D
  fourth : min 1 (v.θ * min 1 v.fourth) < v.G

/-- The simultaneous restrictions in normalized coordinates. -/
structure Laws (v : Chart) : Prop where
  high : High v
  width : Width v
  gain : Gain v
  early : Early v
  free : Free v

/-- The real regular model supplies every hypothesis, including both price bounds. -/
theorem physical (M : Pencil.Face) : Laws (chart M) :=
  ⟨high M, width M, gain M, early M, ⟨arc M, capped M, linear M, square M, fourth M⟩⟩

end SPR.N9.LowWindow
end
