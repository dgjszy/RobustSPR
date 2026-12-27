import SPR.N9.ComplementDrop.Positions
import SPR.N9.SlopeDrop.Cut

/-!
# The second determinant uses the same two actual contact rates

One can test at the weak pole itself or at any earlier position above b.
-/
namespace SPR.N9.Twelve.Frame.Live
noncomputable section

open RentDrop SlopeDrop

variable {D : Frame} (h : D.Live)
include h

theorem complement {v : ℝ} (hv : D.b < v) (hd : v ≤ D.d) :
    let G := ratio D.a D.b v
    Joint G (G / D.dropRatio) (2 * (1 - 1 / G) - D.axisRate D.a)
      (2 * (G - 1) - D.axisRate D.b) := by
  let G := ratio D.a D.b v
  have hg := pos D.ab' hv
  have hr := zero_lt_one.trans h.rising
  have h₁ := D.dx.trans D.xβ
  have he := complement_positions D.ab' hv hd (h₁.trans D.βh)
    (D.hm.trans D.mj) (D.jδ.trans D.δl)
  have hf := complement_positions D.ab' hv (hd.trans h₁.le)
    (D.βk.trans D.kγ) D.γν D.νδ
  have hn : (G / D.dropRatio) ^ 2 =
      G / D.pairFactor D.d D.h D.j D.l * (G / D.pairFactor D.β D.γ D.ν D.δ) := by
    rw [div_pow,h.drop_square,sq,div_mul_div_comm]
  have hu := he.joint hf hg (div_pos hg hr) hn
  have hw (u t : ℝ) :
      u - (D.b - D.a) * span t D.d D.h D.j D.l +
        (u - (D.b - D.a) * span t D.β D.γ D.ν D.δ) = 2 * u - (D.b - D.a) * D.lateRate t := by
    rw [← D.totals]
    ring
  rw [hw,hw,← h.readings.1,← h.readings.2] at hu
  exact hu

end
end SPR.N9.Twelve.Frame.Live
