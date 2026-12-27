import SPR.N8.Upper566.Spacing
import SPR.N8.Bridge112.Slope

/-!
# The two initial comparisons for the genuine upper double pair
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

omit V in
def positions (R : Reading) : Bridge112.Positions :=
  ⟨R.toBands, R.w, R.cw, R.ws, R.wi.trans R.ifr, R.g, R.gp⟩

theorem base_eq (t : ℝ) :
    (positions R).E t - (positions R).T t * (positions R).H t = R.P R.L t := by
  rw [V.upper]
  simp only [Bridge112.Positions.E, Bridge112.Positions.A, Bridge112.Positions.M,
    Bridge112.Positions.B, Bridge112.Positions.T, Bridge112.Positions.H, positions,
    Frame.X, Frame.hi, Frame.T, Frame.lowerOdd, Lower44.cubic, Lower44.quartic]
  ring

theorem other_eq (t : ℝ) :
    (positions R).E t - (positions R).T t * ((positions R).H t + R.gap t) = R.K t := by
  rw [Reading.K, ← V.base_eq]
  simp only [Bridge112.Positions.B, Bridge112.Positions.T, positions, Frame.T, Lower44.cubic]
  ring

/-- The first three rows use the same ordinary widths as the end pair. -/
def data : Bridge112.Data := by
  refine ⟨positions R, R.gap, R.o * R.D.derivative.eval R.w,
    (R.D.hasDerivAt _).const_mul _, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_nonneg R.op.le
    have he := R.dw.slope_nonneg (positions R).wp
    have hd := R.dw.pos _ (positions R).wp
    simpa only [zero_mul] using! (le_div_iff₀ hd).mp he
  · apply sub_eq_zero.mp
    rw [V.base_eq]
    simp [positions, Frame.P]
  · apply sub_eq_zero.mp
    rw [V.base_eq]
    simp [positions, Frame.P]
  · exact sub_eq_zero.mp ((V.other_eq _).trans V.switch)
  · exact fun t ht => (V.other_eq t).symm ▸ V.top _ ht

theorem early :
    let P := V.data
    P.gain P.b * ((P.w - P.b) / (P.w - P.a)) < (P.c - P.b) / (P.c - P.a) ∧
    (P.w - P.η) * (P.c - P.a) * P.gain P.w / ((P.w - P.c) * (P.w - P.a)) < P.alpha :=
  ⟨V.data.chord, V.data.toll.trans V.data.slope_cost⟩

end Reading.Valid

end
end SPR.N8.Upper566
