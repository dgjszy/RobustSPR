import SPR.N9.FreeLine.Angle

/-!
# The adjusted signed secant and a simultaneous lower bound on the seventh reading
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def gain := V.src.chordLengthRatio
def adjusted := V.src.lifted.d * V.S
def factor := 1 - V.ep * (1 - V.P)
def amp := V.src.yAmplitude * V.S

theorem gain_pos : 0 < V.gain := V.src.chordLengthRatio_pos

theorem gain_eq : V.gain = V.r / (1 - V.r) := by
  rw [eq_div_iff (sub_pos.mpr V.ro).ne',mul_comm]
  exact V.src.weight_fraction

theorem factor_pos : 0 < V.factor := sub_pos.mpr
  ((mul_le_of_le_one_left (sub_pos.mpr V.Po).le V.ep_le).trans_lt
    (sub_lt_self _ V.Pp))

theorem factor_lt : V.factor < V.src.relRate V.src.p := by
  have h : 0 < 1 - V.src.capped V.src.p * V.src.relativeSpan := by
    rw [V.rel_span]
    exact V.factor_pos
  have he := V.src.relRate_lower V.src.vp.le le_rfl h.le
    (V.src.head_cap V.src.vp V.src.pq)
  have hh := (lt_mul_of_one_lt_right h (lt_add_of_pos_right _
    (mul_pos V.src.angleRise_pos V.src.relativeSpan_pos))).trans he
  rw [V.rel_span] at hh
  exact hh

theorem adjusted_eq : V.adjusted = V.slope - V.gain * V.src.relRate V.src.p := by
  change (V.src.chord.d - V.src.liftSlope) * V.S = _
  rw [sub_mul,liftSlope]
  change _-(_/V.S) * V.S = _
  rw [div_mul_cancel₀ _ V.sp.ne']
  rfl

theorem adjusted_lt : V.adjusted < V.slope :=
  V.adjusted_eq.trans_lt (sub_lt_self _ (mul_pos V.gain_pos V.src.pRate_pos))

theorem slope_lt : V.slope < V.ep - V.factor * (V.ell * V.S) := by
  rw [V.ell_S,factor,← V.rel_span]
  exact V.src.eighth_loss

theorem adjusted_bound : V.adjusted < V.ep - V.factor * (V.ell * V.S + V.gain) := by
  rw [V.adjusted_eq]
  linarith only [V.slope_lt,mul_lt_mul_of_pos_left V.factor_lt V.gain_pos]

theorem amp_scale : V.S * V.mass < V.amp :=
  (mul_comm _ _).trans_lt (mul_lt_mul_of_pos_right V.src.yAmplitude_gt V.sp)

theorem amp_room : (V.mass - 1) / (1 - V.S) * V.S ≤ V.amp :=
  mul_le_mul_of_nonneg_right V.src.yAmplitude_ge V.sp.le

theorem g_floor :
    V.amp * ((1 / (1 - V.T) - V.ey) * (1 + V.ell * (V.S - V.T))) < V.g := by
  rw [V.ell_span,amp,g,mul_right_comm V.src.yAmplitude]
  exact mul_lt_mul_of_pos_right V.src.seventh_loss V.sp


end SPR.N9.FreeUnit.Chart
end
