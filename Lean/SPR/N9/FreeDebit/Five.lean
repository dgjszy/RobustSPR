import SPR.N9.FreeDebit.Pool

/-!
# A matching fifth debit before using any radial or constant lower bound
-/

noncomputable section
namespace SPR.N9.Twelve.Frame.Fifth
open SPR.N8 Chord12 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def trueGain := (D.β - D.τ) * (D.ν - D.τ) / ((D.i - D.τ) * (F.θ * (F.N - D.τ))) *
  (F.v / (F.v - F.ε))

def trueShape := F.amp * ((F.v - D.i) / (F.v - F.u))
def middle := (D.h - F.v) / (D.h - D.τ)
def frontCost := F.shiftFactor / D.mass * (F.trueGain * F.trueShape * F.middle)

theorem trueGain_pos : 0 < F.trueGain :=
  mul_pos (div_pos (mul_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τν))
    (mul_pos (sub_pos.mpr D.τi) (mul_pos F.θp (sub_pos.mpr (F.tv.trans F.vN)))))
    (div_pos F.vp (sub_pos.mpr (F.e0.trans F.vp)))

theorem middle_pos : 0 < F.middle :=
  div_pos (sub_pos.mpr F.vh) (sub_pos.mpr D.τh)

theorem trueShape_gt (h : 1 < F.amp) : 1 < F.trueShape := by
  have ht : 1 < (F.v - D.i) / (F.v - F.u) := (one_lt_div (sub_pos.mpr F.uv)).mpr
    (sub_lt_sub_left F.iu _)
  exact one_lt_mul_of_lt_of_le h ht.le

def termRatio := (D.β - D.τ) * (D.ν - D.τ) / (F.N - D.τ)

theorem apply_shift :
    F.shiftFactor * D.initial = D.mass * ((F.v - D.α) / F.v) * (D.i - D.τ) := by
  have ha := sub_pos.mpr D.ατ
  have hb := D.αp.trans D.ατ
  unfold shiftFactor initial
  field_simp

theorem apply_gain :
    F.shiftFactor * D.initial * F.trueGain = D.mass * (F.liftHead / F.θ) * F.termRatio := by
  have hc := F.vp
  have he := sub_pos.mpr D.τi
  rw [F.apply_shift]
  unfold trueGain liftHead termRatio
  field_simp

theorem apply_shape : F.liftHead / F.θ * F.trueShape = F.frontScale := by
  rw [frontScale,F.head_factor]
  unfold trueShape
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem stripOrigin :
    F.frontCost * (D.initial * (D.h - D.τ)) =
      F.frontScale * (D.h - F.v) * F.termRatio := by
  have hh : F.middle * (D.h - D.τ) = D.h - F.v :=
    div_mul_cancel₀ _ (sub_pos.mpr D.τh).ne'
  rw [frontCost,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff D.mass_pos.ne']
  calc
    _ = (F.shiftFactor * D.initial * F.trueGain) * F.trueShape * (F.middle * (D.h - D.τ)) := by ac_rfl
    _ = _ := by rw [F.apply_gain,hh,← F.apply_shape]; ac_rfl

theorem stripTail :
    F.termRatio * D.bundle D.τ = (D.k - D.τ) * (D.premium D.τ * ((D.n - D.τ) / (F.N - D.τ))) := by
  have hν := sub_pos.mpr D.τν
  have hβ := sub_pos.mpr D.τβ
  unfold termRatio bundle back risk
  field_simp

theorem frontCost_eq :
    F.frontCost * (D.initial * D.scaleRoot D.τ) =
      F.frontScale * (D.h - F.v) * (D.k - D.τ) * (D.premium D.τ * ((D.n - D.τ) / (F.N - D.τ))) := by
  rw [D.unbundle,← mul_assoc D.initial,← mul_assoc,F.stripOrigin,
    mul_assoc _ F.termRatio,F.stripTail,← mul_assoc]

theorem frontCost_lt : F.frontCost * (D.initial * D.scaleRoot D.τ) < F.fifth := by
  rw [F.frontCost_eq]
  exact mul_lt_mul_of_pos_left F.first_tail
    (mul_pos (mul_pos F.front_pos (sub_pos.mpr F.vh)) (sub_pos.mpr D.τk))

theorem fifth_debit : F.frontCost < F.firstDebit := by
  have ha := mul_pos D.initial_pos (mul_pos (sub_pos.mpr D.τh) D.bundle_pos)
  rw [← D.unbundle] at ha
  rw [firstDebit,taken,div_mul_eq_mul_div,lt_div_iff₀ ha,← mul_div_assoc,
    lt_div_iff₀ (sub_pos.mpr F.vx),F.unroll]
  have h := (mul_lt_mul_of_pos_left F.frontCost_lt (sub_pos.mpr F.vx)).trans F.quote_first
  linarith only [h]


end SPR.N9.Twelve.Frame.Fifth
end
