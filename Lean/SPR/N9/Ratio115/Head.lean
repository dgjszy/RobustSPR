import SPR.N9.Ratio115.Origin

/-!
# Comparison at the same unknown sixth position, without optimizing twice
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

def firstDebit := F.taken*((D.x-D.τ)/(D.x-F.v))
def secondDebit (p q : ℝ) :=
  F.draw p q*(q-D.x)*((D.x-D.i)/(D.x-F.v)*D.risk D.x)
def unit := ((D.τ-D.α)/D.τ)*(D.i-D.τ)*(D.h-D.τ)

theorem unit_pos : 0 < unit (D := D) :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ))
    (sub_pos.mpr D.τi)) (sub_pos.mpr D.τh)

theorem debit_pos (h : D.Live) : 0 < F.firstDebit :=
  mul_pos (F.taken_pos h) (div_pos (sub_pos.mpr D.τx) (sub_pos.mpr F.vx))

theorem clip_first (b : F.Budget) : F.clip/D.mass < F.firstDebit := by
  have hp := mul_pos (sub_pos.mpr F.vx) (mul_pos (unit_pos (D := D)) D.bundle_pos)
  rw [div_lt_iff₀ D.mass_pos]
  apply lt_of_mul_lt_mul_left _ hp.le
  have hh := mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right (F.plain_low b)
    D.bundle_pos).trans (F.plain_price b)) (sub_pos.mpr F.vx)
  have hc := F.quote_first
  rw [← F.unroll] at hc
  refine lt_of_eq_of_lt ?_ ((hh.trans hc).trans_eq ?_)
  · unfold unit
    ring
  have hv := sub_pos.mpr F.vx
  have hu := unit_pos (D := D)
  have hm := D.mass_pos
  have hb := D.bundle_pos
  have ht : D.initial*(D.h-D.τ) = D.mass*unit (D := D) := by
    unfold unit initial
    ring
  rw [firstDebit,taken,D.unbundle,← mul_assoc D.initial,ht]
  field_simp

theorem clip_last {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    D.window*D.latePenalty*F.carry q < F.secondDebit p q := by
  apply (F.draw_low hn hj hq).trans
  have he : F.point ≤ (D.x-D.i)/(D.x-F.v)*D.risk D.x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr F.vx),mul_comm F.point]
    exact F.optimum_bound
  have hd := F.draw_pos hn hj hq
  exact mul_lt_mul (mul_lt_mul_of_pos_left (sub_lt_sub_left D.xβ _) hd)
    he F.point_pos (mul_pos hd (sub_pos.mpr (D.xβ.trans (qb hj hq)))).le

end
end SPR.N9.Twelve.Frame.Fifth
