import SPR.N9.OddTransfer.Head

/-!
# The two unshortened charges with the same third lower odd root
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

theorem OddData.rate_le {F : D.Fifth} {A : Width115.Axis} {o : ℝ}
    (h : F.OddData A o) : F.θ ≤ 1 := by
  rw [h.rate]
  exact (div_le_one A.gp).mpr A.gain_le

theorem odd_late (b : F.Budget) (hc : F.θ ≤ 1) (hn : F.N < D.δ) :
    D.x - D.τ + (D.γ - D.δ) < F.oddDistance := by
  have h₁ := b.bottom.trans (mul_le_of_le_one_left (sub_pos.mpr (F.tv.trans F.vN)).le hc)
  unfold oddDistance
  linarith only [h₁,hn,D.xβ,D.γν]

theorem odd_bill (b : F.Budget) (h : D.Live) :
    (D.x - F.v) * (F.oddScale * (D.h - F.v)) + (F.v - D.τ) * D.rateX <
      (D.x - F.v) * D.funds := by
  have hp := (mul_lt_mul_of_pos_left (F.odd_paid b) (sub_pos.mpr F.vx)).trans F.quote_first
  have hq := mul_lt_mul_of_pos_left D.x_debit (sub_pos.mpr F.tv)
  have he := add_lt_add hp hq
  unfold rawX at he
  rw [← F.interpolate h,D.initial_unit] at he
  apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
  rw [add_mul,mul_assoc,mul_assoc (F.v - D.τ),mul_assoc (D.x - F.v) D.funds]
  exact he

theorem odd_pole (b : F.Budget) (h : D.Live) :
    F.oddScale * (D.h - F.v) * F.fraction D.k * (D.d - D.τ) <
      D.funds * (D.d - F.v) := by
  have ht := mul_lt_mul_of_pos_right (F.odd_paid b) (F.fraction_pos (F.vb.trans D.βk))
  rw [F.fifth_identity,← F.charge_eq] at ht
  have hs : D.funds * D.feeUnit = D.g * (D.d - D.τ) := by
    rw [funds,← D.initial_unit,mul_assoc D.initial,← D.unbundle,← h.start_eq]
  apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
  rw [mul_right_comm D.funds,hs]
  convert mul_lt_mul_of_pos_right ht (sub_pos.mpr D.τd) using 1 <;> ring

structure Linked : Prop where
  lead : F.θ ≤ 1
  far : D.x - D.τ + (D.γ - D.δ) < F.oddDistance
  pole : F.oddScale * (D.h - F.v) * F.fraction D.k * (D.d - D.τ) <
    D.funds * (D.d - F.v)
  price : (D.x - F.v) * (F.oddScale * (D.h - F.v)) + (F.v - D.τ) * D.rateX <
    (D.x - F.v) * D.funds

theorem OddData.linked {F : D.Fifth} {A : Width115.Axis} {o : ℝ}
    (a : F.OddData A o) (hn : F.N < D.δ) (h : D.Live) : F.Linked :=
  ⟨a.rate_le,F.odd_late a.first_budget a.rate_le hn,F.odd_pole a.first_budget h,
    F.odd_bill a.first_budget h⟩

end
end SPR.N9.Twelve.Frame.Fifth

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.odd_link (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (h : (C.capture hs L).Live) : (C.realFifth hs L).Linked :=
  (Room115.odd_single C hs L).linked C.Nδ h

theorem FreePin.Layout.odd_link (M : FreePin.Layout)
    {L : Twin.Pair} (h : (M.moved L).Live) : (M.realFifth L).Linked :=
  (Room115.odd_free M L).linked (sub_lt_sub_right M.Nδ _) h

end
end SPR.N9
