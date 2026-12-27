import SPR.N9.SlopeDrop.Positions
import SPR.N9.SlopeDrop.Merge
import SPR.N9.SlopeDrop.Station

/-!
# Two observed rates and the actual amplitude ratio

Both families of one-ended witnesses have the same two interlaced
groups. Their location bound is the fifth observation itself.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop SlopeDrop
variable (D : Frame)

def axisRate (t : ℝ) := (D.b - D.a) * D.earlyRate t

theorem totals (t : ℝ) :
    (D.b - D.a) * span t D.d D.h D.j D.l +
    (D.b - D.a) * span t D.β D.γ D.ν D.δ = (D.b - D.a) * D.lateRate t := by
  unfold span lateRate
  ring

def pairFactor (p q r s : ℝ) :=
  let R := ratio D.a D.b
  R p * R r / (R q * R s)

namespace Live
variable {D} (h : D.Live)
include h

theorem drop_square :
    D.dropRatio ^ 2 =
      D.pairFactor D.d D.h D.j D.l * D.pairFactor D.β D.γ D.ν D.δ := by
  have hx := D.bj'.trans (D.jδ.trans D.δl)
  have hu := D.bν'.trans D.νδ
  have hb := h.actual_prices
  rw [dropRatio, Real.sq_sqrt (div_pos (hb.1.trans hb.2) hb.1).le,
    ← h.pay_a,entry,← h.pay_b,pairFactor,pairFactor,div_mul_div_comm]
  rw [div_eq_div_iff (D.cash_pos D.bd').ne' (mul_pos
    (mul_pos (RentDrop.pos D.ab' D.bh') (RentDrop.pos D.ab' hx))
    (mul_pos (RentDrop.pos D.ab' D.bγ') (RentDrop.pos D.ab' hu))).ne']
  have he := D.transfer
  dsimp only [fourWith] at he
  convert he using 1 <;> ac_rfl

theorem measured {v : ℝ} (hv : D.b < v) (hd : v < D.d) :
    Joint (ratio D.a D.b v) D.dropRatio (D.axisRate D.a) (D.axisRate D.b) := by
  have h₁ := D.dx.trans D.xβ
  have he := positions D.ab' hv hd (h₁.trans D.βh) (D.hm.trans D.mj) (D.jδ.trans D.δl)
  have hf := positions D.ab' hv (hd.trans h₁) (D.βk.trans D.kγ) D.γν D.νδ
  have hj := he.joint hf (RentDrop.pos D.ab' hv) (zero_lt_one.trans h.rising) h.drop_square
  rw [D.totals,D.totals,← h.readings.1,← h.readings.2] at hj
  exact hj

end Live
end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.observed_drop (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    let D := C.capture hs L
    SlopeDrop.Joint (RentDrop.ratio C.a C.b C.v) D.dropRatio (D.axisRate D.a) (D.axisRate D.b) :=
  hv.measured (C.bc.trans (C.cw.trans (C.ws.trans (C.su.trans C.uv)))) C.vd

theorem FreePin.Layout.observed_drop (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    let D := M.moved L
    SlopeDrop.Joint (RentDrop.ratio D.a D.b (M.v - M.ω)) D.dropRatio
      (D.axisRate D.a) (D.axisRate D.b) :=
  hv.measured ((M.moved L).bc.trans ((M.moved L).cπ.trans
    ((M.moved L).πi.trans (M.actual_drop hv).earlier))) (sub_lt_sub_right M.vd _)

end
end SPR.N9
