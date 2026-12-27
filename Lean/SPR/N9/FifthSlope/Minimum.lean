import SPR.N9.FifthSlope.Station

/-!
# The same physical corner before and after translation
-/
namespace SPR.N9
noncomputable section
open Polynomial Bands Ratio Shift Terminal SPR.N8 Filter Topology
open Terminal.Frame

namespace Pole44.Chart
variable (C : Chart)

theorem read_fifth (hs : C.row = 6) (L : Twin.Pair) (t : ℝ) :
    C.scale false * (C.realFifth hs L).cornerAt t = (C.S false false).eval t := by
  rw [C.read, C.xread hs L, C.evalF0, C.evalJ0, sub_eq_add_neg, Twelve.Frame.Fifth.cornerAt,
    mul_add,← mul_assoc (C.scale false) (_ * _)]
  change _ + C.scale false * (C.gain false * C.oddScale) * _ = _
  rw [C.scaled_fifth]
  congr 1
  · change C.hi * C.lead true false * ((C.capture hs L).weak t *
      ((t - C.α) * (t - C.i) * (t - C.k) * (t - C.n))) = _
    ac_rfl
  change C.lo * C.lead false false *
    ((t - C.c) * (t - C.d) * (t - C.j) * ((t - C.ε) * (t - C.ξ) * (t - C.u) * (t - C.N))) =
      -(C.lo * ((C.c - t) * (C.d - t) * (C.j - t)) * _)
  rw [← neg_sub C.c,← neg_sub C.d,← neg_sub C.j]
  simp only [mul_neg, neg_neg, mul_comm, mul_left_comm, mul_assoc]

theorem fifth_minimum (hs : C.row = 6) (L : Twin.Pair) :
    (C.realFifth hs L).Minimum := by
  let F := C.realFifth hs L
  have hz : F.cornerAt F.v = 0 := F.actual
  filter_upwards [lt_mem_nhds F.vp] with t ht
  change F.cornerAt F.v ≤ F.cornerAt t
  rw [hz]
  apply nonneg_of_mul_nonneg_right _ (C.sp false)
  rw [C.read_fifth]
  exact (C.sheet false false).nonneg t ht.le

end Pole44.Chart

namespace FreePin.Layout
variable (M : Layout)

theorem read_fifth (L : Twin.Pair) (t : ℝ) :
    M.fee false * (M.realFifth L).cornerAt t = (M.sheet false false).eval (t + M.ω) := by
  rw [M.corner, eval_add, eval_mul, eval_mul, M.toFrame.low, M.Hplus, M.toFrame.high,
    M.partF, add_comm, Twelve.Frame.Fifth.cornerAt, mul_add,← mul_assoc (M.fee false) (_ * _)]
  change _ + M.fee false * (M.odds false * M.fifthScale) * _ = _
  rw [M.scale_fifth]
  have hh (a : ℝ) : t - (a - M.ω) = t + M.ω - a := by ring
  simp only [Twelve.Frame.weak, Twelve.Frame.low, realFifth, moved, fee, hh, sub_neg_eq_add,
    mul_left_comm, mul_assoc, mul_comm]

theorem fifth_minimum (L : Twin.Pair) : (M.realFifth L).Minimum := by
  let F := M.realFifth L
  have hz : F.cornerAt F.v = 0 := F.actual
  filter_upwards [lt_mem_nhds F.vp] with t ht
  change F.cornerAt F.v ≤ F.cornerAt t
  rw [hz]
  apply nonneg_of_mul_nonneg_right _ (M.fee_pos false)
  rw [M.read_fifth, sheet, taylor_eval]
  exact (M.ok.sheet false false).nonneg _ (add_nonneg (add_pos ht M.origin).le M.pos.le)

end FreePin.Layout
end
end SPR.N9
