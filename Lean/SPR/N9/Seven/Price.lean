import SPR.N9.Seven.Layout

/-!
# The first ordinary width charge and the strict logarithmic comparison
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

theorem lift_a : -L.F.eval L.a < L.E.eval L.a := by
  have h : 0 < L.F₁.eval L.a := L.ok.first false true L.layout.ar
  rw [E,Data.W,eval_sub]
  linarith only [h]

theorem lift_b : L.E.eval L.b < -L.F.eval L.b := by
  have hh : L.b < L.π := L.layout.bw.trans L.layout.wf
  have h : L.F₁.eval L.b < 0 := L.ok.second false true
    (L.layout.re.trans L.layout.eb) hh
  rw [E,Data.W,eval_sub]
  linarith only [h]

theorem neg_a : 0 < -L.F.eval L.a :=
  neg_pos.mpr (L.ok.second false false (L.layout.first.trans L.τa)
    (L.ab.trans L.layout.bi))

theorem lower_growth : growth L.a L.b L.E < growth L.a L.b L.F := by
  have hb := L.ok.pos false _ L.high.pos
  rw [growth,growth,← change_neg (L.F.eval _) (L.F.eval _)]
  exact sub_lt_sub (Real.log_lt_log hb L.lift_b) (Real.log_lt_log L.neg_a L.lift_a)

theorem raw_low (t : ℝ) : -L.F.eval t = L.F.coeff 4 * L.layout.low t := by
  rw [L.ok.edge_eval]
  change -(_*((t - L.α) * (t - L.i) * (t - L.k) * (t - L.n))) =
    _*((t - L.α) * (L.i - t) * (L.k - t) * (L.n - t))
  ring

theorem price : 1 < L.layout.price := by
  apply L.layout.first_ratio
  apply lt_of_mul_lt_mul_left _ (L.ok.top false false).le
  rw [← L.raw_low,← L.raw_low]
  exact L.lift_a.trans ((L.ok.width_mono false L.low.pos L.ab.le).trans_lt L.lift_b)

theorem edge : growth L.a L.b L.F =
    step L.a L.b L.α + step L.a L.b L.i + step L.a L.b L.k + step L.a L.b L.n := by
  have hb := (L.ok.pos false _ L.high.pos).trans L.lift_b
  rw [factor_growth (L.ok.z_order false false).injective (L.ok.edge false false)
    (L.ok.root _ _) (neg_pos.mp L.neg_a).ne (neg_pos.mp hb).ne,Fin.sum_univ_four]

end Frame

end
end SPR.N9.Seven

