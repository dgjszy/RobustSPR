import SPR.N9.Beam.Drift

/-!
# Linear and virtual factors at the second pair
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


variable {x : ℝ}

theorem driftLine (h : x ≠ P.L.v) :
    Jet P.drift 1 (fun y => y - x) (P.cost x) (P.r x) := by
  apply Jet.line
  · change P.drift.m * (P.L.u - x) = (P.L.v - x) * P.cost x
    rw [mul_sub,P.pay,P.shift,cost]
    linarith only [congrArg (fun y => y * P.z) (P.r_eval h)]
  change -(P.L.v * P.e) = (P.L.v - x) * (P.r x + -P.e)
  linarith only [P.r_eval h]

theorem driftLow (h : x < P.L.v) :
    Jet P.drift 1 (fun y => y - x) (P.loss x) (-P.k x) := by
  have ht := P.driftLine h.ne
  rw [cost,P.r_k,neg_mul,← sub_eq_add_neg] at ht
  exact ht

theorem driftT :
    Jet P.drift 1 (fun y => y) 1 0 := by
  simpa only [k,loss,mul_zero,zero_div,zero_mul,sub_zero,neg_zero] using P.driftLow P.L.vp

theorem virtual :
    Jet P.drift 1 (fun _ => (1 : ℝ)) (1 + P.e * P.z) P.e := by
  constructor
  · rw [pow_one,one_mul,mul_one,P.shift]
  change SPR.N8.Fourth.Rate _ _ ((P.e + (1 : ℕ) * -P.e) / _)
  simp only [Nat.cast_one,one_mul,add_neg_cancel,zero_div]
  exact SPR.N8.Fourth.Rate.constant _

theorem driftQuad {x y z w : ℝ} (hx : x < P.L.v) (hy : P.L.v < y)
    (hz : P.L.v < z) (hw : P.L.v < w) :
    Jet P.drift 4 (fun t => (t - x) * (t - y) * (t - z) * (t - w))
      (P.loss x * P.cost y * P.cost z * P.cost w) (-P.k x + P.r y + P.r z + P.r w) :=
  (((P.driftLow hx).mul (P.driftLine hy.ne')).mul (P.driftLine hz.ne')).mul
    (P.driftLine hw.ne')

end View

end
end SPR.N9.Beam

