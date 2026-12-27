import SPR.N9.Beam.Early

/-!
# Two-factor and four-factor rules for the first chart
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


variable {x : ℝ}

theorem earlyLine (h : P.L.a ≠ x) :
    Jet P.earlyAxis 1 (fun t => t - x) (P.A x) (-P.I x) := by
  apply Jet.line
  · change P.earlyAxis.m * (P.b - x) = (P.L.a - x) * P.A x
    have he : P.earlyAxis.m * (P.b - P.L.r) = P.L.a - P.L.r :=
      div_mul_cancel₀ _ (sub_pos.mpr (P.L.ra.trans P.ab)).ne'
    rw [P.Im,A]
    rw [P.Im] at he
    linarith only [he,congrArg (fun z => z * P.m) (P.I_cross h)]
  change P.step * (P.L.a - P.L.r) = (P.L.a - x) * (-P.I x + P.step)
  linarith only [P.I_cross h]

theorem earlyQuad {x y z w : ℝ} (k : ℝ) (hx : P.L.a ≠ x) (hy : P.L.a ≠ y)
    (hz : P.L.a ≠ z) (hw : P.L.a ≠ w) :
    Jet P.earlyAxis 4 (fun t => k * ((t - x) * (t - y) * (t - z) * (t - w)))
      (P.A x * P.A y * P.A z * P.A w) (-P.I x + -P.I y + -P.I z + -P.I w) := by
  simpa only [zero_add,one_mul] using
    ((Jet.constant (L := P.earlyAxis) k).mul
      ((((P.earlyLine hx).mul (P.earlyLine hy)).mul (P.earlyLine hz)).mul (P.earlyLine hw)))

theorem earlyX :
    Jet P.earlyAxis 4 (fun t => P.L.X.eval t)
      (P.A P.L.r * P.A P.L.s * P.A P.L.h * P.A P.L.l)
      (-P.I P.L.r + -P.I P.L.s + -P.I P.L.h + -P.I P.L.l) := by
  have h := P.earlyQuad 1 P.L.ra.ne' P.L.as.ne P.L.ah.ne P.L.al.ne
  rw [X']
  exact h
  where
    X' : (fun t => P.L.X.eval t) =
        fun t => 1 * ((t - P.L.r) * (t - P.L.s) * (t - P.L.h) * (t - P.L.l)) := by
      funext t
      rw [P.L.weakX]
      ring

end View

end
end SPR.N9.Beam

