import SPR.N9.Secant.Close

/-!
# The four nonnegative differences in the physical secant estimate
-/

namespace SPR.N9.Secant

noncomputable section


open Pencil Split

variable {M : Face} (p : Peak M)

namespace Low

theorem floor_lt (L : Low) : L.floor < 1 := by
  rw [L.formula]
  have h : 0 < L.tilt 1 1 := by
    rw [L.split_tilt one_pos one_pos le_rfl le_rfl,mul_one]
    exact add_pos (div_pos one_pos L.co) (div_pos one_pos (mul_pos L.co L.co))
  exact sub_lt_self _ (add_pos L.qp (mul_pos L.kp h))

end Low

namespace Peak

/-- The high-pair remainder is positive, even in a tie. -/
def upper := 1 - cut p.x (y M) (highPair M p.x) (highPair M (y M))

/-- The excess of the fifth reading above the smallest original quotient. -/
def fifth := (Middle.quot M (Descent.fifthRow M) - Middle.inverseMax M) * highPair M (y M)

/-- Keep the full displacements of the two points. -/
def bend := p.x * y M * (low M).cubic * ((low M).tilt 1 1 - (low M).tilt p.x (y M))

theorem fifth_pos (M : Face) : 0 < fifth (M := M) :=
  mul_pos (sub_pos.mpr (Descent.drop M)) (high_pos M _)

theorem upper_pos : 0 < p.upper := sub_pos.mpr p.cap

theorem bend_nonneg : 0 ≤ p.bend := by
  have hy := p.xp.trans p.gap
  have hu : y M ≤ 1 := (small M _).le
  exact mul_nonneg (mul_pos (mul_pos p.xp hy) (low M).kp).le
    (sub_nonneg.mpr ((low M).tilt_le p.xp hy (p.gap.le.trans hu) hu))

theorem exact_top :
    Middle.inverseMax M - p.fullCut =
      Middle.inverseMax M * p.upper + p.x / (y M - p.x) * fifth (M := M) := by
  have h := sub_pos.mpr p.gap
  have hv : (low M).full p.x = Middle.inverseMax M * highPair M p.x := by
    rw [p.hit]
    exact reading M _
  have hy : (low M).full (y M) = Middle.quot M (Descent.fifthRow M) * highPair M (y M) :=
    reading M _
  rw [fullCut,upper,hv,hy,fifth]
  unfold cut
  field_simp
  ring

theorem decompose :
    Middle.inverseMax M - (1 - p.x * y M * (1 - (low M).floor)) =
      p.bend + (p.fullCut - p.coreCut) + Middle.inverseMax M * p.upper +
        p.x / (y M - p.x) * fifth (M := M) := by
  have h : 1 - p.coreCut =
      p.x * y M * ((low M).quad + (low M).cubic * (low M).tilt p.x (y M)) :=
    (low M).core_cut p.xp p.gap (small M _).le
  rw [Low.formula,bend]
  linarith only [p.exact_top,h]

end Peak

end
end SPR.N9.Secant

