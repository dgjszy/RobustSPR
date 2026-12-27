import SPR.N9.Angle115.Square
import SPR.N9.ChordSingle.Recover

/-!
# One common six-charge conclusion for all four remaining end cases
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

/-- The contact origin and the first true root can be used at the same time. -/
structure Angles : Prop where
  values : D.r*D.s*D.π < D.a*D.b*D.c
  secant : ∀ o, 0 ≤ o → o < D.r →
    D.zeroShare o + D.poleShare o + D.charge o * D.shortFrom o D.b ≤ 1
  amount : ∀ o, 0 ≤ o → o < D.r → D.loads o + D.penalty o/2 < D.c-o

theorem Live.angles {D : Frame} (h : D.Live) : D.Angles := by
  refine ⟨?_,fun _ => h.sixth,fun _ => h.root_cap⟩
  have hr := D.αp.trans (D.ατ.trans D.τr)
  have hm := h.polar_cap (le_refl 0) hr
  have hv := (D.polar_positive hr).1
  have hz : D.zeroShare 0 < 1 := by linarith only [hm,hv]
  simp only [zeroShare,sub_zero] at hz
  have hb := D.athe.trans D.ab'
  have hu := (div_lt_one (mul_pos (mul_pos (hb.trans D.bc) D.athe) hb)).mp hz
  linarith only [hu]

end
end SPR.N9.Twelve.Frame
