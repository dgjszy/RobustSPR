import SPR.N8.ShiftLong11.Clear

/-!
# The reversed angular pair is impossible
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

/-- The short comparison gives C ≥ 4/5. On this ray, both possible
price branches contradict the strict bound on β. -/
theorem impossible : False := by
  obtain ⟨a, A, B, he, _, hb, hf⟩ := D.H.choice
  have hn := TurnTables11.long_nonneg D.H.Upos.le D.H.U1.le D.H.wp.le D.H.w1.le
    D.H.mp.le D.small_m a D.long_interval
  rw [D.long_poly he] at hn
  exact (D.wide_negative hb hf).not_ge hn

end Tilt

end
end SPR.N8.Tail33
