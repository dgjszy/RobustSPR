import SPR.N8.Price44.Cubic
import SPR.N8.Price44.Tests

/-!
# Every terminal test rules out the same real tuple
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem okFalse (E : Inputs A) (idx guess : ℕ) : ok idx guess c = false := by
  unfold ok
  split
  · exact (ih C).reject (bl C) A.bi
  · exact (jh C).reject (tl C) A.tj
  · exact (roomH C).reject (by simpa using Lo.nat 0) A.hp
  · exact (ah C ((bh C).weaken A.wp.le A.wb.le)).reject
      (by simpa using Lo.nat 0) C.alpha
  · exact (ah C (w1H C)).reject (by simpa using Lo.nat 0) C.alpha
  · split
    · exact testFalse C E ((h1.add (vh C)).weaken A.pp.le A.Pv) _
    · dsimp only
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
      exact Bool.false_ne_true
        ((testFalse C E (certified C E (show (0:ℕ) < 32 by decide) ha) idx).symm.trans hb)

end Test

end
end SPR.N8.Price44
