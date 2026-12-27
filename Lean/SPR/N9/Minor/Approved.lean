import SPR.N9.Minor.Priced
import SPR.N9.Minor.Table000
import SPR.N9.Minor.Table001
import SPR.N9.Minor.Table002
import SPR.N9.Minor.Table010
import SPR.N9.Minor.Table011
import SPR.N9.Minor.Table012
import SPR.N9.Minor.Table020
import SPR.N9.Minor.Table021
import SPR.N9.Minor.Table022
import SPR.N9.Minor.Table110
import SPR.N9.Minor.Table111
import SPR.N9.Minor.Table112
import SPR.N9.Minor.Table120
import SPR.N9.Minor.Table121
import SPR.N9.Minor.Table122
import SPR.N9.Minor.Table220
import SPR.N9.Minor.Table221
import SPR.N9.Minor.Table222

/-!
# All six pole pairs and the three displacement powers
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

theorem checked {s t m : ℕ} (hst : s ≤ t) (ht : t < 3) (hm : m < 3) :
    ∃ w, approved s t m w = true := by
  interval_cases t <;> interval_cases s <;> interval_cases m
  · exact ⟨_, Table000.checked⟩
  · exact ⟨_, Table001.checked⟩
  · exact ⟨_, Table002.checked⟩
  · exact ⟨_, Table010.checked⟩
  · exact ⟨_, Table011.checked⟩
  · exact ⟨_, Table012.checked⟩
  · exact ⟨_, Table110.checked⟩
  · exact ⟨_, Table111.checked⟩
  · exact ⟨_, Table112.checked⟩
  · exact ⟨_, Table020.checked⟩
  · exact ⟨_, Table021.checked⟩
  · exact ⟨_, Table022.checked⟩
  · exact ⟨_, Table120.checked⟩
  · exact ⟨_, Table121.checked⟩
  · exact ⟨_, Table122.checked⟩
  · exact ⟨_, Table220.checked⟩
  · exact ⟨_, Table221.checked⟩
  · exact ⟨_, Table222.checked⟩

theorem accepted {s t m : ℕ} (hs : s < 3) (ht : t < 3) (hm : m < 3)
    {a : ℕ → ℝ} (ha : L.Allowed a) : 0 ≤ L.total s t m a := by
  rcases le_total s t with h|h
  · obtain ⟨_,hw⟩ := checked h ht hm
    exact L.bought hw ha
  · obtain ⟨_,hw⟩ := checked h hs hm
    have he : L.total s t m a = L.total t s m a := by
      unfold total
      exact congrArg (quad a) (funext fun i ↦ funext fun j ↦ L.swapped s t m i j)
    rw [he]
    exact L.bought hw ha

end Site

end
end SPR.N9.Minor

