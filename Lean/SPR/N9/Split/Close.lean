import SPR.N9.Split.Source
import SPR.N9.Split.Tracks
import SPR.N9.Limit.Close

/-!
# The third and fourth positions pay the same physical gain on 0123355678
-/

namespace SPR.N9.Split

noncomputable section

open Bands

variable {d : Pattern}

def tracks (M : Limit.Model d) : Tracks where
  E := source M false
  H := source M true
  zero := M.z0
  low := M.bands true true false true 0 1 (by decide)
  rise := M.bands false false true true 1 1 (by decide)
  high := M.bands true false false false 1 2 (by decide)
  last := M.bands false true true false 2 2 (by decide)

/-- The open interval between the two roots in the second even band
works for all models. There is no positional or angular hypothesis here. -/
theorem whole_band (M : Limit.Model d) {t : ℝ}
    (hl : M.D.z false true 1 < t) (hr : t < M.D.z false false 1) :
    17/12 < (tracks M).threshold ∧ (tracks M).threshold < (tracks M).amount t :=
  (tracks M).uniform hl hr

variable (M : Limit.Model Limit.last)

theorem middle :
    M.D.z false true 1 < M.t 2 ∧ M.t 2 < M.t 3 ∧ M.t 3 < M.D.z false false 1 := by
  have h₂ := M.init.trans_lt (M.strict (by decide : (0 : Fin 10) < 2))
  have h₃ := M.init.trans_lt (M.strict (by decide : (0 : Fin 10) < 3))
  exact ⟨M.after 2 h₂ false 1 (by decide),M.strict (by decide),M.before 3 h₃ false 1 (by decide)⟩

theorem together : 17/12 < (tracks M).threshold ∧
    (tracks M).threshold < (tracks M).amount (M.t 2) ∧
    (tracks M).threshold < (tracks M).amount (M.t 3) := by
  obtain ⟨hl,hm,hr⟩ := middle M
  have h := whole_band M hl (hm.trans hr)
  exact ⟨h.1,h.2,(whole_band M (hl.trans hm) hr).2⟩
end
end SPR.N9.Split

