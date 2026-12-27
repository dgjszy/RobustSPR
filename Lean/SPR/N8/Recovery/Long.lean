import SPR.N8.Recovery.Grid

/-!
# Four further long symmetric paths

The last lower-even root still bounds all fifteen gaps. Two paths
start at the first contact and two start at the first lower odd root.
The first gap is not used for the symmetric comparison.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General FullPaths Sample

/-- Additional cut pairs with full symmetric paths. -/
def additional : List (ℕ × ℕ) := [(6,9),(2,8),(0,8),(0,9)]

/-- The first nine samples distinguish the three paths. -/
def extraPath (p : ℕ) : Fin 16 → Sample :=
  if p = 6 then
    ![zero, touch 0, touch 1, root 0 true, touch 2, touch 3, root 1 true, touch 4,
      touch 5, root 2 false, root 3 false, touch 6, touch 7, root 4 true, root 5 true, root 6 false]
  else if p = 2 then
    ![zero, touch 0, touch 1, root 0 true, root 1 true, touch 2, touch 3, root 2 false,
      touch 4, touch 5, root 3 false, touch 6, touch 7, root 4 true, root 5 true, root 6 false]
  else
    ![zero, root 1 false, touch 0, touch 1, root 1 true, touch 2, touch 3, root 2 false,
      touch 4, touch 5, root 3 false, touch 6, touch 7, root 4 true, root 5 true, root 6 false]

theorem extra_checked : additional.all
    (fun c ↦ decide (Checks c.1 c.2 .both 15 (extraPath c.1))) = true := by decide +kernel

noncomputable section

variable {K : Box 8} (u : Run K)

theorem extra_limit (hc : u.cuts ∈ additional) : 0 < u.top := by
  have hh := of_decide_eq_true (List.all_eq_true.mp extra_checked u.cuts hc)
  have hb (i : ℕ) : ∃ z, FullBounds (u.test .both i) 14 (u.s i).lastRoot z := by
    obtain ⟨R,hR⟩ := (u.live i).saturates (u.s i).witness.stable (u.s i).witness.failed
      (u.s i).witness.cert hh
    exact ⟨_,hR.fullBounds⟩
  choose z hz using hb
  exact u.L_bound hz

/-- Complete list on which the present estimates imply non-drop. -/
def saturated := initial ++ long ++ additional

theorem top_of_saturated (hc : u.cuts ∈ saturated) : 0 < u.top := by
  simp only [saturated,List.mem_append] at hc
  exact hc.elim (fun h ↦ h.elim (fun hi ↦ (u.initial_limit hi).1) u.long_limit) u.extra_limit

end
end SPR.N8.Shift.Run
