import SPR.N9.SingleCalc.Checks

/-!
# The finite subdivision rule

No claim about a real model is used in the reduction of a subdivision.
The inductive conclusion records exactly the two admissible rules.
-/

namespace SPR.N9.SingleCalc

/-- A failed necessary test, or a complete split into two blocked boxes. -/
inductive Blocked : Tile → Prop
  | leaf {c : Tile} : possible c = false → Blocked c
  | branch {c : Tile} (i : ℕ) :
      Blocked (c.child i false) → Blocked (c.child i true) → Blocked c

theorem empty (d : ℕ) (c : Tile) : readTree d c 0 = 0 := by
  cases d <;> simp [readTree]

theorem decode {d code : ℕ} {c : Tile} (h : readTree d c code ≠ 0) : Blocked c := by
  induction d generalizing c code with
  | zero => simp [readTree] at h
  | succ d ih =>
    rw [readTree] at h
    dsimp only at h
    split at h
    · apply Blocked.leaf
      cases hh : possible c
      · rfl
      simp [hh] at h
    · apply Blocked.branch (code % 8)
      · apply ih (code := code / 8)
        intro hh
        rw [hh,empty] at h
        exact h rfl
      exact ih h

/-- A packed list of split directions is checked by the kernel at each use. -/
theorem pack {c : Tile} (code : ℕ) (h : readTree 45 c code = 1) : Blocked c :=
  decode (by rw [h]; decide : readTree 45 c code ≠ 0)

end SPR.N9.SingleCalc
