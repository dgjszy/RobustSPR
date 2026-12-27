import SPR.N9.WindowProof.Transfer

/-!
# Soundness of the iterative test on a physical point

Each step keeps all inequalities on the original v. There is no
fixed - point assumption and no lower bound for the original widths.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem share_ok (f : Ready c v) (h : Laws v) (hl : Lower l v) :
    Nat.blt scale (50 * (c.R + l.w)) = true := by
  rw [Nat.blt_eq,← Dyadic.lt,times,sum,unit]
  push_cast
  linarith only [h.early.minShare,f.R,hl.w]

theorem tests (f : Ready c v) (h : Laws v) (w : Valid s v) (hu : Higher u v)
    (hl : Lower l v) : pass c s u l (advance c s u l) = true := by
  have hn := advance_valid f w h hu hl
  have ht : Nat.blt l.t scale = true := by
    rw [Nat.blt_eq,← Dyadic.lt,unit]
    exact hl.t.trans_lt v.tu
  unfold WindowCalc.pass
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨compatible_of hu.n w.b,share_ok f h hl⟩,ht⟩,fit hl.sm w.sMax⟩,
    demand_ok f w h hu hl⟩,compatible_of hu.n hn.b⟩,fit hl.t hn.T⟩,fit hl.sm hn.sMax⟩,
    costs f h hu hl hn⟩

theorem all_steps (f : Ready c v) (h : Laws v) (w : Valid s v) (n : ℕ) :
    WindowCalc.iterate c n s = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hu := higher f w h
    have hl := lower f w h hu
    rw [WindowCalc.iterate,Bool.and_eq_true]
    exact ⟨tests f h w hu hl,ih (advance_valid f w h hu hl)⟩

/-- At a true point the test cannot fail. -/
theorem possible_of (h : Laws v) (f : Fits c v) : possible c = true := by
  have he := trim f
  dsimp only [possible]
  rw [Bool.and_eq_true]
  exact ⟨he.toFits.ordered,all_steps he h (valid he h) 9⟩

/-- A fully checked subdivision of the initial box suffices for exclusion. -/
theorem exclude (b : Blocked start) (h : Laws v) : False :=
  obstruct b (origin h) (fun _ hc => possible_of h hc)

end SPR.N9.WindowProof
end
