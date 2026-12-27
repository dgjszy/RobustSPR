import SPR.N9.SingleLate.Advance

/-! Each successful update at a physical point preserves the same point. -/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {v : State} {t : Layout}

/-- Every finite iteration succeeds at a physical point in the state. -/
theorem possible_of_fits (u : Laws t) (n : ℕ) (a : Fits v t) :
    iterate n v = true := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h := first u a
    have e := second u a h
    have c := third u a h e
    have b := late u a h c
    have k := fees u a h e b
    have hi := middle_le u a h e k
    have hq := priced u a h e c b k hi
    have hs := price_strict u hq
    have hh := advance_fits u a h e c b k hi hq hs.le
    rw [SingleCalc.iterate]
    have g₁ := Bool.and_eq_true_iff.mpr ⟨order u a,pass_early u a h⟩
    have g₂ := Bool.and_eq_true_iff.mpr ⟨g₁,pass_fourth u a h⟩
    have g₃ := Bool.and_eq_true_iff.mpr ⟨g₂,pass_ceiling a h c⟩
    have g₄ := Bool.and_eq_true_iff.mpr ⟨g₃,pass_volume u a h c⟩
    have g₅ := Bool.and_eq_true_iff.mpr ⟨g₄,pass_charges u a h e b⟩
    have g₆ := Bool.and_eq_true_iff.mpr ⟨g₅,fit hi k.I⟩
    have g₇ := Bool.and_eq_true_iff.mpr ⟨g₆,strict hs e.mass⟩
    exact Bool.and_eq_true_iff.mpr ⟨g₇,ih hh⟩

end SPR.N9.SingleLate
end
