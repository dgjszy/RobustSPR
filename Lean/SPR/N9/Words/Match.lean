import SPR.N9.Words.Cuts
import SPR.General.Loss.Canonical
import SPR.General.Loss.Index

/-!
# The actual sign and endpoint chart of an alternating nonic support

The chart refers to the selected rows. Only for canonical supports
are the endpoint flags also the two vanishing coefficients.
-/

namespace SPR.N9.Chart

open Polynomial SPR.General SPR.General.Loss

variable {K : Box 9} {b : ℝ[X]} {A : Alternating K b} {k : Chart}

structure Matches (k : Chart) (A : Alternating K b) : Prop where
  left : k.zero ↔ A.nodes 0 = 0
  right : k.top ↔ A.nodes 9 = 1
  sign : k = positive ↔ A.phase < 0

/-- Every compact support is in one of the five modes. -/
theorem exists_match (A : Alternating K b) : ∃ k : Chart, k.Matches A := by
  by_cases h₀ : A.nodes 0 = 0
  · have hs := A.phase_at_zero (by decide : Odd 9) h₀
    by_cases h₁ : A.nodes 9 = 1
    · exact ⟨both,by constructor <;> simp [zero,top,h₀,h₁,hs.not_gt]⟩
    · exact ⟨origin,by constructor <;> simp [zero,top,h₀,h₁,hs.not_gt]⟩
  by_cases h₁ : A.nodes 9 = 1
  · have hs := A.phase_at_one h₁
    exact ⟨infinity,by constructor <;> simp [zero,top,h₀,h₁,hs.not_gt]⟩
  rcases lt_or_gt_of_ne A.phase_ne with hs | hs
  · exact ⟨positive,by constructor <;> simp [zero,top,h₀,h₁,hs]⟩
  · exact ⟨negative,by constructor <;> simp [zero,top,h₀,h₁,hs.not_gt]⟩

namespace Matches

variable (h : k.Matches A)

include h

theorem live_iff (i : Fin 10) : k.live i ↔ (A.row i).Inside := by
  have hl : 0 < A.nodes i ↔ k.zero ≠ true ∨ i.val ≠ 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [Fin.val_zero,ne_eq,not_true_eq_false,or_false,h.left]
      exact ⟨ne_of_gt,fun hh ↦ lt_of_le_of_ne (A.row 0).axis.1 (Ne.symm hh)⟩
    · have hp : 0 < i.val := Nat.pos_of_ne_zero (fun he ↦ hi (Fin.ext he))
      exact iff_of_true (A.positive hp) (Or.inr hp.ne')
  have hr : A.nodes i < 1 ↔ k.top ≠ true ∨ i.val ≠ 9 := by
    by_cases hi : i = 9
    · subst i
      change A.nodes 9 < 1 ↔ k.top ≠ true ∨ (9 : ℕ) ≠ 9
      simp only [ne_eq,not_true_eq_false,or_false,h.right]
      exact ⟨ne_of_lt,fun hh ↦ lt_of_le_of_ne (A.row 9).axis.2 hh⟩
    · have hp : i.val < 9 := lt_of_le_of_ne (Fin.le_last i) (fun he ↦ hi (Fin.ext he))
      exact iff_of_true (A.below_one hp) (Or.inr hp.ne)
  change k.live i ↔ 0 < A.nodes i ∧ A.nodes i < 1
  simp [live,hl,hr]

theorem up_iff (i : Fin 10) : k.up i ↔ 0 < (A.row i).scale := by
  have hs := A.signed i
  by_cases hi : i.val % 2 = 0
  · have ho : Odd (9 - i.val) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow,neg_one_mul] at hs
    rw [show (k.up i = true) ↔ A.phase < 0 by simp [up,hi,h.sign]]
    rcases mul_pos_iff.mp hs with hp | hp
    · have := neg_pos.mp hp.2
      exact iff_of_false hp.1.not_gt this.not_gt
    · exact iff_of_true hp.1 (neg_neg_iff_pos.mp hp.2)
  · have he : Even (9 - i.val) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow,one_mul] at hs
    have hh : i.val % 2 = 1 := by omega
    simp only [up,hh]
    rcases mul_pos_iff.mp hs with hp | hp
    · have hk : k ≠ positive := mt h.sign.mp hp.1.not_gt
      simp [hk,hp.2]
    · simp [h.sign.mpr hp.1,hp.2.not_gt]

theorem down_iff (i : Fin 10) : k.up i = false ↔ (A.row i).scale < 0 := by
  rw [← Bool.not_eq_true,h.up_iff,not_lt]
  exact ⟨fun hh ↦ lt_of_le_of_ne hh (A.row i).nz,le_of_lt⟩

end Matches
end SPR.N9.Chart

